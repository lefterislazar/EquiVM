import Examples.SimpleAuction.Common
import Examples.SimpleAuction.RuntimeBlocks_003
import Examples.SimpleAuction.RuntimeBlocks_004
import Reasoning.Storage
import Reasoning.SteleBody
import Reasoning.WordArithmetic

/-! # SimpleAuction — `bid()`

`bid()` checks the end time and the bid, queues the previous bid for refund when there is one, and
records the caller and the value.  The bytecode runs are the generated block summaries of
`RuntimeBlocks_003`/`_004` (114 → 326 → 361 → 410 → [419 → 956 → 987 → 462] → 468 → 122, with the
reverts 337, 371 → 401 and 968).  In a static frame the first `SSTORE` halts: its block prefix is
stepped by hand up to the `SSTORE` (`simpleAuctionBid_static462`/`_static468`), since the
summaries of 462 and 468 assume a non-static frame.

The Stele body runs on the entry frame and writes the executing account's storage map with
`setOwnStorage`; each write is an `SSTORE` up to `EVM.StateEquiv`. -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm.Logic (Holds)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Words and slot maps -/

/-- The key of `pendingReturns[highestBidder]` in the slot map `s`. -/
abbrev bidKey (s : SlotMap) : KeyValue :=
  .address (toAddressMasked (bitwiseAnd (s.load 2) solcAddrMask))

/-- The slot of `pendingReturns[highestBidder]`. -/
abbrev bidPendingSlot (s : SlotMap) : U256 := pendingReturnsSlot (bidKey s)

/-- `pendingReturns[highestBidder] + highestBid`. -/
abbrev bidPendingSum (s : SlotMap) : U256 := s.load (bidPendingSlot s) + s.load 3

section Frames

variable {Meter : Type}

/-- After `pendingReturns[highestBidder] += highestBid`. -/
abbrev bidAfterPending (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (bidPendingSlot (ownStorage evm))
    (bidPendingSum (ownStorage evm)))

/-- After `highestBidder = msg.sender`. -/
abbrev bidAfterBidder (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store 2
    (setAddressOffset0Word ((ownStorage evm).load 2) evm.message.caller.toU256))

/-- After `highestBid = msg.value`. -/
abbrev bidAfterBid (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store 3 evm.message.value)

end Frames

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The frame of the `bid()` body. -/
abbrev bidF (imms : Store) : Frame :=
  { contract := simpleAuctionContract, locals := ∅, immutables := imms }

theorem evalExpr_bid_auctionEndTime (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.storage auctionEndTimeRef) =
      .ok (.int (Int.ofNat ((ownStorage evm).load 1).toNat)) :=
  evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "auctionEndTime", steps := [] }) (hbase := by simp) (t := .int uint256Int)
    (her := by simp [evalStorageRef, evalStorageRefSteps, auctionEndTimeRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_auctionEndTime)
    (storageLocLoad_uint256 (ownStorage evm) 1)

theorem evalExpr_bid_highestBid (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.storage highestBidRef) =
      .ok (.int (Int.ofNat ((ownStorage evm).load 3).toNat)) :=
  evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "highestBid", steps := [] }) (hbase := by simp) (t := .int uint256Int)
    (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_highestBid)
    (storageLocLoad_uint256 (ownStorage evm) 3)

theorem evalExpr_bid_highestBidder (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.storage highestBidderRef) =
      .ok (.address (toAddressMasked (bitwiseAnd ((ownStorage evm).load 2) solcAddrMask))) :=
  evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "highestBidder", steps := [] }) (hbase := by simp) (t := .address)
    (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_highestBidder)
    (storageLocLoad_address_offset0 (ownStorage evm) 2)

theorem evalStorageRef_bid_pending (evm : Evm fork Meter) :
    evalStorageRef simpleAuctionConfig (bidF imms) evm
        (pendingReturnsRef (.storage highestBidderRef)) =
      .ok { base := "pendingReturns", steps := [.mindex (bidKey (ownStorage evm))] } := by
  simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, pendingReturnsRef,
    evalExpr_bid_highestBidder, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem evalExpr_bid_pending (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm
        (.storage (pendingReturnsRef (.storage highestBidderRef))) =
      .ok (.int (Int.ofNat ((ownStorage evm).load (bidPendingSlot (ownStorage evm))).toNat)) :=
  evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout) (hbase := by simp)
    (t := .int uint256Int) (her := evalStorageRef_bid_pending evm) (hty := rfl)
    (hbackend := rfl)
    (hloc := simpleAuctionConfig_storage_pendingReturns (bidKey (ownStorage evm)))
    (storageLocLoad_uint256 (ownStorage evm) _)

theorem evalExpr_bid_time (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.binary .le now (.storage auctionEndTimeRef)) =
      .ok (.bool (decide (evm.message.blockEnv.timestamp.toNat ≤
        ((ownStorage evm).load 1).toNat))) := by
  simp only [evalExpr?, now, envValue, evalExpr_bid_auctionEndTime, bind, EvalResult.bind, pure,
    EvalResult.ofOption, evalBinaryOp?]
  simp

theorem evalExpr_bid_value (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm
        (.binary .gt (.env .callvalue) (.storage highestBidRef)) =
      .ok (.bool (decide (((ownStorage evm).load 3).toNat < evm.message.value.toNat))) := by
  simp only [evalExpr?, envValue, evalExpr_bid_highestBid, bind, EvalResult.bind, pure,
    EvalResult.ofOption, evalBinaryOp?]
  simp

theorem evalExpr_bid_highestBid_ne (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm
        (.binary .ne (.storage highestBidRef) (.intLit 0)) =
      .ok (.bool (decide ((ownStorage evm).load 3 ≠ 0))) := by
  simp only [evalExpr?, evalExpr_bid_highestBid, bind, EvalResult.bind, pure, evalBinaryOp?]
  by_cases h : (ownStorage evm).load 3 = 0
  · rw [h]; rfl
  · have hne : Int.ofNat ((ownStorage evm).load 3).toNat ≠ 0 := by
      intro hh; apply h; apply BitVec.eq_of_toNat_eq; simpa using hh
    rw [valueInt_beq_false_of_ne hne, decide_eq_true h]; rfl

theorem evalExpr_bid_sum_ok (evm : Evm fork Meter)
    (hfit : ((ownStorage evm).load (bidPendingSlot (ownStorage evm))).toNat +
      ((ownStorage evm).load 3).toNat < 2 ^ 256) :
    evalExpr? simpleAuctionConfig (bidF imms) evm
        (u256 (.binary .add (.storage (pendingReturnsRef (.storage highestBidderRef)))
          (.storage highestBidRef))) =
      .ok (.int (Int.ofNat (bidPendingSum (ownStorage evm)).toNat)) :=
  checkedAddSourceOk (evalExpr_bid_pending evm) (evalExpr_bid_highestBid evm) hfit

theorem evalExpr_bid_sum_overflow (evm : Evm fork Meter)
    (hover : 2 ^ 256 ≤ ((ownStorage evm).load (bidPendingSlot (ownStorage evm))).toNat +
      ((ownStorage evm).load 3).toNat) :
    evalExpr? simpleAuctionConfig (bidF imms) evm
        (u256 (.binary .add (.storage (pendingReturnsRef (.storage highestBidderRef)))
          (.storage highestBidRef))) = .revert :=
  checkedAddSourceOverflow (evalExpr_bid_pending evm) (evalExpr_bid_highestBid evm) hover

theorem bidAssignPending (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (bidF imms) evm .storage
        (pendingReturnsRef (.storage highestBidderRef))
        (.int (Int.ofNat (bidPendingSum (ownStorage evm)).toNat)) =
      .ok (bidF imms, bidAfterPending evm) :=
  assignStorageRef_storage_scalar (layout := simpleAuctionStorageLayout) (hbase := by simp)
    (her := evalStorageRef_bid_pending evm) (hty := rfl) (hbackend := rfl)
    (hloc := simpleAuctionConfig_storage_pendingReturns (bidKey (ownStorage evm)))
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

theorem bidAssignBidder (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (bidF imms) evm .storage highestBidderRef
        (.address evm.message.caller) =
      .ok (bidF imms, bidAfterBidder evm) := by
  refine assignStorageRef_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "highestBidder", steps := [] }) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_highestBidder)
    (hleaf := Or.inl ⟨_, rfl⟩) ?_
  have h := storageLocStore_address_offset0 (ownStorage evm) 2 evm.message.caller.toU256
    (Address.toNat_toU256_lt _)
  rw [toAddressMasked_toU256] at h
  exact storageLocStore_plain h

theorem bidAssignBid (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (bidF imms) evm .storage highestBidRef
        (.int (Int.ofNat evm.message.value.toNat)) =
      .ok (bidF imms, bidAfterBid evm) :=
  assignStorageRef_storage_scalar (layout := simpleAuctionStorageLayout)
    (er := { base := "highestBid", steps := [] }) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_highestBid)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) 3 _))

theorem evalExpr_bid_sender (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm sender = .ok (.address evm.message.caller) := by
  simp [sender, evalExpr?, envValue, EvalResult.ofOption, pure]

theorem evalExpr_bid_callvalue (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.env .callvalue) =
      .ok (.int (Int.ofNat evm.message.value.toNat)) := by
  simp [evalExpr?, envValue, EvalResult.ofOption, pure]

/-! ### The body -/

abbrev bidTimeOk (evm : Evm fork Meter) : Prop :=
  evm.message.blockEnv.timestamp.toNat ≤ ((ownStorage evm).load 1).toNat

abbrev bidValueOk (evm : Evm fork Meter) : Prop :=
  ((ownStorage evm).load 3).toNat < evm.message.value.toNat

abbrev bidSumFits (evm : Evm fork Meter) : Prop :=
  ((ownStorage evm).load (bidPendingSlot (ownStorage evm))).toNat +
    ((ownStorage evm).load 3).toNat < 2 ^ 256

theorem simpleAuctionBidBodyReverts_time (evm : Evm fork Meter) (htime : ¬ bidTimeOk evm) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .reverted imms :=
  ExecFuncBody.execBlockRevert <| ExecBlock.consRevert <| ExecStmt.requireFalse <|
    (evalExpr_bid_time evm).trans (by rw [decide_eq_false htime])

theorem simpleAuctionBidBodyReverts_bid (evm : Evm fork Meter) (htime : bidTimeOk evm)
    (hbid : ¬ bidValueOk evm) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consRevert <| ExecStmt.requireFalse <|
      (evalExpr_bid_value evm).trans (by rw [decide_eq_false hbid])

/-- The tail `highestBidder = msg.sender; highestBid = msg.value`. -/
theorem bidTail (evm : Evm fork Meter) (hs : evm.message.isStatic = false) :
    ExecBlock fork simpleAuctionConfig (bidF imms) evm
      [.assign .storage highestBidderRef sender, .assign .storage highestBidRef (.env .callvalue)]
      (.ok (bidF imms) (bidAfterBid (bidAfterBidder evm))) :=
  ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_bid_sender evm) (bidAssignBidder evm)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_bid_callvalue _)
      (bidAssignBid (bidAfterBidder evm))) ExecBlock.nil

theorem simpleAuctionBidBodyReturnsNoPending (evm : Evm fork Meter) (htime : bidTimeOk evm)
    (hbid : bidValueOk evm) (hzero : (ownStorage evm).load 3 = 0)
    (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      (.returned (bidF imms) (bidAfterBid (bidAfterBidder evm)) none) imms :=
  ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_value evm).trans (by rw [decide_eq_true hbid]))) <|
    ExecBlock.consNormal (ExecStmt.iteFalse
      ((evalExpr_bid_highestBid_ne evm).trans (by rw [hzero]; rfl)) ExecBlock.nil) <|
    bidTail evm hs

theorem simpleAuctionBidBodyStaticNoPending (evm : Evm fork Meter) (htime : bidTimeOk evm)
    (hbid : bidValueOk evm) (hzero : (ownStorage evm).load 3 = 0)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_value evm).trans (by rw [decide_eq_true hbid]))) <|
    ExecBlock.consNormal (ExecStmt.iteFalse
      ((evalExpr_bid_highestBid_ne evm).trans (by rw [hzero]; rfl)) ExecBlock.nil) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (evalExpr_bid_sender evm) (bidAssignBidder evm) hs)

theorem simpleAuctionBidBodyReverts_pendingOverflow (evm : Evm fork Meter) (htime : bidTimeOk evm)
    (hbid : bidValueOk evm) (hnz : (ownStorage evm).load 3 ≠ 0) (hover : ¬ bidSumFits evm) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_value evm).trans (by rw [decide_eq_true hbid]))) <|
    ExecBlock.consRevert <| ExecStmt.iteTrue
      ((evalExpr_bid_highestBid_ne evm).trans (by rw [decide_eq_true hnz])) <|
    ExecBlock.consRevert <| ExecStmt.assignExprRevert
      (evalExpr_bid_sum_overflow evm (Nat.le_of_not_lt hover))

theorem simpleAuctionBidBodyReturnsWithPending (evm : Evm fork Meter) (htime : bidTimeOk evm)
    (hbid : bidValueOk evm) (hnz : (ownStorage evm).load 3 ≠ 0) (hfit : bidSumFits evm)
    (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      (.returned (bidF imms) (bidAfterBid (bidAfterBidder (bidAfterPending evm))) none) imms :=
  ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_value evm).trans (by rw [decide_eq_true hbid]))) <|
    ExecBlock.consNormal (ExecStmt.iteTrue
      ((evalExpr_bid_highestBid_ne evm).trans (by rw [decide_eq_true hnz]))
      (ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_bid_sum_ok evm hfit)
        (bidAssignPending evm)) ExecBlock.nil)) <|
    bidTail (bidAfterPending evm) hs

theorem simpleAuctionBidBodyStaticWithPending (evm : Evm fork Meter) (htime : bidTimeOk evm)
    (hbid : bidValueOk evm) (hnz : (ownStorage evm).load 3 ≠ 0) (hfit : bidSumFits evm)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_bid_value evm).trans (by rw [decide_eq_true hbid]))) <|
    ExecBlock.consStatic <| ExecStmt.iteTrue
      ((evalExpr_bid_highestBid_ne evm).trans (by rw [decide_eq_true hnz])) <|
    ExecBlock.consStatic <| ExecStmt.assignStatic (evalExpr_bid_sum_ok evm hfit)
      (bidAssignPending evm) hs

end Stele

/-! ## Words at the boundary -/

/-- solc's `highestBidder = msg.sender` word is the Stele packed write. -/
theorem bidBidderWord_eq (old : U256) (a : Address) :
    bitwiseOr a.toU256 (bitwiseAnd (bitwiseNot solcAddrMask) old) =
      setAddressOffset0Word old a.toU256 := by
  unfold setAddressOffset0Word
  rw [solcAddrMask_clean (Address.toNat_toU256_lt a), u256_land_comm (bitwiseNot solcAddrMask) old]
  exact BitVec.or_comm _ _

/-- solc's mapping-slot hash for `pendingReturns[highestBidder]`. -/
theorem bidPendingSlot_keccak (w : U256) :
    keccak (wordBytes (bitwiseAnd solcAddrMask w) ++ wordBytes 4) =
      pendingReturnsSlot (.address (toAddressMasked (bitwiseAnd w solcAddrMask))) := by
  simp only [pendingReturnsSlot, simpleAuctionMappingSlot, keyValueToWord,
    toU256_toAddressMasked_of_canonical (solcAddrMask_result_canonical w),
    u256_land_comm solcAddrMask w]


/-! ## The bytecode runs -/

/-- The slot of `pendingReturns[highestBidder]`, read from the state. -/
abbrev bidSlotW (state : TransactionState) (msg : Message fork) : U256 :=
  pendingReturnsSlot (.address (toAddressMasked (bitwiseAnd (solcSlotWord state msg 2) solcAddrMask)))


/-- The slot of `pendingReturns[highestBidder]` as solc hashes it. -/
abbrev bidSlotRaw (state : TransactionState) (msg : Message fork) : U256 :=
  keccak (wordBytes (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))
    (solcSlotWord state msg 2)) ++ wordBytes 4)

theorem bidSlotRaw_eq (state : TransactionState) (msg : Message fork) :
    bidSlotRaw state msg = bidSlotW state msg := by
  rw [bidSlotRaw, solcAddrMask_build', bidPendingSlot_keccak]

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The static prefix of block 462: the pending-refund `SSTORE` halts. -/
theorem simpleAuctionBid_static462 {e0 : Evm fork Nat} {mem rdata : ByteArray}
    {st : TransactionState} {C : Nat} {x0 x1 x2 x3 : U256} {R : List U256}
    (hs : msg.isStatic = true)
    (h : RD fork simpleAuctionBytecode msg g e0 462 (x0 :: x1 :: x2 :: x3 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 462) rfl
  have r1 := h.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head
  have d3 := d2.next 1 rfl
  exact r3.sstoreStatic d3.head hs

/-- The static prefix of block 468: the `highestBidder` `SSTORE` halts. -/
theorem simpleAuctionBid_static468 {e0 : Evm fork Nat} {mem rdata : ByteArray}
    {st : TransactionState} {C : Nat} {x0 : U256} {R : List U256}
    (hstack : R.length + 6 ≤ 1024) (hs : msg.isStatic = true)
    (h : RD fork simpleAuctionBytecode msg g e0 468 (x0 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 468) rfl
  have r1 := h.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (2 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨C1, hC1, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (1 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (160 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.not d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.caller d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.or d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.swap2 d16.head
  have d17 := d16.next 1 rfl
  exact r17.sstoreStatic d17.head hs

/-- Past the time check (pc 361). -/
theorem simpleAuctionBid_at361
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hreach : AtEntry fork msg state substate g 114) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 361
      [122, solcSelectorWord msg] solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨C, -, h⟩ := simpleAuction_block_326_taken hF (by rd_ov)
    (by rw [ugt_zero htime]; decide) (simpleAuction_block_114 hF (by rd_ov) h)
  exact ⟨C, h⟩

/-- Past the bid check (pc 410). -/
theorem simpleAuctionBid_at410
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hreach : AtEntry fork msg state substate g 114) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 410
      [122, solcSelectorWord msg] solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at361 hF htime hreach
  obtain ⟨C, -, h⟩ := simpleAuction_block_361_taken hF (by rd_ov)
    (by rw [ugt_one hbid]; decide) h
  exact ⟨C, h⟩

/-- `block.timestamp > auctionEndTime`: `AuctionAlreadyEnded()`. -/
theorem simpleAuctionX_bid_timeRevert
    (htime : ¬ msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hreach : AtEntry fork msg state substate g 114) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, -, h⟩ := simpleAuction_block_326_fallthrough hF (by rd_ov)
    (by rw [ugt_one (Nat.lt_of_not_le htime)]; decide) (simpleAuction_block_114 hF (by rd_ov) h)
  exact simpleAuction_block_337 hF (by rd_ov) solcFreePtrMem_holds64
    (solcFreePtrMem_holds64.writeWord solcFreePtrMem_mod _
      (Or.inl (by rw [size_wordBytes]; decide))) h

/-- `msg.value <= highestBid`: `BidNotHighEnough(highestBid)`. -/
theorem simpleAuctionX_bid_bidRevert
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : ¬ (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hreach : AtEntry fork msg state substate g 114) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at361 hF htime hreach
  obtain ⟨_, -, h⟩ := simpleAuction_block_361_fallthrough hF (by rd_ov)
    (ugt_zero (Nat.le_of_not_lt hbid)) h
  obtain ⟨_, -, h⟩ := simpleAuction_block_371 hF (by rd_ov) solcFreePtrMem_holds64 h
  exact simpleAuction_block_401 hF (by rd_ov)
    ((solcFreePtrMem_holds64.writeWord solcFreePtrMem_mod _
      (Or.inl (by rw [size_wordBytes]; decide))).writeWord
      (size_writeWord_mod solcFreePtrMem_mod _ _) _ (Or.inl (by rw [size_wordBytes]; decide))) h

/-- No previous bid, non-static: two `SSTORE`s, the event, and `STOP`. -/
theorem simpleAuctionX_bid_successNoPending
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hzero : solcSlotWord state msg 3 = 0) (hs : msg.isStatic = false)
    (hreach : AtEntry fork msg state substate g 114) :
    ∃ X, RDret fork msg (startFrame msg state substate g) X .empty ∧
      EVM.StateEquiv X (bidAfterBid (bidAfterBidder (startFrame msg state substate g))).state := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at410 hF htime hbid hreach
  obtain ⟨_, -, h⟩ := simpleAuction_block_410_taken hF (by rd_ov) (by simp only [solcSlotWord] at hzero; rw [hzero]; decide) h
  obtain ⟨_, -, h⟩ := simpleAuction_block_468 hF (x0 := 122) (by rd_ov) hs solcFreePtrMem_holds64
    (freePtrHolds_writeWord (freePtrHolds_writeWord solcFreePtrMem_holds64 solcFreePtrMem_mod _ (Or.inl (by decide)))
      (size_writeWord_mod solcFreePtrMem_mod _ _) _ (Or.inl (by decide)))
    (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 122) rfl rfl) h
  refine ⟨_, simpleAuction_block_122 hF h, ?_⟩
  have h0 : EVM.StateEquiv state (startFrame msg state substate g).state := EVM.StateEquiv.refl _
  have hl2 : state.getStorage msg.currentTarget (U256.toBeBytes 2) =
      (ownStorage (startFrame msg state substate g)).load 2 := frameLoadEquiv h0 2
  simp only [solcAddrMask_build']
  rw [hl2, bidBidderWord_eq]
  exact frameStoreEquiv (frameStoreEquiv h0 2 _) 3 _

/-- No previous bid, static: the `highestBidder` `SSTORE` halts. -/
theorem simpleAuctionX_bid_staticNoPending
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hzero : solcSlotWord state msg 3 = 0) (hs : msg.isStatic = true)
    (hreach : AtEntry fork msg state substate g 114) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at410 hF htime hbid hreach
  obtain ⟨_, -, h⟩ := simpleAuction_block_410_taken hF (by rd_ov)
    (by simp only [solcSlotWord] at hzero; rw [hzero]; decide) h
  exact simpleAuctionBid_static468 hF (by rd_ov) hs h

/-- A previous bid: at the checked addition (pc 956), its operands on the stack. -/
theorem simpleAuctionBid_at956
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hnz : solcSlotWord state msg 3 ≠ 0)
    (hreach : AtEntry fork msg state substate g 114) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 956
      [solcSlotWord state msg (bidSlotRaw state msg), solcSlotWord state msg 3, 462, 0,
        bidSlotRaw state msg, solcSlotWord state msg 3, 122, solcSelectorWord msg]
      (writeWord (writeWord solcFreePtrMem 0 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) -
        (1 : U256)) (solcSlotWord state msg 2))) 32 4) .empty state C := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at410 hF htime hbid hreach
  obtain ⟨_, -, h⟩ := simpleAuction_block_410_fallthrough hF (by rd_ov)
    (isZero_eq_zero_of_ne hnz) h
  obtain ⟨C, -, h⟩ := simpleAuction_block_419 hF (by rd_ov)
    (holds_writeWord_key_slot solcFreePtrMem_mod)
    (by rw [ByteArray.size_append, size_wordBytes, size_wordBytes]) h
  exact ⟨C, h⟩

/-- A previous bid, and the refund overflows: `Panic(0x11)`. -/
theorem simpleAuctionX_bid_pendingOverflow
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hnz : solcSlotWord state msg 3 ≠ 0)
    (hover : 2 ^ 256 ≤ (solcSlotWord state msg (bidSlotRaw state msg)).toNat +
      (solcSlotWord state msg 3).toNat)
    (hreach : AtEntry fork msg state substate g 114) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at956 hF htime hbid hnz hreach
  exact simpleAuction_block_968 hF (by rd_ov)
    (simpleAuction_block_956_fallthrough hF (by rd_ov)
      (by rw [checkedAddOverflowGt _ _ hover]; decide) h)

/-- A previous bid that fits: at block 462, the sum on the stack. -/
theorem simpleAuctionBid_at462
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hnz : solcSlotWord state msg 3 ≠ 0)
    (hfit : (solcSlotWord state msg (bidSlotRaw state msg)).toNat +
      (solcSlotWord state msg 3).toNat < 2 ^ 256)
    (hreach : AtEntry fork msg state substate g 114) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 462
      [solcSlotWord state msg 3 + solcSlotWord state msg (bidSlotRaw state msg), 0,
        bidSlotRaw state msg, solcSlotWord state msg 3, 122, solcSelectorWord msg]
      (writeWord (writeWord solcFreePtrMem 0 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) -
        (1 : U256)) (solcSlotWord state msg 2))) 32 4) .empty state C := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at956 hF htime hbid hnz hreach
  exact ⟨_, simpleAuction_block_987 hF (x3 := 462)
    (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 462) rfl rfl)
    (simpleAuction_block_956_taken hF (by rd_ov)
      (by rw [checkedAddNoOverflowGt _ _ hfit]; decide) h)⟩

/-- A previous bid that fits, static: the refund `SSTORE` halts. -/
theorem simpleAuctionX_bid_staticWithPending
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hnz : solcSlotWord state msg 3 ≠ 0)
    (hfit : (solcSlotWord state msg (bidSlotRaw state msg)).toNat +
      (solcSlotWord state msg 3).toNat < 2 ^ 256)
    (hs : msg.isStatic = true)
    (hreach : AtEntry fork msg state substate g 114) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at462 hF htime hbid hnz hfit hreach
  exact simpleAuctionBid_static462 hF hs h

/-- A previous bid that fits, non-static: three `SSTORE`s, the event, and `STOP`. -/
theorem simpleAuctionX_bid_successWithPending
    (htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat)
    (hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat)
    (hnz : solcSlotWord state msg 3 ≠ 0)
    (hfit : (solcSlotWord state msg (bidSlotRaw state msg)).toNat +
      (solcSlotWord state msg 3).toNat < 2 ^ 256)
    (hs : msg.isStatic = false)
    (hreach : AtEntry fork msg state substate g 114) :
    ∃ X, RDret fork msg (startFrame msg state substate g) X .empty ∧
      EVM.StateEquiv X
        (bidAfterBid (bidAfterBidder (bidAfterPending (startFrame msg state substate g)))).state := by
  obtain ⟨_, h⟩ := simpleAuctionBid_at462 hF htime hbid hnz hfit hreach
  obtain ⟨_, -, h⟩ := simpleAuction_block_462 hF hs h
  obtain ⟨_, -, h⟩ := simpleAuction_block_468 hF (x0 := 122) (by rd_ov) hs
    (freePtrHolds_writeWord (freePtrHolds_writeWord solcFreePtrMem_holds64 solcFreePtrMem_mod _ (Or.inr (by decide)))
      (size_writeWord_mod solcFreePtrMem_mod _ _) _ (Or.inr (by decide)))
    (freePtrHolds_writeWord (freePtrHolds_writeWord (freePtrHolds_writeWord (freePtrHolds_writeWord solcFreePtrMem_holds64 solcFreePtrMem_mod _
      (Or.inr (by decide))) (size_writeWord_mod solcFreePtrMem_mod _ _) _ (Or.inr (by decide)))
      (size_writeWord_mod (size_writeWord_mod solcFreePtrMem_mod _ _) _ _) _ (Or.inl (by decide)))
      (size_writeWord_mod (size_writeWord_mod (size_writeWord_mod solcFreePtrMem_mod _ _) _ _) _ _)
      _ (Or.inl (by decide)))
    (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 122) rfl rfl) h
  refine ⟨_, simpleAuction_block_122 hF h, ?_⟩
  have h0 : EVM.StateEquiv state (startFrame msg state substate g).state := EVM.StateEquiv.refl _
  have hl : ∀ k, state.getStorage msg.currentTarget (U256.toBeBytes k) =
      (ownStorage (startFrame msg state substate g)).load k := fun k => frameLoadEquiv h0 k
  have hslot : bidSlotRaw state msg =
      bidPendingSlot (ownStorage (startFrame msg state substate g)) := by
    rw [bidSlotRaw_eq]; simp only [bidSlotW, bidPendingSlot, bidKey, solcSlotWord, hl]
  have hsum : solcSlotWord state msg 3 + solcSlotWord state msg (bidSlotRaw state msg) =
      bidPendingSum (ownStorage (startFrame msg state substate g)) := by
    rw [hslot, BitVec.add_comm]; simp only [solcSlotWord, hl]
  have hP : EVM.StateEquiv
      (sstoreState state msg.currentTarget
        (U256.toBeBytes (bidPendingSlot (ownStorage (startFrame msg state substate g))))
        (bidPendingSum (ownStorage (startFrame msg state substate g))))
      (bidAfterPending (startFrame msg state substate g)).state := frameStoreEquiv h0 _ _
  have hX1 : (sstoreState state msg.currentTarget
        (U256.toBeBytes (bidPendingSlot (ownStorage (startFrame msg state substate g))))
        (bidPendingSum (ownStorage (startFrame msg state substate g)))).getStorage
        msg.currentTarget (U256.toBeBytes 2) =
      (ownStorage (bidAfterPending (startFrame msg state substate g))).load 2 :=
    frameLoadEquiv hP 2
  rw [hsum, hslot]
  simp only [solcAddrMask_build']
  rw [hX1, bidBidderWord_eq]
  exact frameStoreEquiv (frameStoreEquiv hP 2 _) 3 _

end Runs

/-- `bid()` returns nothing: empty output. -/
theorem bidReturnEquiv : returnEquiv .empty none bidTransition.returnType :=
  .fallthrough rfl rfl (by simp [bidTransition, encodeReturnValues?, encodeABIValues?, abiTupleHeadSize?, encodeABIValuesFrom?])

theorem simpleAuctionDispatch_bid {cd : ByteArray} (hsel : (bidSel == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some bidTransition := by
  have hcd : cd.extract 0 4 = bidSel := (byteArray_eq_of_beq hsel).symm
  rw [simpleAuctionDispatch_eq, hcd]; decide +kernel

/-- `bid()` refines its transition. -/
theorem simpleAuctionBidBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg bidSel) (hreach : AtEntry fork msg state substate g 114) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := simpleAuctionDispatch_bid hsel
  have hdec : decodeCalldata (bidTransition.params.map Param.name)
      (transitionSignature bidTransition).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  have hL : ∀ k, (ownStorage (startFrame msg state substate g)).load k = solcSlotWord state msg k :=
    storage_initState_load state substate g msg
  by_cases htime : msg.blockEnv.timestamp.toNat ≤ (solcSlotWord state msg 1).toNat
  swap
  · exact (simpleAuctionX_bid_timeRevert hF htime hreach).reEquivExecutionRevert hd hdec
      (simpleAuctionBidBodyReverts_time _ (by simp only [bidTimeOk, hL]; exact htime))
  have htimeS : bidTimeOk (startFrame msg state substate g) := by
    simp only [bidTimeOk, hL]; exact htime
  by_cases hbid : (solcSlotWord state msg 3).toNat < msg.value.toNat
  swap
  · exact (simpleAuctionX_bid_bidRevert hF htime hbid hreach).reEquivExecutionRevert hd hdec
      (simpleAuctionBidBodyReverts_bid _ htimeS (by simp only [bidValueOk, hL]; exact hbid))
  have hbidS : bidValueOk (startFrame msg state substate g) := by
    simp only [bidValueOk, hL]; exact hbid
  by_cases hzero : solcSlotWord state msg 3 = 0
  · have hzeroS : (ownStorage (startFrame msg state substate g)).load 3 = 0 := by
      rw [hL]; exact hzero
    cases hs : msg.isStatic
    · obtain ⟨X, hret, heq⟩ := simpleAuctionX_bid_successNoPending hF htime hbid hzero hs hreach
      exact hret.reEquivExecutionGen hd hdec
        (simpleAuctionBidBodyReturnsNoPending _ htimeS hbidS hzeroS hs) heq
        bidReturnEquiv
    · exact (simpleAuctionX_bid_staticNoPending hF htime hbid hzero hs hreach).reEquivStaticHalt
        hd hdec (simpleAuctionBidBodyStaticNoPending _ htimeS hbidS hzeroS hs)
  have hnzS : (ownStorage (startFrame msg state substate g)).load 3 ≠ 0 := by
    rw [hL]; exact hzero
  by_cases hfit : (solcSlotWord state msg (bidSlotRaw state msg)).toNat +
      (solcSlotWord state msg 3).toNat < 2 ^ 256
  · have hfitS : bidSumFits (startFrame msg state substate g) := by
      have h' := hfit
      rw [bidSlotRaw_eq] at h'
      simpa only [bidSumFits, bidPendingSlot, bidKey, hL] using h'
    cases hs : msg.isStatic
    · obtain ⟨X, hret, heq⟩ :=
        simpleAuctionX_bid_successWithPending hF htime hbid hzero hfit hs hreach
      exact hret.reEquivExecutionGen hd hdec
        (simpleAuctionBidBodyReturnsWithPending _ htimeS hbidS hnzS hfitS hs) heq
        bidReturnEquiv
    · exact (simpleAuctionX_bid_staticWithPending hF htime hbid hzero hfit hs hreach).reEquivStaticHalt
        hd hdec (simpleAuctionBidBodyStaticWithPending _ htimeS hbidS hnzS hfitS hs)
  · have hoverS : ¬ bidSumFits (startFrame msg state substate g) := by
      have h' := hfit
      rw [bidSlotRaw_eq] at h'
      simpa only [bidSumFits, bidPendingSlot, bidKey, hL] using h'
    exact (simpleAuctionX_bid_pendingOverflow hF htime hbid hzero (Nat.le_of_not_lt hfit)
      hreach).reEquivExecutionRevert hd hdec
      (simpleAuctionBidBodyReverts_pendingOverflow _ htimeS hbidS hnzS hoverS)

end SimpleAuction
