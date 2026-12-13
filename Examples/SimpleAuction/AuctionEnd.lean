import Examples.SimpleAuction.Bid

/-! # SimpleAuction — `auctionEnd()`

`auctionEnd()` marks the auction ended and pays the highest bid to the beneficiary with a
value-sending `CALL` (pc 742), reverting when the send fails.

Covered here, by the generated summaries of `RuntimeBlocks_001`/`_002`/`_003`:
* a non-zero call value reverts (124 → 132);
* too early (`block.timestamp < auctionEndTime`) reverts (124 → 135 → 555 → 566);
* already ended reverts (124 → 135 → 555 → 590 → 602);
* otherwise, in a static frame, the `SSTORE` of `ended = true` halts (124 → 135 → 555 → 590 → the
  prefix of 626, stepped by hand up to its `SSTORE`, since the summary of 626 assumes a non-static
  frame).

**Not covered: the messages that reach the `CALL`** (`auctionEndReachesCall`), for the reasons
given in `Withdraw.lean`.  `simpleAuctionAuctionEndBody` takes the refinement of those messages as
a hypothesis. -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm.Logic (Holds)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The messages of `auctionEnd()` that reach its value-sending `CALL`: no call value, the auction
    over and not yet ended, and a frame that may write. -/
def auctionEndReachesCall (msg : Message fork) (state : TransactionState) : Prop :=
  msg.value = 0 ∧ (solcSlotWord state msg 1).toNat ≤ msg.blockEnv.timestamp.toNat ∧
    bitwiseAnd (solcSlotWord state msg 5) 255 = 0 ∧ msg.isStatic = false

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

theorem evalExpr_end_time (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.binary .ge now (.storage auctionEndTimeRef)) =
      .ok (.bool (decide (((ownStorage evm).load 1).toNat ≤
        evm.message.blockEnv.timestamp.toNat))) := by
  simp only [evalExpr?, now, envValue, evalExpr_bid_auctionEndTime, bind, EvalResult.bind, pure,
    EvalResult.ofOption, evalBinaryOp?]
  simp

theorem evalExpr_end_ended (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.storage endedRef) =
      .ok (wordToElem .bool (bitwiseAnd ((ownStorage evm).load 5) 255)) :=
  evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "ended", steps := [] }) (hbase := by simp) (t := .bool)
    (her := by simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_ended)
    (storageLocLoad_bool_offset0 (ownStorage evm) 5)

theorem evalExpr_end_notEnded (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (bidF imms) evm (.unary .not (.storage endedRef)) =
      .ok (.bool (decide (bitwiseAnd ((ownStorage evm).load 5) 255 = 0))) := by
  simp only [evalExpr?, evalExpr_end_ended, bind, EvalResult.bind, wordToElemBool]
  by_cases h : bitwiseAnd ((ownStorage evm).load 5) 255 = 0
  · rw [decide_eq_true h]; rfl
  · rw [decide_eq_false h]; rfl

/-- The `ended = true` write. -/
abbrev endAfterEnded {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store 5
    (bitwiseOr (bitwiseAnd ((ownStorage evm).load 5) (bitwiseNot (255 : U256))) (1 : U256)))

theorem endAssignEnded (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (bidF imms) evm .storage endedRef (.bool true) =
      .ok (bidF imms, endAfterEnded evm) :=
  assignStorageRef_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "ended", steps := [] }) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_ended)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_bool_true_offset0 (ownStorage evm) 5))

abbrev endTimeOk (evm : Evm fork Meter) : Prop :=
  ((ownStorage evm).load 1).toNat ≤ evm.message.blockEnv.timestamp.toNat

abbrev endNotEnded (evm : Evm fork Meter) : Prop :=
  bitwiseAnd ((ownStorage evm).load 5) 255 = 0

theorem simpleAuctionAuctionEndBodyReverts_time (evm : Evm fork Meter)
    (hv : evm.message.value = 0) (htime : ¬ endTimeOk evm) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consRevert <| ExecStmt.requireFalse <|
      (evalExpr_end_time evm).trans (by rw [decide_eq_false htime])

theorem simpleAuctionAuctionEndBodyReverts_ended (evm : Evm fork Meter)
    (hv : evm.message.value = 0) (htime : endTimeOk evm) (hended : ¬ endNotEnded evm) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_end_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consRevert <| ExecStmt.requireFalse <|
      (evalExpr_end_notEnded evm).trans (by rw [decide_eq_false hended])

theorem simpleAuctionAuctionEndBodyStatic (evm : Evm fork Meter)
    (hv : evm.message.value = 0) (htime : endTimeOk evm) (hnot : endNotEnded evm)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_end_time evm).trans (by rw [decide_eq_true htime]))) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      ((evalExpr_end_notEnded evm).trans (by rw [decide_eq_true hnot]))) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (endAssignEnded evm) hs)

end Stele

/-! ## The bytecode runs -/

/-- The free pointer survives the error-selector `MSTORE` at 128. -/
theorem endRevertMem_holds64 (w : U256) :
    Holds (writeWord solcFreePtrMem 128 w) 64 (wordBytes 128) :=
  freePtrHolds_writeWord solcFreePtrMem_holds64 solcFreePtrMem_mod _ (Or.inl (by decide))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- Past the non-payable guard, at the time check. -/
theorem simpleAuctionAuctionEnd_at555 (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 124) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 555
      [122, solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, simpleAuction_block_135 hF (by rd_ov)
    (simpleAuction_block_124_taken hF (by rd_ov) (by rw [hwv]; decide) h)⟩

/-- A non-zero call value: the non-payable guard reverts. -/
theorem simpleAuctionX_auctionEnd_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 124) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  simpleAuction_block_132 hF (by rd_ov)
    (simpleAuction_block_124_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h)

/-- Too early: `AuctionNotYetEnded()`. -/
theorem simpleAuctionX_auctionEnd_early (hwv : msg.value = 0)
    (htime : msg.blockEnv.timestamp.toNat < (solcSlotWord state msg 1).toNat)
    (hreach : AtEntry fork msg state substate g 124) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionAuctionEnd_at555 hF hwv hreach
  have hlt : lessThan msg.blockEnv.timestamp (solcSlotWord state msg 1) = 1 := by
    simp only [lessThan]; simp; exact htime
  obtain ⟨_, -, h566⟩ := simpleAuction_block_555_fallthrough hF (by rd_ov)
    (by simp only [solcSlotWord] at hlt; rw [hlt]; decide) h
  exact simpleAuction_block_566 hF (by rd_ov) solcFreePtrMem_holds64 (endRevertMem_holds64 _) h566

/-- Already ended: `AuctionEndAlreadyCalled()`. -/
theorem simpleAuctionX_auctionEnd_ended (hwv : msg.value = 0)
    (htime : (solcSlotWord state msg 1).toNat ≤ msg.blockEnv.timestamp.toNat)
    (hended : bitwiseAnd (solcSlotWord state msg 5) 255 ≠ 0)
    (hreach : AtEntry fork msg state substate g 124) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionAuctionEnd_at555 hF hwv hreach
  have hlt : lessThan msg.blockEnv.timestamp (solcSlotWord state msg 1) = 0 := by
    simp [lessThan]; omega
  obtain ⟨_, -, h590⟩ := simpleAuction_block_555_taken hF (by rd_ov)
    (by simp only [solcSlotWord] at hlt; rw [hlt]; decide) h
  obtain ⟨_, -, h602⟩ := simpleAuction_block_590_fallthrough hF (by rd_ov)
    (by rw [u256_land_comm]; exact isZero_eq_zero_of_ne hended) h590
  exact simpleAuction_block_602 hF (by rd_ov) solcFreePtrMem_holds64 (endRevertMem_holds64 _) h602

/-- Static frame: the `SSTORE` of `ended = true` halts. -/
theorem simpleAuctionX_auctionEnd_static (hwv : msg.value = 0)
    (htime : (solcSlotWord state msg 1).toNat ≤ msg.blockEnv.timestamp.toNat)
    (hnot : bitwiseAnd (solcSlotWord state msg 5) 255 = 0) (hs : msg.isStatic = true)
    (hreach : AtEntry fork msg state substate g 124) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := simpleAuctionAuctionEnd_at555 hF hwv hreach
  have hlt : lessThan msg.blockEnv.timestamp (solcSlotWord state msg 1) = 0 := by
    simp [lessThan]; omega
  obtain ⟨_, -, h590⟩ := simpleAuction_block_555_taken hF (by rd_ov)
    (by simp only [solcSlotWord] at hlt; rw [hlt]; decide) h
  obtain ⟨_, -, r0⟩ := simpleAuction_block_590_taken hF (by rd_ov)
    (by rw [u256_land_comm]; simp only [solcSlotWord] at hnot; rw [hnot]; decide) h590
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code hF (t := 626) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (5 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, -, r4⟩ := r3.sload d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (255 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.or d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head
  have d10 := d9.next 1 rfl
  exact r10.sstoreStatic d10.head hs

end Runs

theorem simpleAuctionDispatch_auctionEnd {cd : ByteArray}
    (hsel : (auctionEndSel == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some auctionEndTransition := by
  have hcd : cd.extract 0 4 = auctionEndSel := (byteArray_eq_of_beq hsel).symm
  rw [simpleAuctionDispatch_eq, hcd]; decide +kernel

/-- `auctionEnd()` refines its transition, for every message that does not reach the `CALL`; the
    messages that do are the hypothesis `hcall`. -/
theorem simpleAuctionAuctionEndBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg auctionEndSel) (hreach : AtEntry fork msg state substate g 124)
    (hcall : auctionEndReachesCall msg state →
      runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
        held) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := simpleAuctionDispatch_auctionEnd hsel
  have hdec : decodeCalldata (auctionEndTransition.params.map Param.name)
      (transitionSignature auctionEndTransition).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  have hL : ∀ k, (ownStorage (startFrame msg state substate g)).load k = solcSlotWord state msg k :=
    storage_initState_load state substate g msg
  by_cases hwv : msg.value = 0
  swap
  · exact (simpleAuctionX_auctionEnd_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)
  by_cases htime : (solcSlotWord state msg 1).toNat ≤ msg.blockEnv.timestamp.toNat
  swap
  · exact (simpleAuctionX_auctionEnd_early hF hwv (Nat.lt_of_not_le htime)
      hreach).reEquivExecutionRevert hd hdec
      (simpleAuctionAuctionEndBodyReverts_time _ hwv (by rw [endTimeOk, hL]; exact htime))
  by_cases hnot : bitwiseAnd (solcSlotWord state msg 5) 255 = 0
  swap
  · exact (simpleAuctionX_auctionEnd_ended hF hwv htime hnot hreach).reEquivExecutionRevert hd hdec
      (simpleAuctionAuctionEndBodyReverts_ended _ hwv (by rw [endTimeOk, hL]; exact htime)
        (by rw [endNotEnded, hL]; exact hnot))
  cases hs : msg.isStatic
  · exact hcall ⟨hwv, htime, hnot, hs⟩
  · exact (simpleAuctionX_auctionEnd_static hF hwv htime hnot hs hreach).reEquivStaticHalt hd hdec
      (simpleAuctionAuctionEndBodyStatic _ hwv (by rw [endTimeOk, hL]; exact htime)
        (by rw [endNotEnded, hL]; exact hnot) hs)

end SimpleAuction
