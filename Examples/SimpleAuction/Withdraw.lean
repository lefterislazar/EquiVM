import Examples.SimpleAuction.Common
import Examples.SimpleAuction.RuntimeBlocks_002
import Examples.SimpleAuction.RuntimeBlocks_004
import Reasoning.Storage
import Reasoning.SteleBody

/-! # SimpleAuction — `withdraw()`

`withdraw()` refunds `pendingReturns[msg.sender]` with a value-sending `CALL` (pc 862), and
restores the credit when the send fails.

Covered here, by the generated summaries of `RuntimeBlocks_002`/`_004`:
* a non-zero call value reverts (203 → 211);
* nothing to refund: `return true` without a call (203 → 214 → 809 → 948 → 223 → 194);
* something to refund in a static frame: the `SSTORE` that clears the credit halts (203 → 214 →
  809 → the prefix of 831, stepped by hand up to its `SSTORE`, since the summary of 831 assumes a
  non-static frame).

**Not covered: the messages that reach the `CALL`** (`withdrawReachesCall`).  Reasoning has no
RD stepper for a `CALL` that sends value (ETHLIB-NOTES §10), and Stele's `lowLevelCall` runs
`messageCall` from the Stele frame, whose state and substate are not the EVM frame's at the call
(ETHLIB-NOTES §11, "A call coincides only from the cursor's own frame").  `simpleAuctionWithdrawBody`
takes the refinement of those messages as a hypothesis. -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm.Logic (Holds)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The slot of `pendingReturns[msg.sender]`. -/
abbrev withdrawSlot (msg : Message fork) : U256 := pendingReturnsSlot (.address msg.caller)

/-- The messages of `withdraw()` that reach its value-sending `CALL`: no call value, a credit to
    refund, and a frame that may write. -/
def withdrawReachesCall (msg : Message fork) (state : TransactionState) : Prop :=
  msg.value = 0 ∧ solcSlotWord state msg (withdrawSlot msg) ≠ 0 ∧ msg.isStatic = false

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The frame of the `withdraw()` body. -/
abbrev withdrawF (imms : Store) : Frame :=
  { contract := simpleAuctionContract, locals := ∅, immutables := imms }

/-- The frame once `amount` is bound. -/
abbrev withdrawF1 (imms : Store) (amount : U256) : Frame :=
  { withdrawF imms with locals := (∅ : Store).insert "amount" (.int (Int.ofNat amount.toNat)) }

theorem evalStorageRef_withdraw_pending (stele : Frame) (evm : Evm fork Meter) :
    evalStorageRef simpleAuctionConfig stele evm (pendingReturnsRef sender) =
      .ok { base := "pendingReturns", steps := [.mindex (.address evm.message.caller)] } := by
  simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, pendingReturnsRef, sender,
    evalExpr?, envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem evalExpr_withdraw_pending (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (withdrawF imms) evm (.storage (pendingReturnsRef sender)) =
      .ok (.int (Int.ofNat ((ownStorage evm).load (withdrawSlot evm.message)).toNat)) :=
  evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout) (hbase := by simp [pendingReturnsRef])
    (t := .int uint256Int) (her := evalStorageRef_withdraw_pending _ evm) (hty := rfl)
    (hbackend := rfl)
    (hloc := simpleAuctionConfig_storage_pendingReturns (.address evm.message.caller))
    (storageLocLoad_uint256 (ownStorage evm) _)

theorem evalExpr_withdraw_amount_gt (amount : U256) (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (withdrawF1 imms amount) evm
        (.binary .gt (.var "amount") (.intLit 0)) =
      .ok (.bool (decide (0 < amount.toNat))) := by
  simp only [evalExpr?, bind, EvalResult.bind, pure, evalBinaryOp?, EvalResult.ofOption]
  simp

theorem withdrawAssignZero (amount : U256) (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (withdrawF1 imms amount) evm .storage
        (pendingReturnsRef sender) (.int 0) =
      .ok (withdrawF1 imms amount,
        setOwnStorage evm ((ownStorage evm).store (withdrawSlot evm.message) 0)) :=
  assignStorageRef_storage_scalar (layout := simpleAuctionStorageLayout)
    (hbase := by simp [pendingReturnsRef])
    (her := evalStorageRef_withdraw_pending _ evm) (hty := rfl) (hbackend := rfl)
    (hloc := simpleAuctionConfig_storage_pendingReturns (.address evm.message.caller))
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ 0))

/-- The `amount` binding. -/
theorem withdrawLet (evm : Evm fork Meter) :
    ExecStmt fork simpleAuctionConfig (withdrawF imms) evm
      (.letDecl "amount" (some uint256) (.storage (pendingReturnsRef sender)))
      (.ok (withdrawF1 imms ((ownStorage evm).load (withdrawSlot evm.message))) evm) :=
  ExecStmt.letDecl (evalExpr_withdraw_pending evm)

/-- Nothing to refund: the body returns `true`, the state untouched. -/
theorem simpleAuctionWithdrawBodyReturnsNoPending (evm : Evm fork Meter)
    (hv : evm.message.value = 0) (hzero : (ownStorage evm).load (withdrawSlot evm.message) = 0) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      withdrawTransition.body
      (.returned (withdrawF1 imms ((ownStorage evm).load (withdrawSlot evm.message))) evm
        (some [.bool true])) imms :=
  ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consNormal (withdrawLet evm) <|
    ExecBlock.consNormal (ExecStmt.iteFalse
      ((evalExpr_withdraw_amount_gt _ evm).trans (by rw [hzero]; rfl))
      ExecBlock.nil) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, pure, bind, EvalResult.bind]))

/-- Something to refund, static frame: clearing the credit halts. -/
theorem simpleAuctionWithdrawBodyStatic (evm : Evm fork Meter)
    (hv : evm.message.value = 0) (hnz : (ownStorage evm).load (withdrawSlot evm.message) ≠ 0)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      withdrawTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consNormal (withdrawLet evm) <|
    ExecBlock.consStatic <| ExecStmt.iteTrue
      ((evalExpr_withdraw_amount_gt _ evm).trans
        (by rw [decide_eq_true (Nat.pos_of_ne_zero fun h => hnz (BitVec.eq_of_toNat_eq h))])) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (by simp [evalExpr?, pure])
      (withdrawAssignZero _ evm) hs)

end Stele

/-! ## The bytecode runs -/

/-- Past the guard, the scratch memory that hashes the caller's slot. -/
abbrev withdrawMem (msg : Message fork) : ByteArray :=
  writeWord (writeWord solcFreePtrMem 0 msg.caller.toU256) 32 4

theorem withdrawMem_mod (msg : Message fork) : (withdrawMem msg).size % 32 = 0 :=
  size_writeWord_mod (size_writeWord_mod solcFreePtrMem_mod _ _) _ _

theorem withdrawMem_holds64 (msg : Message fork) : Holds (withdrawMem msg) 64 (wordBytes 128) :=
  freePtrHolds_writeWord (freePtrHolds_writeWord solcFreePtrMem_holds64 solcFreePtrMem_mod _
    (Or.inr (by decide))) (size_writeWord_mod solcFreePtrMem_mod _ _) _ (Or.inr (by decide))

theorem withdrawMem_holds0 (msg : Message fork) :
    Holds (withdrawMem msg) 0 (wordBytes msg.caller.toU256 ++ wordBytes 4) :=
  holds_writeWord_key_slot solcFreePtrMem_mod

theorem withdrawSlot_keccak (msg : Message fork) :
    keccak (wordBytes msg.caller.toU256 ++ wordBytes 4) = withdrawSlot msg := by
  simp only [withdrawSlot, pendingReturnsSlot, simpleAuctionMappingSlot, keyValueToWord]

theorem withdrawKey_size (msg : Message fork) :
    (wordBytes msg.caller.toU256 ++ wordBytes 4).size = 64 := by
  rw [ByteArray.size_append, size_wordBytes, size_wordBytes]

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The bool encoder at pc 223 returns `iszero (iszero x)`. -/
theorem simpleAuctionReturnBool {e0 : Evm fork Nat} {mem : ByteArray} {st : TransactionState}
    {C : Nat} {x : U256} {R : List U256} (hR : R.length ≤ 2)
    (hm : Holds mem 64 (wordBytes 128)) (hmod : mem.size % 32 = 0)
    (h : RD fork simpleAuctionBytecode msg g e0 223 (x :: R) mem .empty st C) :
    RDret fork msg e0 st (wordBytes (isZero (isZero x))) :=
  simpleAuction_block_194 hF (by simp; omega)
    (freePtrHolds_writeWord hm hmod _ (Or.inl (by decide)))
    (holds_writeWord hmod 128 _) (by rw [size_wordBytes]; decide)
    (simpleAuction_block_223 hF (by simp; omega) hm h)

/-- A non-zero call value: the non-payable guard reverts. -/
theorem simpleAuctionX_withdraw_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 203) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  simpleAuction_block_211 hF (by rd_ov)
    (simpleAuction_block_203_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h)

/-- Nothing to refund: `return true`. -/
theorem simpleAuctionX_withdraw_noPending (hwv : msg.value = 0)
    (hzero : solcSlotWord state msg (withdrawSlot msg) = 0)
    (hreach : AtEntry fork msg state substate g 203) :
    RDret fork msg (startFrame msg state substate g) state (wordBytes 1) := by
  obtain ⟨_, h⟩ := hreach
  have h809 := simpleAuction_block_214 hF (by rd_ov)
    (simpleAuction_block_203_taken hF (by rd_ov) (by rw [hwv]; decide) h)
  have hz : state.getStorage msg.currentTarget
      (U256.toBeBytes (keccak (wordBytes msg.caller.toU256 ++ wordBytes 4))) = 0 := by
    rw [withdrawSlot_keccak]; exact hzero
  obtain ⟨_, -, h948⟩ := simpleAuction_block_809_taken hF
    (kb823 := wordBytes msg.caller.toU256 ++ wordBytes 4) (by rd_ov) (withdrawMem_holds0 msg)
    (withdrawKey_size msg) (by rw [hz]; decide) h809
  have h223 := simpleAuction_block_948 hF (x2 := 223) (by rd_ov)
    (Examples.SimpleAuction.Bytecode.jumpdest_code (t := 223) rfl rfl) h948
  have hret := simpleAuctionReturnBool hF (by simp) (withdrawMem_holds64 msg) (withdrawMem_mod msg)
    h223
  rwa [show isZero (isZero (1 : U256)) = 1 by decide] at hret

/-- Something to refund, static frame: the `SSTORE` that clears the credit halts. -/
theorem simpleAuctionX_withdraw_static (hwv : msg.value = 0)
    (hnz : solcSlotWord state msg (withdrawSlot msg) ≠ 0) (hs : msg.isStatic = true)
    (hreach : AtEntry fork msg state substate g 203) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := hreach
  have h809 := simpleAuction_block_214 hF (by rd_ov)
    (simpleAuction_block_203_taken hF (by rd_ov) (by rw [hwv]; decide) h)
  obtain ⟨_, -, r0⟩ := simpleAuction_block_809_fallthrough hF (by rd_ov) (withdrawMem_holds0 msg)
    (withdrawKey_size msg)
    (by rw [withdrawSlot_keccak]; exact isZero_eq_zero_of_ne hnz) h809
  have d0 := (Examples.SimpleAuction.Bytecode.decodes_code hF (t := 809) rfl).drop 17 831 rfl
  have r1 := r0.caller d0.head (by rd_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mstoreW d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (4 : U256) d5.head d5.data (by rd_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (64 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup1 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.keccakHolds d11.head
    (holds_writeWord_key_slot (size_writeWord_mod (size_writeWord_mod solcFreePtrMem_mod _ _) _ _))
    (withdrawKey_size msg) rfl
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by rd_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  exact r14.sstoreStatic d14.head hs

end Runs

theorem simpleAuctionDispatch_withdraw {cd : ByteArray}
    (hsel : (withdrawSel == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some withdrawTransition := by
  have hcd : cd.extract 0 4 = withdrawSel := (byteArray_eq_of_beq hsel).symm
  rw [simpleAuctionDispatch_eq, hcd]; decide +kernel

/-- `withdraw()` refines its transition, for every message that does not reach the `CALL`; the
    messages that do are the hypothesis `hcall`. -/
theorem simpleAuctionWithdrawBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg withdrawSel) (hreach : AtEntry fork msg state substate g 203)
    (hcall : withdrawReachesCall msg state →
      runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
        held) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := simpleAuctionDispatch_withdraw hsel
  have hdec : decodeCalldata (withdrawTransition.params.map Param.name)
      (transitionSignature withdrawTransition).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  have hL : ∀ k, (ownStorage (startFrame msg state substate g)).load k = solcSlotWord state msg k :=
    storage_initState_load state substate g msg
  by_cases hwv : msg.value = 0
  swap
  · exact (simpleAuctionX_withdraw_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)
  by_cases hzero : solcSlotWord state msg (withdrawSlot msg) = 0
  · have hbody := simpleAuctionWithdrawBodyReturnsNoPending (imms := ∅)
      (startFrame msg state substate g) hwv (by rw [hL]; exact hzero)
    exact (simpleAuctionX_withdraw_noPending hF hwv hzero hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode boolTrueReturnEncoding)
  cases hs : msg.isStatic
  · exact hcall ⟨hwv, hzero, hs⟩
  · exact (simpleAuctionX_withdraw_static hF hwv hzero hs hreach).reEquivStaticHalt hd hdec
      (simpleAuctionWithdrawBodyStatic _ hwv (by rw [hL]; exact hzero) hs)

end SimpleAuction
