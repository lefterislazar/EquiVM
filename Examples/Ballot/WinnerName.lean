import Examples.Ballot.WinningProposal

/-! # Ballot — `winnerName()`

The Stele body calls `winningProposal` internally (`wpBodyReturns`) and returns
`proposals[w].name`.  The bytecode run is 417 → 1700 → 1315 → the shared argmax loop
(`wpLoopRun`) → 1711 (`w < proposals.length`) → 1727 (the `name` slot) → 272 → 194 `RETURN`, all
generated block summaries.  With no proposals `w = 0` is out of range: 1720 → 1815 panics, and the
Stele bounds check reverts. -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- `proposals[w].name`'s word. -/
abbrev winnerNameWord (s : SlotMap) : U256 :=
  s.load (proposalElemSlot (.int (Int.ofNat (wpResult s).toNat)))

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The internal call to `winningProposal()` binds `w`. -/
theorem winnerNameCall {evm : Evm fork Meter} (hwv : evm.message.value = 0) :
    ExecStmt fork ballotConfig (BF ∅ imms) evm (.internalCall "winningProposal" [] "w")
      (.ok (BF ((∅ : Store).insert "w" (intV (wpResult (ownStorage evm)))) imms) evm) := by
  obtain ⟨cs, hbody⟩ := wpBodyReturns (imms := imms) (evm := evm) (L := ∅) hwv (by simp)
  exact ExecStmt.internalCallReturn (stele := BF ∅ imms)
    (callee := winningProposalTransition.toCallable) (argVals := [])
    (locals := ∅) (name := "winningProposal") (args := []) (retVar := "w")
    (value := some [intV (wpResult (ownStorage evm))]) (calleeEvm := evm) (calleeStele := cs) rfl
    (show lookupCallable? ballotContract "winningProposal" = _ by rfl) rfl hbody

theorem ballotWinnerNameBodyReturns (evm : Evm fork Meter) (hwv : evm.message.value = 0)
    (hb : (wpResult (ownStorage evm)).toNat < ((ownStorage evm).load 2).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm ∅ winnerNameTransition.body
      (.returned (BF ((∅ : Store).insert "w" (intV (wpResult (ownStorage evm)))) imms) evm
        (some [.fixedBytes ⟨31, by decide⟩
          ((U256.toBeBytes (winnerNameWord (ownStorage evm))).toList)])) imms := by
  have hr := resolve_proposalF (imms := imms) (evm := evm) (f := "name") (by simp)
    (evalVar (name := "w") (L := (∅ : Store).insert "w" (intV (wpResult (ownStorage evm)))) (by simp)) hb
    (tyAt_name _)
  have h1 := evalStorage_of hr (read_name _ _)
  exact ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (winnerNameCall hwv) <|
    ExecBlock.consReturn (ExecStmt.return (by
      simp only [evalExprs?, h1, bind, EvalResult.bind, pure]))

theorem ballotWinnerNameBodyReverts (evm : Evm fork Meter) (hwv : evm.message.value = 0)
    (hb : ¬ (wpResult (ownStorage evm)).toNat < ((ownStorage evm).load 2).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm ∅ winnerNameTransition.body
      .reverted imms := by
  have hr := resolve_proposalF_revert (imms := imms) (evm := evm) (f := "name") (by simp)
    (evalVar (name := "w") (L := (∅ : Store).insert "w" (intV (wpResult (ownStorage evm)))) (by simp)) hb
  have h1 := evalStorage_revert hr
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (winnerNameCall hwv) <|
    ExecBlock.consRevert (ExecStmt.returnRevert (by
      simp only [evalExprs?, h1, bind, EvalResult.bind]))

end Stele

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- After the loop: at the bounds check (pc 1711). -/
theorem ballotWinnerNameX_at1711 (hreach : AtEntry fork msg state substate g 417) :
    ∃ mem C, MemOk mem ∧ RD fork ballotBytecode msg g (startFrame msg state substate g) 1711
      (wpResult (ownStorage (startFrame msg state substate g)) :: 2 :: 0 :: 272 ::
        [solcSelectorWord msg]) mem .empty state C := by
  obtain ⟨_, h⟩ := hreach
  have h1 := ballot_block_1315 hF (by rd_ov) (ballot_block_1700 hF (by rd_ov)
    (ballot_block_417 hF (by rd_ov) h))
  obtain ⟨m, _, hm, h2⟩ := wpLoopRun hF (ret := 1711) (by jump_dest) (by simp)
    memOk_solcFreePtrMem h1
  exact ⟨m, _, hm, h2⟩

theorem ballotX_winnerName (hreach : AtEntry fork msg state substate g 417)
    (hb : (wpResult (ownStorage (startFrame msg state substate g))).toNat <
      ((ownStorage (startFrame msg state substate g)).load 2).toNat) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (winnerNameWord (ownStorage (startFrame msg state substate g)))) := by
  obtain ⟨m, _, hm, h⟩ := ballotWinnerNameX_at1711 hF hreach
  obtain ⟨_, -, h1⟩ := ballot_block_1711_taken hF (by rd_ov)
    (by rw [wp_load, ult_one hb]; decide) h
  obtain ⟨_, -, h2⟩ := ballot_block_1727 hF (by rd_ov) (holds_writeWord hm.1 0 2)
    (size_wordBytes _) (by jump_dest) h1
  have hslot : (0 : U256) + ((2 : U256) *
      wpResult (ownStorage (startFrame msg state substate g)) + keccak (wordBytes 2)) =
      proposalElemSlot (.int (Int.ofNat
        (wpResult (ownStorage (startFrame msg state substate g))).toNat)) := by
    rw [proposalElemSlot_eq]; exact (BitVec.zero_add _).trans rfl
  simp only [ballot_block_1727_stack, ballot_block_1727_memory, hslot] at h2
  rw [wp_load (substate := substate) (g := g)] at h2
  exact return272 hF (hm.writeWord (a := 0) (2 : U256) (by decide)) h2 (by simp)

theorem ballotX_winnerName_oob (hreach : AtEntry fork msg state substate g 417)
    (hb : ¬ (wpResult (ownStorage (startFrame msg state substate g))).toNat <
      ((ownStorage (startFrame msg state substate g)).load 2).toNat) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨m, _, hm, h⟩ := ballotWinnerNameX_at1711 hF hreach
  obtain ⟨_, -, h1⟩ := ballot_block_1711_fallthrough hF (by rd_ov)
    (by rw [wp_load]; exact ult_zero (Nat.le_of_not_lt hb)) h
  exact ballot_block_1815 hF (by rd_ov) (ballot_block_1720 hF (by rd_ov) h1)

end Runs

/-! ## Refinement -/

theorem ballotDispatch_winnerName {cd : ByteArray}
    (hsel : (winnerNameSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some winnerNameTransition := by
  have hcd : cd.extract 0 4 = winnerNameSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

theorem ballotDecode_winnerName {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (winnerNameTransition.params.map Param.name)
      (transitionSignature winnerNameTransition).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- `winnerName()` refines its transition. -/
theorem ballotWinnerNameBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg winnerNameSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachWinnerName hF (state := state) (substate := substate) hcode held
    hwv hsize hsel
  have hd := ballotDispatch_winnerName hsel
  have hdec := ballotDecode_winnerName (selIs_size rfl hsel)
  by_cases hb : (wpResult (ownStorage (startFrame msg state substate g))).toNat <
      ((ownStorage (startFrame msg state substate g)).load 2).toNat
  · exact (ballotX_winnerName hF hreach hb).reEquivExecution hd hdec
      (ballotWinnerNameBodyReturns (imms := ∅) _ hwv hb)
      (returnEquiv_of_encode (bytes32ReturnEncoding' _))
  · exact (ballotX_winnerName_oob hF hreach hb).reEquivExecutionRevert hd hdec
      (ballotWinnerNameBodyReverts (imms := ∅) _ hwv hb)

end Ballot
