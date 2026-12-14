import Examples.Ballot.Common
import Examples.Ballot.SteleKit

/-! # Ballot — the `proposals(uint256)` getter

The bytecode run is 158 → the `uint256` decoder (1747) → 172 → 671 (`i < proposals.length`) →
686 (hash slot 2, the two `SLOAD`s of the element) → 177 (the two words at the free pointer) → 194
`RETURN`, all generated block summaries.  An index past the end reverts at 683 (a plain
`REVERT(0, 0)`); short or oversized call data reverts in the decoder. -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The `i` argument. -/
abbrev proposalsArgWord (cd : ByteArray) : U256 := calldataWord cd 4

abbrev proposalsKey (cd : ByteArray) : KeyValue := .int (Int.ofNat (proposalsArgWord cd).toNat)

abbrev proposalsStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "i" (.int (Int.ofNat (proposalsArgWord cd).toNat))

theorem ballotDecode_proposals_ok {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4) :
    decodeCalldata (proposalsGetter.params.map Param.name)
      (transitionSignature proposalsGetter).paramTypes cd = some (proposalsStore cd) :=
  decodeCalldata_uint256_ok hsz36 hbig

theorem ballotDecode_proposals_none_short {cd : ByteArray} (hshort : cd.size < 36) :
    decodeCalldata (proposalsGetter.params.map Param.name)
      (transitionSignature proposalsGetter).paramTypes cd = none :=
  decodeCalldata_uint256_none_short hshort

theorem ballotDecode_proposals_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (proposalsGetter.params.map Param.name)
      (transitionSignature proposalsGetter).paramTypes cd = none :=
  decodeCalldata_uint256_none_huge hbig

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

theorem evalExpr_proposals_i (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (proposalsStore cd) imms) evm (.var "i") =
      .ok (.int (Int.ofNat (proposalsArgWord cd).toNat)) := by
  simp [evalExpr?, EvalResult.ofOption]

/-- In range: the body returns the element's `name` and `voteCount`. -/
theorem ballotProposalsBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0)
    (hb : (proposalsArgWord cd).toNat < ((ownStorage evm).load 2).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm (proposalsStore cd)
      proposalsGetter.body
      (.returned (BF (proposalsStore cd) imms) evm (some
        [.fixedBytes ⟨31, by decide⟩
            ((U256.toBeBytes ((ownStorage evm).load (proposalElemSlot (proposalsKey cd)))).toList),
          .int (Int.ofNat ((ownStorage evm).load
            (proposalElemSlot (proposalsKey cd) + BitVec.ofNat 256 1)).toNat)])) imms := by
  have hL : (proposalsStore cd).get? "proposals" = none := by simp
  have hi := evalExpr_proposals_i (imms := imms) evm cd
  have h1 := evalStorage_of (resolve_proposalF hL hi hb (tyAt_name _)) (read_name _ _)
  have h2 := evalStorage_of (resolve_proposalF hL hi hb (tyAt_voteCount _)) (read_voteCount _ _)
  exact ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consReturn (ExecStmt.return (by
      simp only [evalExprs?, h1, h2, bind, EvalResult.bind, pure]))

/-- Out of range: the bounds check reverts. -/
theorem ballotProposalsBodyReverts_oob (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0)
    (hb : ¬ (proposalsArgWord cd).toNat < ((ownStorage evm).load 2).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm (proposalsStore cd)
      proposalsGetter.body .reverted imms := by
  have hL : (proposalsStore cd).get? "proposals" = none := by simp
  have hi := evalExpr_proposals_i (imms := imms) evm cd
  have h1 := evalStorage_revert (resolve_proposalF_revert (f := "name") hL hi hb)
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consRevert (ExecStmt.returnRevert (by
      simp only [evalExprs?, h1, bind, EvalResult.bind]))

end Stele

/-! ## The bytecode run -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- Decoded `i`: at the bounds check (pc 671). -/
theorem ballotProposalsX_decoded (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hreach : AtEntry fork msg state substate g 158) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 671
      (proposalsArgWord msg.data :: 177 :: [solcSelectorWord msg]) solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, h172⟩ := decUintOk hF (ballot_block_158 hF (by rd_ov) h)
    (lenCheckOk msg hsz36 hbig hsize) (by jump_dest) (by simp)
  exact ⟨_, ballot_block_172 hF (by rd_ov) h172⟩

/-- In range: the getter returns `name` and `voteCount`, the state untouched. -/
theorem ballotX_proposals_ok (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256)
    (hb : (proposalsArgWord msg.data).toNat <
      ((ownStorage (startFrame msg state substate g)).load 2).toNat)
    (hreach : AtEntry fork msg state substate g 158) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes ((ownStorage (startFrame msg state substate g)).load
          (proposalElemSlot (proposalsKey msg.data))) ++
        wordBytes ((ownStorage (startFrame msg state substate g)).load
          (proposalElemSlot (proposalsKey msg.data) + BitVec.ofNat 256 1))) := by
  obtain ⟨_, h⟩ := ballotProposalsX_decoded hF hsz36 hbig hsize hreach
  rw [storage_initState_load] at hb
  obtain ⟨_, -, h686⟩ := ballot_block_671_taken hF (by rd_ov) (by rw [ult_one hb]; decide) h
  obtain ⟨_, -, h177⟩ := ballot_block_686 hF (by rd_ov) (holds_writeWord solcFreePtrMem_mod 0 2)
    (size_wordBytes _) (by jump_dest) h686
  have m1 : MemOk (writeWord solcFreePtrMem 0 2) :=
    memOk_solcFreePtrMem.writeWord (a := 0) _ (by decide)
  have h194 := ballot_block_177 hF (by rd_ov) m1.2 h177
  have hslot : proposalsArgWord msg.data * (2 : U256) + keccak (wordBytes 2) =
      proposalElemSlot (proposalsKey msg.data) := by
    rw [proposalElemSlot_eq, BitVec.mul_comm]; rfl
  simp only [ballot_block_177_memory, ballot_block_177_stack, ballot_block_686_stack, hslot] at h194
  have m2 := m1.writeWord (a := 128)
    (solcSlotWord state msg (proposalElemSlot (proposalsKey msg.data))) (by decide)
  refine ballot_block_194 hF (m197 := 128) (by rd_ov) ?_ ?_ ?_ h194
  · exact (m2.writeWord (a := 128 + 32) _ (by decide)).2
  · simp only [storage_initState_load]
    exact Holds.snocWord (holds_writeWord m1.1 128 _) m2.1 _ (by rfl)
  · simp only [ByteArray.size_append, size_wordBytes]; rfl

/-- Out of range: the bounds check reverts. -/
theorem ballotX_proposals_oob (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256)
    (hb : ¬ (proposalsArgWord msg.data).toNat <
      ((ownStorage (startFrame msg state substate g)).load 2).toNat)
    (hreach : AtEntry fork msg state substate g 158) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotProposalsX_decoded hF hsz36 hbig hsize hreach
  rw [storage_initState_load] at hb
  obtain ⟨_, -, h683⟩ := ballot_block_671_fallthrough hF (by rd_ov)
    (ult_zero (Nat.le_of_not_lt hb)) h
  exact ballot_block_683 hF (by rd_ov) h683

theorem ballotProposalsX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 36)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 158) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  decUintShort hF (ballot_block_158 hF (by rd_ov) h) (lenCheckShort msg hsz4 hshort hsize)
    (by simp)

theorem ballotProposalsX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 158) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  decUintShort hF (ballot_block_158 hF (by rd_ov) h) (lenCheckHuge msg hbig hsize) (by simp)

end Runs

/-! ## Refinement -/

theorem ballotDispatch_proposals {cd : ByteArray} (hsel : (proposalsSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some proposalsGetter := by
  have hcd : cd.extract 0 4 = proposalsSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

/-- `proposals(uint256)` refines its transition. -/
theorem ballotProposalsBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg proposalsSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachProposals hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := selIs_size rfl hsel
  have hd := ballotDispatch_proposals hsel
  by_cases hsz36 : 36 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · have hdec := ballotDecode_proposals_ok hsz36 hbig
      by_cases hb : (proposalsArgWord msg.data).toNat <
          ((ownStorage (startFrame msg state substate g)).load 2).toNat
      · exact (ballotX_proposals_ok hF hsz36 hbig hsize hb hreach).reEquivExecution hd hdec
          (ballotProposalsBodyReturns (imms := ∅) _ msg.data hwv hb)
          (returnEquiv.returned rfl (bytes32Uint256ReturnEncoding _ _))
      · exact (ballotX_proposals_oob hF hsz36 hbig hsize hb hreach).reEquivExecutionRevert hd hdec
          (ballotProposalsBodyReverts_oob (imms := ∅) _ msg.data hwv hb)
    · exact (ballotProposalsX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (ballotDecode_proposals_none_huge (by omega))
  · exact (ballotProposalsX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (ballotDecode_proposals_none_short (by omega))

end Ballot
