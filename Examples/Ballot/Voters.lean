import Examples.Ballot.Common
import Examples.Ballot.SteleKit

/-! # Ballot — the `voters(address)` getter

The bytecode run is 305 → the `address` decoder (1770) → 319 (hash `a ++ 1`, three `SLOAD`s, the
packed word split into `voted` and `delegate`) → 370 (the four words at the free pointer) → 194
`RETURN`, all generated block summaries; a short, oversized or non-canonical argument reverts in
the decoder. -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The raw ABI word of the `a` argument. -/
abbrev votersArgWord (cd : ByteArray) : U256 := calldataWord cd 4

/-- The mapping key `a`. -/
abbrev votersKey (cd : ByteArray) : KeyValue := .address (toAddressMasked (votersArgWord cd))

abbrev votersStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "a" (.address (toAddressMasked (votersArgWord cd)))

/-- The four words the getter returns, read from a slot map. -/
abbrev votersOut (s : SlotMap) (k : KeyValue) : ByteArray :=
  wordBytes (s.load (voterBase k)) ++
    wordBytes (isZero (isZero (bitwiseAnd (s.load (packedSlot k)) (255 : U256)))) ++
    wordBytes (bitwiseAnd (div (s.load (packedSlot k)) (256 : U256)) solcAddrMask) ++
    wordBytes (s.load (voterBase k + BitVec.ofNat 256 2))

theorem ballotDecode_voters_ok {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (votersArgWord cd).toNat < 2 ^ 160) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes cd = some (votersStore cd) := by
  show decodeCalldata ["a"] [.elem .address] cd = _
  rw [decodeCalldata_address_ok hsz36 hbig (addressModulus_eq ▸ hcanon),
    toBE_twenty_eq_toAddressMasked]

theorem ballotDecode_voters_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 36) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes cd = none :=
  decodeCalldata_address_none_short hsz4 hshort

theorem ballotDecode_voters_none_noncanon {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (votersArgWord cd).toNat < 2 ^ 160) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes cd = none :=
  decodeCalldata_address_none_noncanon hsz36 hbig (addressModulus_eq ▸ hnc)

theorem ballotDecode_voters_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes cd = none :=
  decodeCalldata_address_none_huge hbig

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

theorem evalExpr_voters_a (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (votersStore cd) imms) evm (.var "a") =
      .ok (.address (toAddressMasked (votersArgWord cd))) := by
  simp [evalExpr?, EvalResult.ofOption]

/-- The Stele `voters(a)` body returns the four fields of `voters[a]`. -/
theorem ballotVotersBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0) :
    ExecTransitionBody fork ballotConfig ballotContract evm (votersStore cd) votersGetter.body
      (.returned (BF (votersStore cd) imms) evm (some
        [.int (Int.ofNat ((ownStorage evm).load (voterBase (votersKey cd))).toNat),
          wordToElem .bool (bitwiseAnd ((ownStorage evm).load (packedSlot (votersKey cd)))
            (255 : U256)),
          .address (toAddressMasked (bitwiseAnd (div ((ownStorage evm).load
            (packedSlot (votersKey cd))) (256 : U256)) solcAddrMask)),
          .int (Int.ofNat ((ownStorage evm).load
            (voterBase (votersKey cd) + BitVec.ofNat 256 2)).toNat)])) imms := by
  have hL : (votersStore cd).get? "voters" = none := by simp
  have ha := evalExpr_voters_a (imms := imms) evm cd
  have h1 := evalStorage_of (resolve_voterF hL ha (tyAt_weight _)) (read_weight _ _)
  have h2 := evalStorage_of (resolve_voterF hL ha (tyAt_voted _)) (read_voted _ _)
  have h3 := evalStorage_of (resolve_voterF hL ha (tyAt_delegate _)) (read_delegate _ _)
  have h4 := evalStorage_of (resolve_voterF hL ha (tyAt_vote _)) (read_vote _ _)
  exact ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consReturn (ExecStmt.return (by
      simp only [evalExprs?, h1, h2, h3, h4, bind, EvalResult.bind, pure]))

end Stele

/-! ## The bytecode run -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

theorem ballotVotersX_toDecoder (hreach : AtEntry fork msg state substate g 305) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 1770
      (4 :: BitVec.ofNat 256 msg.data.size :: 319 :: 370 :: [solcSelectorWord msg]) solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, ballot_block_305 hF (by rd_ov) h⟩

/-- A canonical `a`: the getter returns the four fields, the state untouched. -/
theorem ballotX_voters (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (votersArgWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 305) :
    RDret fork msg (startFrame msg state substate g) state
      (votersOut (ownStorage (startFrame msg state substate g)) (votersKey msg.data)) := by
  obtain ⟨_, h⟩ := ballotVotersX_toDecoder hF hreach
  obtain ⟨_, h319⟩ := decAddrOk hF h (lenCheckOk msg hsz36 hbig hsize) hcanon (by jump_dest)
    (by simp)
  obtain ⟨_, -, h370⟩ := ballot_block_319 hF (by rd_ov)
    (holds_writeWord_slot_key solcFreePtrMem_mod) (hashSize _ _) (by jump_dest) h319
  have m3 : MemOk (writeWord (writeWord solcFreePtrMem 32 1) 0 (votersArgWord msg.data)) :=
    (memOk_solcFreePtrMem.writeWord (a := 32) _ (by decide)).writeWord (a := 0) _ (by decide)
  have h194 := ballot_block_370 hF (by rd_ov) m3.2 h370
  have hk : keccak (wordBytes (calldataWord msg.data 4) ++ wordBytes 1) =
      voterBase (votersKey msg.data) := by
    simp only [voterBase, mapSlot, keyValueToWord, addrWord hcanon]
  simp only [ballot_block_370_memory, ballot_block_370_stack, ballot_block_319_stack, hk,
    solcAddrMask_build', solcAddrMask_idem_left_left, u256_land_comm solcAddrMask,
    solcAddrMask_idem_right] at h194
  have m4 := m3.writeWord (a := 128) (solcSlotWord state msg (voterBase (votersKey msg.data)))
    (by decide)
  refine ballot_block_194 hF (m197 := 128) (by rd_ov) ?_ ?_ ?_ h194
  · exact (((m4.writeWord (a := 128 + 32) _ (by decide)).writeWord (a := 128 + 64) _
      (by decide)).writeWord (a := 128 + 96) _ (by decide)).2
  · simp only [votersOut, storage_initState_load]
    refine Holds.snocWord (Holds.snocWord (Holds.snocWord (holds_writeWord m3.1 128 _)
      m4.1 _ (by rfl)) (size_writeWord_mod m4.1 _ _) _ (by rfl))
      (size_writeWord_mod (size_writeWord_mod m4.1 _ _) _ _) _ (by rfl)
  · simp only [ByteArray.size_append, size_wordBytes]; rfl

theorem ballotVotersX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 36)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 305) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotVotersX_toDecoder hF hreach
  decAddrShort hF h (lenCheckShort msg hsz4 hshort hsize) (by simp)

theorem ballotVotersX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 305) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotVotersX_toDecoder hF hreach
  decAddrShort hF h (lenCheckHuge msg hbig hsize) (by simp)

theorem ballotVotersX_noncanon (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (votersArgWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 305) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotVotersX_toDecoder hF hreach
  decAddrNoncanon hF h (lenCheckOk msg hsz36 hbig hsize) hnc (by simp)

end Runs

/-! ## Refinement -/

theorem ballotDispatch_voters {cd : ByteArray} (hsel : (votersSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some votersGetter := by
  have hcd : cd.extract 0 4 = votersSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

/-- `voters(address)` refines its transition. -/
theorem ballotVotersBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg votersSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachVoters hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := selIs_size rfl hsel
  have hd := ballotDispatch_voters hsel
  by_cases hsz36 : 36 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon : (votersArgWord msg.data).toNat < 2 ^ 160
      · exact (ballotX_voters hF hsz36 hbig hsize hcanon hreach).reEquivExecution hd
          (ballotDecode_voters_ok hsz36 hbig hcanon)
          (ballotVotersBodyReturns (imms := ∅) _ msg.data hwv)
          (returnEquiv.returned rfl (by
            simp only [votersOut, storage_initState_load]
            exact uint256BoolAddressUint256ReturnEncoding _ _ _ _))
      · exact (ballotVotersX_noncanon hF hsz36 hbig hsize hcanon hreach).reEquivDecodingFailed
          hd (ballotDecode_voters_none_noncanon hsz36 hbig hcanon)
    · exact (ballotVotersX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (ballotDecode_voters_none_huge (by omega))
  · exact (ballotVotersX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (ballotDecode_voters_none_short hsz4 (by omega))

end Ballot
