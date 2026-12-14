import Examples.Ballot.Common

/-! # Ballot — the `chairperson()` getter

The bytecode run is 203 (`SLOAD` of slot 0, masked) → 221 (stores the word at the free pointer) →
194 `RETURN`, all generated block summaries. -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The word the getter returns: slot 0, masked to an address. -/
abbrev chairpersonReturnWord (σ : TransactionState) (msg : Message fork) : U256 :=
  bitwiseAnd (solcSlotWord σ msg 0) solcAddrMask

/-- With zero call value, the body returns the address in slot 0. -/
theorem ballotChairpersonBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (locals : Store) (h : evm.message.value = 0)
    (hlocals : locals.get? "chairperson" = none) :
    ExecTransitionBody fork ballotConfig ballotContract evm locals chairpersonGetter.body
      (.returned { contract := ballotContract, locals := locals, immutables := imms } evm
        (some [(.address (toAddressMasked (bitwiseAnd ((ownStorage evm).load 0) solcAddrMask)))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := ballotStorageLayout)
        (er := { base := "chairperson", steps := [] }) (hbase := hlocals) (t := .address)
        (her := by simp [evalStorageRef, evalStorageRefSteps, chairpersonRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := ballotStorageLayout_chairperson)
        (storageLocLoad_address_offset0 (ownStorage evm) 0))

/-- The EVM `chairperson()` run returns the masked slot-0 word, the state untouched. -/
theorem ballotX_chairperson (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hreach : AtEntry fork msg state substate g 203) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (chairpersonReturnWord state msg)) := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, -, h221⟩ := ballot_block_203 hF (by rd_ov) h
  have h194 := ballot_block_221 hF (by rd_ov) memOk_solcFreePtrMem.2 h221
  have hw : bitwiseAnd (bitwiseAnd (bitwiseShl (160 : U256) (1 : U256) - (1 : U256))
      (state.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))
      (bitwiseShl (160 : U256) (1 : U256) - (1 : U256)) = chairpersonReturnWord state msg := by
    rw [solcAddrMask_build', u256_land_comm solcAddrMask,
      solcAddrMask_clean (solcAddrMask_result_canonical _)]
  simp only [ballot_block_221_memory, ballot_block_203_stack, hw] at h194
  exact ballot_block_194 hF (by rd_ov) (memOk_solcFreePtrMem.writeWord (a := 128) _ (by decide)).2
    (holds_writeWord memOk_solcFreePtrMem.1 128 _) (by rw [size_wordBytes]; rfl) h194

theorem ballotDispatch_chairperson {cd : ByteArray}
    (hsel : (chairpersonSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some chairpersonGetter := by
  have hcd : cd.extract 0 4 = chairpersonSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

theorem ballotDecode_chairperson {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (chairpersonGetter.params.map Param.name)
      (transitionSignature chairpersonGetter).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- `chairperson()` refines its transition. -/
theorem ballotChairpersonBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg chairpersonSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachChairperson hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hbody := ballotChairpersonBodyReturns (imms := ∅) (startFrame msg state substate g) ∅ hwv
    (by simp)
  rw [storage_initState_load] at hbody
  exact (ballotX_chairperson hF hreach).reEquivExecution (ballotDispatch_chairperson hsel)
    (ballotDecode_chairperson (selIs_size rfl hsel)) hbody
    (returnEquiv_of_encode (solcAddressReturnEncoding _))

end Ballot
