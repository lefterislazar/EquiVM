import Examples.BlindAuction.Common
import Examples.BlindAuction.RuntimeBlocks_001
import Reasoning.Storage
import Reasoning.SteleBody

/-! # BlindAuction — the `beneficiary()` getter -/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The word the getter returns: slot 0, masked to an address. -/
abbrev beneficiaryReturnWord (σ : TransactionState) (msg : Message fork) : U256 :=
  bitwiseAnd (solcSlotWord σ msg 0) solcAddrMask

/-- With zero call value, the body returns the address in slot 0. -/
theorem blindAuctionBeneficiaryBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "beneficiary" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      beneficiaryGetter.body
      (.returned { contract := blindAuctionContract, locals := locals, immutables := imms } evm
        (some [(.address (toAddressMasked (bitwiseAnd ((ownStorage evm).load 0) solcAddrMask)))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := blindAuctionStorageLayout)
        (er := { base := "beneficiary", steps := [] }) (hbase := hlocals) (t := .address)
        (her := by simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := blindAuctionConfig_storage_beneficiary)
        (storageLocLoad_address_offset0 (ownStorage evm) 0))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the masked slot-0 word, the state untouched. -/
theorem blindAuctionX_beneficiary (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 278) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (beneficiaryReturnWord state msg)) := by
  obtain ⟨_, h278⟩ := hreach
  obtain ⟨_, -, h308⟩ := blindAuction_block_289 hF (by rd_ov)
    (blindAuction_block_278_taken hF (by rd_ov) (by rw [hwv]; decide) h278)
  have hret := blindAuctionReturnAddress hF (by simp) h308
  simp only [solcAddrMask_build'] at hret
  rwa [show bitwiseAnd (bitwiseAnd solcAddrMask (solcSlotWord state msg 0)) solcAddrMask =
      beneficiaryReturnWord state msg from by
    rw [u256_land_comm solcAddrMask, solcAddrMask_clean (solcAddrMask_result_canonical _)]] at hret

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem blindAuctionX_beneficiary_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 278) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h278⟩ := hreach
  blindAuction_block_286 hF (by rd_ov)
    (blindAuction_block_278_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h278)

end Runs

theorem blindAuctionDispatch_beneficiary {cd : ByteArray}
    (hsel : (beneficiarySel == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some beneficiaryGetter := by
  have hcd : cd.extract 0 4 = beneficiarySel := (byteArray_eq_of_beq hsel).symm
  rw [blindAuctionDispatch_eq, hcd]; decide +kernel

/-- `beneficiary()` refines its transition. -/
theorem blindAuctionBeneficiaryBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg beneficiarySel) (hreach : AtEntry fork msg state substate g 278) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := blindAuctionDispatch_beneficiary hsel
  have hdec : decodeCalldata (beneficiaryGetter.params.map Param.name)
      (transitionSignature beneficiaryGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := blindAuctionBeneficiaryBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (blindAuctionX_beneficiary hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (solcAddressReturnEncoding _))
  · exact (blindAuctionX_beneficiary_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end BlindAuction
