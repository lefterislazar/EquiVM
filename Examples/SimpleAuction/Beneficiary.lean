import Examples.SimpleAuction.Common
import Examples.SimpleAuction.RuntimeBlocks_002
import Reasoning.Storage
import Reasoning.SteleBody

/-! # SimpleAuction — the `beneficiary()` getter -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The word the getter returns: slot 0, masked to an address. -/
abbrev beneficiaryReturnWord (σ : TransactionState) (msg : Message fork) : U256 :=
  bitwiseAnd (solcSlotWord σ msg 0) solcAddrMask

/-- With zero call value, the body returns the address in slot 0. -/
theorem simpleAuctionBeneficiaryBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "beneficiary" = none) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm locals
      beneficiaryGetter.body
      (.returned { contract := simpleAuctionContract, locals := locals, immutables := imms } evm
        (some [(.address (toAddressMasked (bitwiseAnd ((ownStorage evm).load 0) solcAddrMask)))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
        (er := { base := "beneficiary", steps := [] }) (hbase := hlocals) (t := .address)
        (her := by simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_beneficiary)
        (storageLocLoad_address_offset0 (ownStorage evm) 0))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the masked slot-0 word, the state untouched. -/
theorem simpleAuctionX_beneficiary (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 144) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (beneficiaryReturnWord state msg)) := by
  obtain ⟨_, h144⟩ := hreach
  obtain ⟨_, -, h174⟩ := simpleAuction_block_155 hF (by rd_ov)
    (simpleAuction_block_144_taken hF (by rd_ov) (by rw [hwv]; decide) h144)
  have hret := simpleAuctionReturnAddress hF (by simp) h174
  simp only [solcAddrMask_build'] at hret
  rwa [show bitwiseAnd (bitwiseAnd solcAddrMask (solcSlotWord state msg 0)) solcAddrMask =
      beneficiaryReturnWord state msg from by
    rw [u256_land_comm solcAddrMask, solcAddrMask_clean (solcAddrMask_result_canonical _)]] at hret

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem simpleAuctionX_beneficiary_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 144) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h144⟩ := hreach
  simpleAuction_block_152 hF (by rd_ov)
    (simpleAuction_block_144_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h144)

end Runs

theorem simpleAuctionDispatch_beneficiary {cd : ByteArray}
    (hsel : (beneficiarySel == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some beneficiaryGetter := by
  have hcd : cd.extract 0 4 = beneficiarySel := (byteArray_eq_of_beq hsel).symm
  rw [simpleAuctionDispatch_eq, hcd]; decide +kernel

/-- `beneficiary()` refines its transition. -/
theorem simpleAuctionBeneficiaryBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg beneficiarySel) (hreach : AtEntry fork msg state substate g 144) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := simpleAuctionDispatch_beneficiary hsel
  have hdec : decodeCalldata (beneficiaryGetter.params.map Param.name)
      (transitionSignature beneficiaryGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := simpleAuctionBeneficiaryBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (simpleAuctionX_beneficiary hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (solcAddressReturnEncoding _))
  · exact (simpleAuctionX_beneficiary_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end SimpleAuction
