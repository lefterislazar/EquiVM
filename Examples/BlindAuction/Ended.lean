import Examples.BlindAuction.Common
import Examples.BlindAuction.RuntimeBlocks_001
import Reasoning.Storage
import Reasoning.SteleBody

/-! # BlindAuction — the `ended()` getter -/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- With zero call value, the body returns the bool in slot 3, byte 0. -/
theorem blindAuctionEndedBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "ended" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      endedGetter.body
      (.returned { contract := blindAuctionContract, locals := locals, immutables := imms } evm
        (some [wordToElem .bool (bitwiseAnd ((ownStorage evm).load 3) (255 : U256))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := blindAuctionStorageLayout)
        (er := { base := "ended", steps := [] }) (hbase := hlocals)
        (t := .bool)
        (her := by simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := blindAuctionConfig_storage_ended)
        (storageLocLoad_bool_offset0 (ownStorage evm) 3))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the low byte of slot 3 as a bool word, the state
    untouched. -/
theorem blindAuctionX_ended (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 215) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (isZero (isZero (bitwiseAnd (solcSlotWord state msg 3) (255 : U256))))) := by
  obtain ⟨_, h215⟩ := hreach
  obtain ⟨_, -, h240⟩ := blindAuction_block_226 hF (by rd_ov)
    (blindAuction_block_215_taken hF (by rd_ov) (by rw [hwv]; decide) h215)
  have hret := blindAuctionReturnBool hF (by simp) h240
  rwa [u256_land_comm] at hret

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem blindAuctionX_ended_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 215) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h215⟩ := hreach
  blindAuction_block_223 hF (by rd_ov)
    (blindAuction_block_215_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h215)

end Runs

theorem blindAuctionDispatch_ended {cd : ByteArray}
    (hsel : (endedSel == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some endedGetter := by
  have hcd : cd.extract 0 4 = endedSel := (byteArray_eq_of_beq hsel).symm
  rw [blindAuctionDispatch_eq, hcd]; decide +kernel

/-- `ended()` refines its transition. -/
theorem blindAuctionEndedBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg endedSel) (hreach : AtEntry fork msg state substate g 215) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := blindAuctionDispatch_ended hsel
  have hdec : decodeCalldata (endedGetter.params.map Param.name)
      (transitionSignature endedGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := blindAuctionEndedBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (blindAuctionX_ended hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (boolWordReturnEncoding _))
  · exact (blindAuctionX_ended_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end BlindAuction
