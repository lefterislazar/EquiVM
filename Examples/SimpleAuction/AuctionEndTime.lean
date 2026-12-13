import Examples.SimpleAuction.Common
import Examples.SimpleAuction.RuntimeBlocks_002
import Reasoning.Storage
import Reasoning.SteleBody

/-! # SimpleAuction — the `auctionEndTime()` getter -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- With zero call value, the body returns the word in slot 1. -/
theorem simpleAuctionAuctionEndTimeBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "auctionEndTime" = none) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm locals
      auctionEndTimeGetter.body
      (.returned { contract := simpleAuctionContract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 1).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
        (er := { base := "auctionEndTime", steps := [] }) (hbase := hlocals)
        (t := .int uint256Int)
        (her := by simp [evalStorageRef, evalStorageRefSteps, auctionEndTimeRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_auctionEndTime)
        (storageLocLoad_uint256 (ownStorage evm) 1))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the slot-1 word, the state untouched. -/
theorem simpleAuctionX_auctionEndTime (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 239) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (solcSlotWord state msg 1)) := by
  obtain ⟨_, h239⟩ := hreach
  obtain ⟨_, -, h260⟩ := simpleAuction_block_250 hF (by rd_ov)
    (simpleAuction_block_239_taken hF (by rd_ov) (by rw [hwv]; decide) h239)
  exact simpleAuctionReturnWord hF (by simp) h260

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem simpleAuctionX_auctionEndTime_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 239) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h239⟩ := hreach
  simpleAuction_block_247 hF (by rd_ov)
    (simpleAuction_block_239_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h239)

end Runs

theorem simpleAuctionDispatch_auctionEndTime {cd : ByteArray}
    (hsel : (auctionEndTimeSel == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some auctionEndTimeGetter := by
  have hcd : cd.extract 0 4 = auctionEndTimeSel := (byteArray_eq_of_beq hsel).symm
  rw [simpleAuctionDispatch_eq, hcd]; decide +kernel

/-- `auctionEndTime()` refines its transition. -/
theorem simpleAuctionAuctionEndTimeBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg auctionEndTimeSel) (hreach : AtEntry fork msg state substate g 239) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := simpleAuctionDispatch_auctionEndTime hsel
  have hdec : decodeCalldata (auctionEndTimeGetter.params.map Param.name)
      (transitionSignature auctionEndTimeGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := simpleAuctionAuctionEndTimeBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (simpleAuctionX_auctionEndTime hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · exact (simpleAuctionX_auctionEndTime_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end SimpleAuction
