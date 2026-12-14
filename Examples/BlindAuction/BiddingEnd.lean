import Examples.BlindAuction.Common
import Examples.BlindAuction.RuntimeBlocks_001
import Reasoning.Storage
import Reasoning.SteleBody

/-! # BlindAuction — the `biddingEnd()` getter -/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- With zero call value, the body returns the word in slot 1. -/
theorem blindAuctionBiddingEndBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "biddingEnd" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      biddingEndGetter.body
      (.returned { contract := blindAuctionContract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 1).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := blindAuctionStorageLayout)
        (er := { base := "biddingEnd", steps := [] }) (hbase := hlocals)
        (t := .int uint256Int)
        (her := by simp [evalStorageRef, evalStorageRefSteps, biddingEndRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := blindAuctionConfig_storage_biddingEnd)
        (storageLocLoad_uint256 (ownStorage evm) 1))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the slot-1 word, the state untouched. -/
theorem blindAuctionX_biddingEnd (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 352) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (solcSlotWord state msg 1)) := by
  obtain ⟨_, h352⟩ := hreach
  obtain ⟨_, -, h373⟩ := blindAuction_block_363 hF (by rd_ov)
    (blindAuction_block_352_taken hF (by rd_ov) (by rw [hwv]; decide) h352)
  exact blindAuctionReturnWord hF (by simp) h373

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem blindAuctionX_biddingEnd_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 352) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h352⟩ := hreach
  blindAuction_block_360 hF (by rd_ov)
    (blindAuction_block_352_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h352)

end Runs

theorem blindAuctionDispatch_biddingEnd {cd : ByteArray}
    (hsel : (biddingEndSel == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some biddingEndGetter := by
  have hcd : cd.extract 0 4 = biddingEndSel := (byteArray_eq_of_beq hsel).symm
  rw [blindAuctionDispatch_eq, hcd]; decide +kernel

/-- `biddingEnd()` refines its transition. -/
theorem blindAuctionBiddingEndBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg biddingEndSel) (hreach : AtEntry fork msg state substate g 352) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := blindAuctionDispatch_biddingEnd hsel
  have hdec : decodeCalldata (biddingEndGetter.params.map Param.name)
      (transitionSignature biddingEndGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := blindAuctionBiddingEndBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (blindAuctionX_biddingEnd hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · exact (blindAuctionX_biddingEnd_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end BlindAuction
