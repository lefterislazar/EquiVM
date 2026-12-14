import Examples.BlindAuction.Common
import Examples.BlindAuction.RuntimeBlocks_002
import Reasoning.Storage
import Reasoning.SteleBody

/-! # BlindAuction — the `highestBid()` getter -/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- With zero call value, the body returns the word in slot 6. -/
theorem blindAuctionHighestBidBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "highestBid" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      highestBidGetter.body
      (.returned { contract := blindAuctionContract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 6).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := blindAuctionStorageLayout)
        (er := { base := "highestBid", steps := [] }) (hbase := hlocals)
        (t := .int uint256Int)
        (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := blindAuctionConfig_storage_highestBid)
        (storageLocLoad_uint256 (ownStorage evm) 6))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the slot-6 word, the state untouched. -/
theorem blindAuctionX_highestBid (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 489) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (solcSlotWord state msg 6)) := by
  obtain ⟨_, h489⟩ := hreach
  obtain ⟨_, -, h373⟩ := blindAuction_block_500 hF (by rd_ov)
    (blindAuction_block_489_taken hF (by rd_ov) (by rw [hwv]; decide) h489)
  exact blindAuctionReturnWord hF (by simp) h373

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem blindAuctionX_highestBid_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 489) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h489⟩ := hreach
  blindAuction_block_497 hF (by rd_ov)
    (blindAuction_block_489_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h489)

end Runs

theorem blindAuctionDispatch_highestBid {cd : ByteArray}
    (hsel : (highestBidSel == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some highestBidGetter := by
  have hcd : cd.extract 0 4 = highestBidSel := (byteArray_eq_of_beq hsel).symm
  rw [blindAuctionDispatch_eq, hcd]; decide +kernel

/-- `highestBid()` refines its transition. -/
theorem blindAuctionHighestBidBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg highestBidSel) (hreach : AtEntry fork msg state substate g 489) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := blindAuctionDispatch_highestBid hsel
  have hdec : decodeCalldata (highestBidGetter.params.map Param.name)
      (transitionSignature highestBidGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := blindAuctionHighestBidBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (blindAuctionX_highestBid hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · exact (blindAuctionX_highestBid_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end BlindAuction
