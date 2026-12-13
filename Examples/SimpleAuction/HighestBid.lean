import Examples.SimpleAuction.Common
import Examples.SimpleAuction.RuntimeBlocks_002
import Reasoning.Storage
import Reasoning.SteleBody

/-! # SimpleAuction — the `highestBid()` getter -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- With zero call value, the body returns the word in slot 3. -/
theorem simpleAuctionHighestBidBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "highestBid" = none) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm locals
      highestBidGetter.body
      (.returned { contract := simpleAuctionContract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 3).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := simpleAuctionStorageLayout)
        (er := { base := "highestBid", steps := [] }) (hbase := hlocals)
        (t := .int uint256Int)
        (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_highestBid)
        (storageLocLoad_uint256 (ownStorage evm) 3))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the slot-3 word, the state untouched. -/
theorem simpleAuctionX_highestBid (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 305) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (solcSlotWord state msg 3)) := by
  obtain ⟨_, h305⟩ := hreach
  obtain ⟨_, -, h260⟩ := simpleAuction_block_316 hF (by rd_ov)
    (simpleAuction_block_305_taken hF (by rd_ov) (by rw [hwv]; decide) h305)
  exact simpleAuctionReturnWord hF (by simp) h260

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem simpleAuctionX_highestBid_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 305) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h305⟩ := hreach
  simpleAuction_block_313 hF (by rd_ov)
    (simpleAuction_block_305_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h305)

end Runs

theorem simpleAuctionDispatch_highestBid {cd : ByteArray}
    (hsel : (highestBidSel == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some highestBidGetter := by
  have hcd : cd.extract 0 4 = highestBidSel := (byteArray_eq_of_beq hsel).symm
  rw [simpleAuctionDispatch_eq, hcd]; decide +kernel

/-- `highestBid()` refines its transition. -/
theorem simpleAuctionHighestBidBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg highestBidSel) (hreach : AtEntry fork msg state substate g 305) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := simpleAuctionDispatch_highestBid hsel
  have hdec : decodeCalldata (highestBidGetter.params.map Param.name)
      (transitionSignature highestBidGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := simpleAuctionHighestBidBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (simpleAuctionX_highestBid hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · exact (simpleAuctionX_highestBid_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end SimpleAuction
