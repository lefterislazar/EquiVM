import Examples.BlindAuction.Common
import Examples.BlindAuction.RuntimeBlocks_002
import Reasoning.Storage
import Reasoning.SteleBody

/-! # BlindAuction — the `highestBidder()` getter -/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The word the getter returns: slot 5, masked to an address. -/
abbrev highestBidderReturnWord (σ : TransactionState) (msg : Message fork) : U256 :=
  bitwiseAnd (solcSlotWord σ msg 5) solcAddrMask

/-- With zero call value, the body returns the address in slot 5. -/
theorem blindAuctionHighestBidderBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "highestBidder" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      highestBidderGetter.body
      (.returned { contract := blindAuctionContract, locals := locals, immutables := imms } evm
        (some [(.address (toAddressMasked (bitwiseAnd ((ownStorage evm).load 5) solcAddrMask)))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := blindAuctionStorageLayout)
        (er := { base := "highestBidder", steps := [] }) (hbase := hlocals) (t := .address)
        (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := blindAuctionConfig_storage_highestBidder)
        (storageLocLoad_address_offset0 (ownStorage evm) 5))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the masked slot-5 word, the state untouched. -/
theorem blindAuctionX_highestBidder (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 418) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (highestBidderReturnWord state msg)) := by
  obtain ⟨_, h418⟩ := hreach
  obtain ⟨_, -, h308⟩ := blindAuction_block_429 hF (by rd_ov)
    (blindAuction_block_418_taken hF (by rd_ov) (by rw [hwv]; decide) h418)
  have hret := blindAuctionReturnAddress hF (by simp) h308
  simp only [solcAddrMask_build'] at hret
  rwa [show bitwiseAnd (bitwiseAnd solcAddrMask (solcSlotWord state msg 5)) solcAddrMask =
      highestBidderReturnWord state msg from by
    rw [u256_land_comm solcAddrMask, solcAddrMask_clean (solcAddrMask_result_canonical _)]] at hret

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem blindAuctionX_highestBidder_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 418) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h418⟩ := hreach
  blindAuction_block_426 hF (by rd_ov)
    (blindAuction_block_418_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h418)

end Runs

theorem blindAuctionDispatch_highestBidder {cd : ByteArray}
    (hsel : (highestBidderSel == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some highestBidderGetter := by
  have hcd : cd.extract 0 4 = highestBidderSel := (byteArray_eq_of_beq hsel).symm
  rw [blindAuctionDispatch_eq, hcd]; decide +kernel

/-- `highestBidder()` refines its transition. -/
theorem blindAuctionHighestBidderBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg highestBidderSel) (hreach : AtEntry fork msg state substate g 418) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := blindAuctionDispatch_highestBidder hsel
  have hdec : decodeCalldata (highestBidderGetter.params.map Param.name)
      (transitionSignature highestBidderGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := blindAuctionHighestBidderBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (blindAuctionX_highestBidder hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (solcAddressReturnEncoding _))
  · exact (blindAuctionX_highestBidder_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end BlindAuction
