import Examples.BlindAuction.Common
import Examples.BlindAuction.RuntimeBlocks_002
import Reasoning.Storage
import Reasoning.SteleBody

/-! # BlindAuction — the `revealEnd()` getter -/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- With zero call value, the body returns the word in slot 2. -/
theorem blindAuctionRevealEndBodyReturns {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {imms : Store} (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) (hlocals : locals.get? "revealEnd" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      revealEndGetter.body
      (.returned { contract := blindAuctionContract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 2).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := blindAuctionStorageLayout)
        (er := { base := "revealEnd", steps := [] }) (hbase := hlocals)
        (t := .int uint256Int)
        (her := by simp [evalStorageRef, evalStorageRefSteps, revealEndRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := blindAuctionConfig_storage_revealEnd)
        (storageLocLoad_uint256 (ownStorage evm) 2))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue = 0`: the getter returns the slot-2 word, the state untouched. -/
theorem blindAuctionX_revealEnd (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 468) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (solcSlotWord state msg 2)) := by
  obtain ⟨_, h468⟩ := hreach
  obtain ⟨_, -, h373⟩ := blindAuction_block_479 hF (by rd_ov)
    (blindAuction_block_468_taken hF (by rd_ov) (by rw [hwv]; decide) h468)
  exact blindAuctionReturnWord hF (by simp) h373

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem blindAuctionX_revealEnd_nonzero (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 468) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h468⟩ := hreach
  blindAuction_block_476 hF (by rd_ov)
    (blindAuction_block_468_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) h468)

end Runs

theorem blindAuctionDispatch_revealEnd {cd : ByteArray}
    (hsel : (revealEndSel == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some revealEndGetter := by
  have hcd : cd.extract 0 4 = revealEndSel := (byteArray_eq_of_beq hsel).symm
  rw [blindAuctionDispatch_eq, hcd]; decide +kernel

/-- `revealEnd()` refines its transition. -/
theorem blindAuctionRevealEndBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hsel : selIs msg revealEndSel) (hreach : AtEntry fork msg state substate g 468) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract msg state substate g
      held := by
  have hsz := selIs_size rfl hsel
  have hd := blindAuctionDispatch_revealEnd hsel
  have hdec : decodeCalldata (revealEndGetter.params.map Param.name)
      (transitionSignature revealEndGetter).paramTypes msg.data = some ∅ :=
    decodeCalldata_empty_ok hsz
  by_cases hwv : msg.value = 0
  · have hbody := blindAuctionRevealEndBodyReturns (imms := ∅)
      (startFrame msg state substate g) ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (blindAuctionX_revealEnd hF hwv hreach).reEquivExecution hd hdec hbody
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · exact (blindAuctionX_revealEnd_nonzero hF hwv hreach).reEquivExecutionRevert hd hdec
      (bodyReverts_nonPayable hwv)

end BlindAuction
