import Examples.BlindAuction.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace BlindAuction

def blindAuctionRevealEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

theorem blindAuctionRevealEndBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "revealEnd" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals revealEndGetter.body
      (.returned { contract := blindAuctionContract, locals := locals } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      have her : evalStorageRef blindAuctionConfig
          { contract := blindAuctionContract, locals := locals } evm revealEndRef =
          .ok { base := "revealEnd", steps := [] } := by
        simp [evalStorageRef, evalStorageRefSteps, revealEndRef, EvalResult.bind, pure, bind]
      have hty : storageTypeAt? blindAuctionContract.storage
          ({ base := "revealEnd", steps := [] } : EvaledStorageRef) =
          some (.elem (.int uint256Int)) := by
        decide
      rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hlocals) (her := her)
        (hty := hty) (hloc := blindAuctionConfig_storage_revealEnd)]
      erw [storageLocLoad_uint256])

open blindAuctionBlocks in
theorem blindAuctionX_revealEnd {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨468⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork blindAuctionBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (blindAuctionRevealEndWord σ I)) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := blindAuction_block_468_taken (by rd_stack) (by rw [hwv]; decide) r0
  obtain ⟨_, _, r2⟩ := blindAuction_block_479 (by rd_stack) r1
  exact blindAuctionReturnWord r2 (by simp)

open blindAuctionBlocks in
theorem blindAuctionX_revealEnd_nonpayable {σ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨468⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact blindAuction_block_476 (by rd_stack)
    (blindAuction_block_468_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

theorem blindAuctionRevealEndSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xa6, 0xe6, 0x64, 0x77]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa6, 0xe6, 0x64, 0x77]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_revealEnd {cd : ByteArray}
    (hsel : ((⟨#[0xa6, 0xe6, 0x64, 0x77]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some revealEndGetter := by
  have hcd : cd.extract 0 4 = (⟨#[0xa6, 0xe6, 0x64, 0x77]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition, withdrawTransition, auctionEndTransition,
      beneficiaryGetter, biddingEndGetter])
    (post := [endedGetter, highestBidderGetter, highestBidGetter, bidsGetter])
    rfl rfl ?_ (by rw [selectorOf, blindAuctionRevealEndSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionWithdrawSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionAuctionEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionBeneficiarySelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionBiddingEndSelectorBytes, hcd]; decide

theorem blindAuctionDecode_revealEnd {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (revealEndGetter.params.map Param.name)
      (transitionSignature revealEndGetter).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `revealEnd()` getter body (pc 468) refines its transition. -/
theorem blindAuctionRevealEndBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xa6, 0xe6, 0x64, 0x77]⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨468⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize

  have hsz := blindAuctionRevealEndSelector_size hsel
  have hd := blindAuctionDispatch_revealEnd (cd := I.calldata) hsel
  have hdec := blindAuctionDecode_revealEnd (I := I) hsz
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ (Sat256.ofUInt256 g) A I) ∅
          revealEndGetter.body
          (.returned { contract := blindAuctionContract, locals := ∅ }
            (initState σ (Sat256.ofUInt256 g) A I)
            (some [(.int (Int.ofNat (blindAuctionRevealEndWord σ I).toNat))])) := by
      simpa [blindAuctionRevealEndWord, initState, Stele.EVM.storageLoad, State.lookupAccount] using!
        blindAuctionRevealEndBodyReturns
          (initState σ (Sat256.ofUInt256 g) A I) ∅
          (by simp only [initState]; exact hwv) (by simp)
    exact (blindAuctionX_revealEnd (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
        (returnEquiv_of_encode (uint256ReturnEncoding (blindAuctionRevealEndWord σ I)))
  · have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ (Sat256.ofUInt256 g) A I) ∅
          revealEndGetter.body .reverted := by
      simpa [revealEndGetter, initState] using
        (bodyReverts_nonPayable (cfg := blindAuctionConfig) (contract := blindAuctionContract)
          (evm := initState σ (Sat256.ofUInt256 g) A I)
          (locals := (∅ : Store))
          (rest := [.return [(.storage revealEndRef)]])
          (by simp only [initState]; exact hwv))
    exact (blindAuctionX_revealEnd_nonpayable (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end BlindAuction
