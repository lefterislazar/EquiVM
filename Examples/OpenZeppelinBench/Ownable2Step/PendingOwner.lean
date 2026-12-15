import Examples.OpenZeppelinBench.Ownable2Step.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

open ownable2StepBenchBlocks

/-! ## `pendingOwner()` getter -/

def pendingOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

abbrev pendingOwnerReturnWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (pendingOwnerWord σ I) solcAddrMask

theorem ownable2StepPendingOwnerBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "_pendingOwner" = none) :
    ExecTransitionBody fork config contract evm locals pendingOwnerTransition.body
      (.returned { contract := contract, locals := locals } evm
        (some [(.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
            solcAddrMask).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      have her : evalStorageRef config { contract := contract, locals := locals } evm
          pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
        simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
      have hty : storageTypeAt? contract.storage
          ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
          some (.elem .address) := by
        decide
      erw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := hlocals) (her := her)
        (hty := hty) (hloc := by rfl), storageLocLoad_address_offset0])

theorem ownable2StepPendingOwnerSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xe3, 0x0c, 0x39, 0x78]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xe3, 0x0c, 0x39, 0x78]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ownable2StepDispatch_pendingOwner {cd : ByteArray}
    (hsel : ((⟨#[0xe3, 0x0c, 0x39, 0x78]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some pendingOwnerTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xe3, 0x0c, 0x39, 0x78]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (pre := [acceptOwnershipTransition, ownerTransition])
    (post := [renounceOwnershipTransition, transferOwnershipTransition])
    rfl rfl ?_ (by rw [selectorOf, pendingOwnerSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, acceptOwnershipSelectorBytes, hcd]; decide
  · rw [selectorOf, ownerSelectorBytes, hcd]; decide

theorem ownable2StepDecode_pendingOwner {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (pendingOwnerTransition.params.map Param.name)
      (transitionSignature pendingOwnerTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem ownable2StepX_pendingOwner {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ g A I) ⟨147⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork ownable2StepBenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (pendingOwnerReturnWord σ I)) := by
  obtain ⟨_, _, rd147⟩ := hreach
  obtain ⟨_, _, rd119⟩ := ownable2StepBench_block_147 (by rd_stack) rd147
  have hret := ownable2StepReturnAddress119
    (x := UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1)) (pendingOwnerWord σ I)) rd119 (by simp)
  rw [ownable2StepMask_eq, Reasoning.Theory.u256_land_comm solcAddrMask (pendingOwnerWord σ I),
    solcAddrMask_clean (solcAddrMask_result_canonical (pendingOwnerWord σ I))] at hret
  exact hret

theorem ownable2StepPendingOwnerBody
    {σ A I} {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xe3, 0x0c, 0x39, 0x78]⟩)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨147⟩
      [ownable2StepSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz := ownable2StepPendingOwnerSelector_size hsel
  have hd := ownable2StepDispatch_pendingOwner (cd := I.calldata) hsel
  have hdec := ownable2StepDecode_pendingOwner (I := I) hsz
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        pendingOwnerTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.address (AccountAddress.ofNat (pendingOwnerReturnWord σ I).toNat))])) := by
    simpa [pendingOwnerWord, pendingOwnerReturnWord, initState, Stele.EVM.storageLoad,
      State.lookupAccount] using! ownable2StepPendingOwnerBodyReturns
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact (ownable2StepX_pendingOwner (g := Sat256.ofUInt256 g) hreach)
    |>.reEquivExecution hcode hd hdec hbody
      (returnEquiv_of_encode (solcAddressReturnEncoding (addrTy := addr) rfl (pendingOwnerWord σ I)))

end OpenZeppelinBench.Ownable2Step
