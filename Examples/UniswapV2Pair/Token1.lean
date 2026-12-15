import Examples.UniswapV2Pair.Dispatch
import Examples.UniswapV2Pair.RuntimeBlocks_008
import Examples.UniswapV2Pair.RuntimeBlocks_022
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `token1()` getter -/

def token1Word (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt ⟨7⟩ σ I

abbrev token1ReturnWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcAddressSlotWord ⟨7⟩ σ I

/-- The Stele `token1()` body returns the address stored in slot 7. -/
theorem uniswapToken1BodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "token1" = none) :
    ExecTransitionBody fork config contract evm locals token1Transition.body
      (.returned { contract := contract, locals := locals } evm
        (some [(.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨7⟩)
            solcAddrMask).toNat))])) := by
  simpa [token1Transition] using
    uniswapAddressGetterBodyReturns (slot := ⟨7⟩) (ref := token1Ref)
      (er := ({ base := "token1", steps := [] } : EvaledStorageRef)) evm locals h
      (by simpa [token1Ref] using hlocals)
      (by simp [evalStorageRef, evalStorageRefSteps, token1Ref, EvalResult.bind, pure, bind])
      (by decide) (by rfl)

/-- From `token1()`'s external body entry (pc 1332), the bytecode returns slot 7 as an address. -/
theorem uniswapX_token1 {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨1332⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (token1ReturnWord σ I)) := by
  obtain ⟨_, _, h⟩ := hreach
  have r1 := uniswapV2PairBlocks.uniswapV2Pair_block_1332 (by rd_stack) h
  simp only [rd_block] at r1
  obtain ⟨_, _, r2⟩ := uniswapV2PairBlocks.uniswapV2Pair_block_5458 (by rd_stack) (by jump_dest) r1
  simp only [rd_block] at r2
  have r3 := RD.uniswapReturnAddress825 r2 (by simp)
  rwa [uniswapAddressSlotWord_eq] at r3

theorem uniswapDecode_token1 {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (token1Transition.params.map Param.name)
      (transitionSignature token1Transition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `token1()` body core, parameterized by the dispatcher/decode facts still owned by `Correct`. -/
theorem uniswapToken1BodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some token1Transition)
    (hdecode :
      config.externalABI.decodeCalldata? (token1Transition.params.map Param.name)
        (transitionSignature token1Transition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1332⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ token1Transition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.address (AccountAddress.ofNat (token1ReturnWord σ I).toNat))])) := by
    simpa [token1Word, token1ReturnWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
      using! uniswapToken1BodyReturns
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact uniswapAddressGetterBodyCore (slot := ⟨7⟩) hcode hdispatch hdecode (uniswapX_token1 hreach) (by rfl)
    (by simpa [token1ReturnWord] using hbody)

/-- `token1()` body wrapper for top-level routing: selector match supplies decode and reach. -/
theorem uniswapToken1Body
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xd2, 0x12, 0x20, 0xa7]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some token1Transition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0xd2, 0x12, 0x20, 0xa7]⟩ rfl hsel
  exact uniswapToken1BodyCore hcode hwv hdispatch (uniswapDecode_token1 hsz)
    (uniswapReachToken1Body (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
