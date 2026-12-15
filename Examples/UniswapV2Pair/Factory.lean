import Examples.UniswapV2Pair.Dispatch
import Examples.UniswapV2Pair.RuntimeBlocks_008
import Examples.UniswapV2Pair.RuntimeBlocks_022
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `factory()` getter -/

def factoryWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt ⟨5⟩ σ I

abbrev factoryReturnWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcAddressSlotWord ⟨5⟩ σ I

/-- The Stele `factory()` body returns the address stored in slot 5. -/
theorem uniswapFactoryBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "factory" = none) :
    ExecTransitionBody fork config contract evm locals factoryTransition.body
      (.returned { contract := contract, locals := locals } evm
        (some [(.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩)
            solcAddrMask).toNat))])) := by
  simpa [factoryTransition] using
    uniswapAddressGetterBodyReturns (slot := ⟨5⟩) (ref := factoryRef)
      (er := ({ base := "factory", steps := [] } : EvaledStorageRef)) evm locals h
      (by simpa [factoryRef] using hlocals)
      (by simp [evalStorageRef, evalStorageRefSteps, factoryRef, EvalResult.bind, pure, bind])
      (by decide) (by rfl)

/-- From `factory()`'s external body entry (pc 1324), the bytecode returns slot 5 as an address. -/
theorem uniswapX_factory {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨1324⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (factoryReturnWord σ I)) := by
  obtain ⟨_, _, h⟩ := hreach
  have r1 := uniswapV2PairBlocks.uniswapV2Pair_block_1324 (by rd_stack) h
  simp only [rd_block] at r1
  obtain ⟨_, _, r2⟩ := uniswapV2PairBlocks.uniswapV2Pair_block_5443 (by rd_stack) (by jump_dest) r1
  simp only [rd_block] at r2
  have r3 := RD.uniswapReturnAddress825 r2 (by simp)
  rwa [uniswapAddressSlotWord_eq] at r3

theorem uniswapDecode_factory {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (factoryTransition.params.map Param.name)
      (transitionSignature factoryTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `factory()` body core, parameterized by the dispatcher/decode facts still owned by `Correct`. -/
theorem uniswapFactoryBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some factoryTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (factoryTransition.params.map Param.name)
        (transitionSignature factoryTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1324⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ factoryTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.address (AccountAddress.ofNat (factoryReturnWord σ I).toNat))])) := by
    simpa [factoryWord, factoryReturnWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
      using! uniswapFactoryBodyReturns
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact uniswapAddressGetterBodyCore (slot := ⟨5⟩) hcode hdispatch hdecode (uniswapX_factory hreach) (by rfl)
    (by simpa [factoryReturnWord] using hbody)

/-- `factory()` body wrapper for top-level routing: selector match supplies decode and reach. -/
theorem uniswapFactoryBody
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xc4, 0x5a, 0x01, 0x55]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some factoryTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0xc4, 0x5a, 0x01, 0x55]⟩ rfl hsel
  exact uniswapFactoryBodyCore hcode hwv hdispatch (uniswapDecode_factory hsz)
    (uniswapReachFactoryBody (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
