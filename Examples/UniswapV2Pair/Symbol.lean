import Examples.UniswapV2Pair.Name
import Examples.UniswapV2Pair.RuntimeBlocks_008
import Examples.UniswapV2Pair.RuntimeBlocks_020
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `symbol()` dynamic string getter -/

/-- ABI encoding of the `symbol()` return value: offset, length, padded string. -/
def symbolReturnBytes : ByteArray :=
  UInt256.toByteArray ⟨32⟩ ++ UInt256.toByteArray ⟨6⟩ ++
    (symbolBytes ++ ByteArray.zeroes 26)

theorem symbolReturnEncoding :
    encodeReturnValue? .string (.bytes symbolBytes) = some symbolReturnBytes := by
  simp only [encodeReturnValue?, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
    encodeABIValue?, abiTupleHeadSize?, isDynamicABIType]
  decide +kernel

/-- The Stele `symbol()` body returns `"UNI-V2"` as a dynamic string value. -/
theorem uniswapSymbolBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals symbolTransition.body
      (.returned { contract := contract, locals := locals } evm (some [(.bytes symbolBytes)])) := by
  simpa [symbolTransition] using uniswapBytesLiteralBodyReturns evm locals symbolBytes h

open uniswapV2PairBlocks in
/-- Runtime-only `symbol()` slice from selector dispatch through dynamic string return. -/
theorem uniswapX_symbol {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨1226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ g A I) σ
      symbolReturnBytes := by
  obtain ⟨_, _, h⟩ := hreach
  have hm64 : memLoad (UInt256.ofNat 64) solcFreePtrMem = UInt256.ofNat 128 :=
    solcFreePtrMem_mload64
  have r1 := uniswapV2Pair_block_1226 (by rd_stack) h
  simp only [uniswapV2Pair_block_1226_stack] at r1
  have r2 := uniswapV2Pair_block_5027 (by rd_stack) (by jump_dest) r1
  simp only [rd_block, hm64] at r2
  uniswap_str_simp at r2
  have r3 := uniswapV2Pair_block_580 (by rd_stack) r2
  uniswap_str_simp at r3
  -- the copy loop at 614 runs once (`6` bytes, one word)
  have r4 := uniswapV2Pair_block_614_fallthrough (by rd_stack) (by decide) r3
  have r5 := uniswapV2Pair_block_623 (by rd_stack) r4
  uniswap_str_simp at r5
  have r6 := uniswapV2Pair_block_614_taken (by rd_stack) (by decide) r5
  have r7 := uniswapV2Pair_block_638_fallthrough (by rd_stack) (by decide) r6
  uniswap_str_simp at r7
  rw [show UInt256.land (UInt256.ofNat 31) (UInt256.ofNat 6) = UInt256.ofNat 6 by decide] at r7
  have r8 := uniswapV2Pair_block_658 (by rd_stack) r7
  uniswap_str_simp at r8
  have r9 := uniswapV2Pair_block_683 (by rd_stack) r8
  uniswap_str_simp at r9
  refine Eq.mp (congrArg _ ?_) r9
  unfold symbolReturnBytes
  congr 1
  decide +kernel

/-- `symbol()` body core, parameterized by dispatcher/decode facts owned by `Correct`. -/
theorem uniswapSymbolBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some symbolTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (symbolTransition.params.map Param.name)
        (transitionSignature symbolTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ symbolTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.bytes symbolBytes)])) := by
    exact uniswapSymbolBodyReturns
      (initState σ (Sat256.ofUInt256 g) A I) ∅
      (by simp only [initState]; exact hwv)
  have henc :
      returnEquiv symbolReturnBytes (some [.bytes symbolBytes]) symbolTransition.returnType := by
    rw [symbolTransition]
    exact returnEquiv_of_encode symbolReturnEncoding
  exact (uniswapX_symbol (g := Sat256.ofUInt256 g) hreach).reEquivExecution
    hcode hdispatch hdecode hbody henc

theorem uniswapSymbolBody
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x95, 0xd8, 0x9b, 0x41]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some symbolTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x95, 0xd8, 0x9b, 0x41]⟩ rfl hsel
  exact uniswapSymbolBodyCore hcode hwv hdispatch (uniswapDecode_symbol hsz)
    (uniswapReachSymbolBody (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
