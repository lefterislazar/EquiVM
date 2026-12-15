import Examples.UniswapV2Pair.SwapRecipientRuntime

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapSwapRuntimeCallbackBranchCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw token1 token0 scratch1 scratch0 reserve1 reserve0 dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨1904⟩ (token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k C)
    (hov : R.length + 18 ≤ 1024) :
    (dataLen = ⟨0⟩ ∧ ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2091⟩
      (token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k' C') ∨
    (dataLen ≠ ⟨0⟩ ∧ ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨1911⟩
      (token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
      mem aw rdata σ k' C') := by
  by_cases hz : dataLen = ⟨0⟩
  · exact Or.inl ⟨hz, _, _, uniswapV2Pair_block_1904_taken (by rd_stack) (by rw [hz]; decide) rd⟩
  · exact Or.inr ⟨hz, _, _, uniswapV2Pair_block_1904_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hz) rd⟩

end UniswapV2Pair
