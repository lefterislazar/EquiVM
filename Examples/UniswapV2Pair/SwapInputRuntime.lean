import Examples.UniswapV2Pair.SwapReserveGuardRuntime
import Examples.UniswapV2Pair.RuntimeBlocks_012

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

abbrev swapAmountInWord (balance reserve amountOut : UInt256) : UInt256 :=
  if (UInt256.sub reserve amountOut).toNat < balance.toNat then
    UInt256.sub balance (UInt256.sub reserve amountOut) else ⟨0⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapAmount0In
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw balance1 balance0 reserve1 reserve0 dataLen dataPtr
      toWord amount1Out amount0Out : UInt256} {R : List UInt256} {k C : Nat}
    (rd2331 : RD fork uniswapV2PairBytecode I g s0 ⟨2331⟩
      (⟨0⟩ :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k C)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2374⟩
      (swapAmountInWord balance0 reserve0 amount0Out :: balance1 :: balance0 :: reserve1 :: reserve0 ::
        dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  by_cases hp : (UInt256.sub reserve0 amount0Out).toNat < balance0.toNat
  · have r2356 := uniswapV2Pair_seg_2331_2350_taken (by rd_stack)
      (by rw [hmask, hclean0, ugt_one hp]; decide) rd2331
    have r2371 := uniswapV2Pair_block_2356 (by rd_stack) r2356
    have r2374 := uniswapV2Pair_seg_2371_2374 (by rd_stack) r2371
    simp only [rd_block] at r2374
    rw [hmask, u256_land_comm reserve112Mask, hclean0] at r2374
    simpa only [swapAmountInWord, if_pos hp] using ⟨_, _, r2374⟩
  · have r2350 := uniswapV2Pair_seg_2331_2350_fallthrough (by rd_stack)
      (by rw [hmask, hclean0, ugt_zero (Nat.le_of_not_lt hp)]; rfl) rd2331
    have r2371 := uniswapV2Pair_block_2350 (by rd_stack) r2350
    have r2374 := uniswapV2Pair_seg_2371_2374 (by rd_stack) r2371
    simp only [rd_block] at r2374
    simpa only [swapAmountInWord, if_neg hp] using ⟨_, _, r2374⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapAmount1In
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw amount0In balance1 balance0 reserve1 reserve0 dataLen dataPtr
      toWord amount1Out amount0Out : UInt256} {R : List UInt256} {k C : Nat}
    (rd2374 : RD fork uniswapV2PairBytecode I g s0 ⟨2374⟩
      (amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k C)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hov : R.length + 17 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2418⟩
      (swapAmountInWord balance1 reserve1 amount1Out :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 ::
        dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  by_cases hp : (UInt256.sub reserve1 amount1Out).toNat < balance1.toNat
  · have r2400 := uniswapV2Pair_seg_2374_2394_taken (by rd_stack)
      (by rw [hmask, u256_land_comm reserve112Mask, hclean1, ugt_one hp]; decide) rd2374
    have r2415 := uniswapV2Pair_block_2400 (by rd_stack) r2400
    have r2418 := uniswapV2Pair_seg_2415_2418 (by rd_stack) r2415
    simp only [rd_block] at r2418
    rw [hmask, u256_land_comm reserve112Mask, hclean1] at r2418
    simpa only [swapAmountInWord, if_pos hp] using ⟨_, _, r2418⟩
  · have r2394 := uniswapV2Pair_seg_2374_2394_fallthrough (by rd_stack)
      (by rw [hmask, u256_land_comm reserve112Mask, hclean1, ugt_zero (Nat.le_of_not_lt hp)]; rfl) rd2374
    have r2415 := uniswapV2Pair_block_2394 (by rd_stack) r2394
    have r2418 := uniswapV2Pair_seg_2415_2418 (by rd_stack) r2415
    simp only [rd_block] at r2418
    simpa only [swapAmountInWord, if_neg hp] using ⟨_, _, r2418⟩

end UniswapV2Pair
