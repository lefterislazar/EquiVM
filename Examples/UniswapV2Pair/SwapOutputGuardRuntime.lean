import Examples.UniswapV2Pair.SwapLock
import Examples.UniswapV2Pair.ErrorStringCopyCore
import Examples.UniswapV2Pair.RuntimeBlocks_009
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapSwapOutputGuardRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd1556 : RD fork uniswapV2PairBytecode I g s0 ⟨1556⟩
      (dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k C)
    (hov : R.length + 15 ≤ 1024) :
    (¬ (0 < amount0Out.toNat ∨ 0 < amount1Out.toNat)) ∧ RDrev fork uniswapV2PairBytecode g s0 ∨
    (0 < amount0Out.toNat ∨ 0 < amount1Out.toNat) ∧ ∃ k' C',
      RD fork uniswapV2PairBytecode I g s0 ⟨1628⟩
        (dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k' C' := by
  by_cases hp0 : 0 < amount0Out.toNat
  · have hnz : amount0Out ≠ ⟨0⟩ := by intro h; rw [h] at hp0; contradiction
    have r1569 := uniswapV2Pair_seg_1556_1564_taken (by rd_stack)
      (by rw [isZero_eq_zero_of_ne hnz]; decide) rd1556
    have r1628 := uniswapV2Pair_block_1569_taken (by rd_stack)
      (by rw [isZero_eq_zero_of_ne hnz]; decide) r1569
    exact Or.inr ⟨Or.inl hp0, _, _, r1628⟩
  · have hz : amount0Out = ⟨0⟩ := uint256_toNat_eq_zero (by omega)
    have r1564 := uniswapV2Pair_seg_1556_1564_fallthrough (by rd_stack) (by rw [hz]; decide) rd1556
    have r1569 := uniswapV2Pair_block_1564 (by rd_stack) r1564
    by_cases hp1 : 0 < amount1Out.toNat
    · have r1628 := uniswapV2Pair_block_1569_taken (by rd_stack)
        (by rw [ugt_one (b := UInt256.ofNat 0) hp1]; decide) r1569
      exact Or.inr ⟨Or.inr hp1, _, _, r1628⟩
    · have r1574 := uniswapV2Pair_block_1569_fallthrough (by rd_stack)
        (by rw [ugt_zero (b := UInt256.ofNat 0) (by change amount1Out.toNat ≤ 0; omega)]; rfl) r1569
      exact Or.inl ⟨by omega, uniswapV2Pair_block_1574 (by rd_stack) r1574⟩
end UniswapV2Pair
