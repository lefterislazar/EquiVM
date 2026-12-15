import Examples.UniswapV2Pair.SwapInputRuntime

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapSwapInputGuardRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw amount1In amount0In : UInt256} {R : List UInt256} {k C : Nat}
    (rd2418 : RD fork uniswapV2PairBytecode I g s0 ⟨2418⟩
      (amount1In :: amount0In :: R) mem aw rdata σ k C)
    (hov : R.length + 12 ≤ 1024) :
    (¬ (0 < amount0In.toNat ∨ 0 < amount1In.toNat)) ∧ RDrev fork uniswapV2PairBytecode g s0 ∨
    (0 < amount0In.toNat ∨ 0 < amount1In.toNat) ∧ ∃ k' C',
      RD fork uniswapV2PairBytecode I g s0 ⟨2491⟩
        (amount1In :: amount0In :: R) mem aw rdata σ k' C' := by
  by_cases hp0 : 0 < amount0In.toNat
  · have h0 : UInt256.gt amount0In (UInt256.ofNat 0) = ⟨1⟩ := ugt_one hp0
    have r2432 := uniswapV2Pair_seg_2418_2427_taken (by rd_stack) (by rw [h0]; decide) rd2418
    have r2491 := uniswapV2Pair_block_2432_taken (by rd_stack) (by rw [h0]; decide) r2432
    exact Or.inr ⟨Or.inl hp0, _, _, r2491⟩
  · have h0 : UInt256.gt amount0In (UInt256.ofNat 0) = ⟨0⟩ :=
      ugt_zero (by change amount0In.toNat ≤ 0; omega)
    have r2427 := uniswapV2Pair_seg_2418_2427_fallthrough (by rd_stack) (by rw [h0]; rfl) rd2418
    have r2432 := uniswapV2Pair_block_2427 (by rd_stack) r2427
    by_cases hp1 : 0 < amount1In.toNat
    · have h1 : UInt256.gt amount1In (UInt256.ofNat 0) = ⟨1⟩ := ugt_one hp1
      have r2491 := uniswapV2Pair_block_2432_taken (by rd_stack) (by rw [h1]; decide) r2432
      exact Or.inr ⟨Or.inr hp1, _, _, r2491⟩
    · have h1 : UInt256.gt amount1In (UInt256.ofNat 0) = ⟨0⟩ :=
        ugt_zero (by change amount1In.toNat ≤ 0; omega)
      have r2437 := uniswapV2Pair_block_2432_fallthrough (by rd_stack) (by rw [h1]; rfl) r2432
      exact Or.inl ⟨by omega, uniswapV2Pair_block_2437 (by rd_stack) r2437⟩

end UniswapV2Pair
