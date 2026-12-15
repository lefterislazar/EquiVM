import Examples.UniswapV2Pair.StackRoutines
import Examples.UniswapV2Pair.BurnAmountsRuntime
import Examples.UniswapV2Pair.ErrorStringCopyRoutines
import Examples.UniswapV2Pair.RuntimeSegments
import Examples.UniswapV2Pair.RuntimeBlocks_019

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmountsGuardCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {totalSupply feeOn liquidity balance0 balance1
      token0 token1 reserve0 reserve1 amount0 amount1 : UInt256} {R : List UInt256} {k C : ℕ}
    (rd4533 : RD fork uniswapV2PairBytecode I g s0 ⟨4533⟩
      (totalSupply :: feeOn :: liquidity :: balance1 :: balance0 :: token1 :: token0 ::
        reserve1 :: reserve0 :: amount1 :: amount0 :: R)
      mem feeToStaticcallActiveWords rdata σ k C)
    (_hmem : mem.size = 164)
    (_hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hov : R.length + 24 ≤ 1024) :
    (¬ (0 < amount0.toNat ∧ 0 < amount1.toNat)) ∧ RDrev fork uniswapV2PairBytecode g s0 ∨
    (0 < amount0.toNat ∧ 0 < amount1.toNat) ∧ ∃ k' C',
      RD fork uniswapV2PairBytecode I g s0 ⟨8302⟩
        (liquidity :: UInt256.ofNat I.codeOwner.val :: ⟨4617⟩ ::
          totalSupply :: feeOn :: liquidity :: balance1 :: balance0 :: token1 :: token0 ::
          reserve1 :: reserve0 :: amount1 :: amount0 :: R)
        mem feeToStaticcallActiveWords rdata σ k' C' := by
  by_cases hp0 : 0 < amount0.toNat
  · have hg0 : UInt256.gt amount0 (UInt256.ofNat 0) = ⟨1⟩ := ugt_one hp0
    have r := uniswapV2Pair_seg_4533_4543_fallthrough (by rd_stack) (by rw [hg0]; decide) rd4533
    simp only [rd_block] at r
    have r := uniswapV2Pair_block_4543 (by rd_stack) r
    simp only [rd_block] at r
    by_cases hp1 : 0 < amount1.toNat
    · have hg1 : UInt256.gt amount1 (UInt256.ofNat 0) = ⟨1⟩ := ugt_one hp1
      rw [hg1] at r
      have r := uniswapV2Pair_block_4548_taken (by rd_stack) (by decide) r
      simp only [rd_block] at r
      have r := uniswapV2Pair_block_4607 (by rd_stack) r
      simp only [rd_block] at r
      exact Or.inr ⟨⟨hp0, hp1⟩, _, _, r⟩
    · have hg1 : UInt256.gt amount1 (UInt256.ofNat 0) = ⟨0⟩ :=
        ugt_zero (by change amount1.toNat ≤ 0; omega)
      rw [hg1] at r
      have r := uniswapV2Pair_block_4548_fallthrough (by rd_stack) rfl r
      simp only [rd_block] at r
      exact Or.inl ⟨fun h => hp1 h.2, uniswapV2Pair_block_4553 (by rd_stack) r⟩
  · have hg0 : UInt256.gt amount0 (UInt256.ofNat 0) = ⟨0⟩ :=
      ugt_zero (by change amount0.toNat ≤ 0; omega)
    have r := uniswapV2Pair_seg_4533_4543_taken (by rd_stack) (by rw [hg0]; decide) rd4533
    simp only [rd_block] at r
    rw [hg0] at r
    have r := uniswapV2Pair_block_4548_fallthrough (by rd_stack) rfl r
    simp only [rd_block] at r
    exact Or.inl ⟨fun h => hp0 h.1, uniswapV2Pair_block_4553 (by rd_stack) r⟩

end UniswapV2Pair
