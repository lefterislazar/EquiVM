import Examples.UniswapV2Pair.MintInternalMintRuntime
import Examples.UniswapV2Pair.Invalid
import Examples.UniswapV2Pair.RuntimeBlocks_016
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxRecDepth 2000000


set_option maxHeartbeats 1000000 in
theorem RD.uniswapMintProportionalMul0Entry
    {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ} {R : List UInt256}
    {feeOn totalSupply amount0 amount1 balance0 balance1 reserve0 reserve1 : UInt256}
    (rd3762 : RD fork uniswapV2PairBytecode ee g s0 ⟨3762⟩
      (totalSupply :: feeOn :: amount1 :: amount0 :: balance1 :: balance0 ::
        reserve1 :: reserve0 :: R) mem aw rdata acc k C)
    (hclean : UInt256.land reserve0 reserve112Mask = reserve0)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨6780⟩
      (totalSupply :: amount0 :: ⟨3791⟩ :: reserve0 :: ⟨3838⟩ :: totalSupply ::
        feeOn :: amount1 :: amount0 :: balance1 :: balance0 :: reserve1 :: reserve0 :: R)
      mem aw rdata acc k' C' := by
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have rd := uniswapV2Pair_block_3762 (by rd_stack) (by rw [h6780]; jump_dest) rd3762
  simp only [rd_block] at rd
  rw [h6780, hmask, hclean] at rd
  exact ⟨_, _, rd⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapMintProportionalMul1Entry
    {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ} {R : List UInt256}
    {feeOn totalSupply amount0 amount1 balance0 balance1 reserve0 reserve1 : UInt256}
    {liquidity0 : UInt256}
    (rd3800 : RD fork uniswapV2PairBytecode ee g s0 ⟨3800⟩
      (liquidity0 :: ⟨3838⟩ :: totalSupply :: feeOn :: amount1 :: amount0 ::
        balance1 :: balance0 :: reserve1 :: reserve0 :: R) mem aw rdata acc k C)
    (hclean : UInt256.land reserve1 reserve112Mask = reserve1)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨6780⟩
      (totalSupply :: amount1 :: ⟨3825⟩ :: reserve1 :: liquidity0 :: ⟨3838⟩ ::
        totalSupply :: feeOn :: amount1 :: amount0 :: balance1 :: balance0 ::
        reserve1 :: reserve0 :: R) mem aw rdata acc k' C' := by
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have rd := uniswapV2Pair_seg_3800_3825 (by rd_stack) (by rw [h6780]; jump_dest) rd3800
  simp only [rd_block] at rd
  rw [h6780, hmask, hclean] at rd
  exact ⟨_, _, rd⟩


end UniswapV2Pair
