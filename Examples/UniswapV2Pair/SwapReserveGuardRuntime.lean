import Examples.UniswapV2Pair.SwapOutputGuardRuntime
import Examples.UniswapV2Pair.GetReserves
import Examples.UniswapV2Pair.RuntimeBlocks_010

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapSwapRuntimeReservesLoaded
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {R : List UInt256} {k C : Nat}
    (rd1628 : RD fork uniswapV2PairBytecode I g s0 ⟨1628⟩ R mem aw rdata σ k C)
    (hov : R.length + 10 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨1645⟩
      (reserve1Word σ I :: reserve0Word σ I :: R) mem aw rdata σ k' C' := by
  have r2852 := uniswapV2Pair_block_1628 (by rd_stack) rd1628
  obtain ⟨_, _, r1639⟩ := RD.uniswapGetReservesRoutine r2852 (by jump_dest) (by rd_stack)
  exact ⟨_, _, uniswapV2Pair_seg_1639_1645 (by rd_stack) r1639⟩

set_option maxHeartbeats 1000000 in
theorem uniswapSwapReserveGuardRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw reserve1 reserve0 dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd1645 : RD fork uniswapV2PairBytecode I g s0 ⟨1645⟩
      (reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
      mem aw rdata σ k C)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hov : R.length + 17 ≤ 1024) :
    (¬ (amount0Out.toNat < reserve0.toNat ∧ amount1Out.toNat < reserve1.toNat)) ∧
      RDrev fork uniswapV2PairBytecode g s0 ∨
    (amount0Out.toNat < reserve0.toNat ∧ amount1Out.toNat < reserve1.toNat) ∧ ∃ k' C',
      RD fork uniswapV2PairBytecode I g s0 ⟨1735⟩
        (reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
        mem aw rdata σ k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  by_cases hp0 : amount0Out.toNat < reserve0.toNat
  · have h0 : UInt256.lt amount0Out (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
        (UInt256.ofNat 112)) (UInt256.ofNat 1)) reserve0) = ⟨1⟩ := by
      rw [hmask, u256_land_comm, hclean0]; exact ult_one hp0
    have r1663 := uniswapV2Pair_seg_1645_1663_fallthrough (by rd_stack) (by rw [h0]; decide) rd1645
    have r1676 := uniswapV2Pair_block_1663 (by rd_stack) r1663
    by_cases hp1 : amount1Out.toNat < reserve1.toNat
    · have h1 : UInt256.lt amount1Out (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
          (UInt256.ofNat 112)) (UInt256.ofNat 1)) reserve1) = ⟨1⟩ := by
        rw [hmask, u256_land_comm, hclean1]; exact ult_one hp1
      have r1735 := uniswapV2Pair_block_1676_taken (by rd_stack) (by rw [h1]; decide) r1676
      exact Or.inr ⟨⟨hp0, hp1⟩, _, _, r1735⟩
    · have h1 : UInt256.lt amount1Out (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
          (UInt256.ofNat 112)) (UInt256.ofNat 1)) reserve1) = ⟨0⟩ := by
        rw [hmask, u256_land_comm, hclean1]; exact ult_zero (Nat.le_of_not_lt hp1)
      have r1681 := uniswapV2Pair_block_1676_fallthrough (by rd_stack) (by rw [h1]; rfl) r1676
      exact Or.inl ⟨fun h => hp1 h.2, uniswapV2Pair_block_1681 (by rd_stack) r1681⟩
  · have h0 : UInt256.lt amount0Out (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
        (UInt256.ofNat 112)) (UInt256.ofNat 1)) reserve0) = ⟨0⟩ := by
      rw [hmask, u256_land_comm, hclean0]; exact ult_zero (Nat.le_of_not_lt hp0)
    have r1676 := uniswapV2Pair_seg_1645_1663_taken (by rd_stack) (by rw [h0]; decide) rd1645
    have r1681 := uniswapV2Pair_block_1676_fallthrough (by rd_stack) (by rw [h0]; rfl) r1676
    exact Or.inl ⟨fun h => hp0 h.1, uniswapV2Pair_block_1681 (by rd_stack) r1681⟩

end UniswapV2Pair
