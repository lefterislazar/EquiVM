import Examples.UniswapV2Pair.SwapAdjustmentRuntime
import Examples.UniswapV2Pair.StackRoutines

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000

abbrev swapInvariantReserveWord (reserve0 reserve1 : UInt256) : UInt256 :=
  UInt256.mul (UInt256.mul reserve0 reserve1) ⟨1000000⟩

theorem swapInvariantReserveFits (reserve0 reserve1 : UInt256)
    (hc0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hc1 : UInt256.land reserve1 reserve112Mask = reserve1) :
    reserve0.toNat * reserve1.toNat < UInt256.size ∧
    (UInt256.mul reserve0 reserve1).toNat * 1000000 < UInt256.size := by
  have h0 : reserve0.toNat < 2 ^ 112 := by rw [← hc0]; exact reserve112Word_lt _
  have h1 : reserve1.toNat < 2 ^ 112 := by rw [← hc1]; exact reserve112Word_lt _
  have hp := Nat.mul_lt_mul_of_lt_of_lt h0 h1
  have hnum : (2 ^ 112 * 2 ^ 112) * 1000000 < UInt256.size := by decide
  have hprod : reserve0.toNat * reserve1.toNat < UInt256.size := by omega
  refine ⟨hprod, ?_⟩
  rw [u256_mul_toNat, Nat.mod_eq_of_lt hprod]
  exact lt_trans (Nat.mul_lt_mul_of_pos_right hp (by decide)) hnum

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapInvariantProductEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw adjusted1 adjusted0 amount1In amount0In balance1 balance0 reserve1 reserve0 : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd2570 : RD fork uniswapV2PairBytecode I g s0 ⟨2570⟩
      (adjusted1 :: adjusted0 :: amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: R)
      mem aw rdata σ k C)
    (hc0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hc1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hov : R.length + 23 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6780⟩
      (adjusted1 :: adjusted0 :: ⟨2632⟩ :: swapInvariantReserveWord reserve0 reserve1 ::
        adjusted1 :: adjusted0 :: amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: R)
      mem aw rdata σ k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by decide
  have rMul0 := uniswapV2Pair_seg_2570_2604 (by rd_stack) (by rw [h6780]; jump_dest) rd2570
  simp only [rd_block] at rMul0
  rw [h6780, hmask, u256_land_comm reserve112Mask, hc0, hc1] at rMul0
  obtain ⟨hp, hs⟩ := swapInvariantReserveFits reserve0 reserve1 hc0 hc1
  obtain ⟨_, _, rd2604⟩ := RD.uniswapSafeMathMulSuccess rMul0 hp (by jump_dest)
    (by simp only [List.length_cons]; omega)
  have rMul1 := uniswapV2Pair_block_2604 (by rd_stack) (by rw [h6780]; jump_dest) rd2604
  rw [h6780] at rMul1
  obtain ⟨_, _, rd2616⟩ := RD.uniswapSafeMathMulSuccess rMul1 hs (by jump_dest)
    (by simp only [List.length_cons]; omega)
  have rMul2 := uniswapV2Pair_block_2616 (by rd_stack) (by rw [h6780]; jump_dest) rd2616
  rw [h6780] at rMul2
  exact ⟨_, _, rMul2⟩

abbrev swapInvariantValid (adjusted0 adjusted1 reserve0 reserve1 : UInt256) : Prop :=
  adjusted0.toNat * adjusted1.toNat < UInt256.size ∧
    (swapInvariantReserveWord reserve0 reserve1).toNat ≤ (UInt256.mul adjusted0 adjusted1).toNat

set_option maxHeartbeats 1000000 in
theorem uniswapSwapInvariantRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw ptr adjusted1 adjusted0 amount1In amount0In balance1 balance0 reserve1 reserve0 : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd2570 : RD fork uniswapV2PairBytecode I g s0 ⟨2570⟩
      (adjusted1 :: adjusted0 :: amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: R)
      mem aw rdata σ k C)
    (hc0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hc1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hin : 96 ≤ mem.size) (hlo : 96 ≤ ptr.toNat) (hgap : ptr.toNat - mem.size < USize.size)
    (hfitPtr : ptr.toNat + 131 < UInt256.size) (haw : aw.toNat * 32 < UInt256.size)
    (hawLo : 96 ≤ aw.toNat * 32) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 23 ≤ 1024) :
    (¬ swapInvariantValid adjusted0 adjusted1 reserve0 reserve1) ∧ RDrev fork uniswapV2PairBytecode g s0 ∨
    swapInvariantValid adjusted0 adjusted1 reserve0 reserve1 ∧ ∃ k' C',
      RD fork uniswapV2PairBytecode I g s0 ⟨2701⟩
        (amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: R)
        mem aw rdata σ k' C' := by
  obtain ⟨_, _, rdMul⟩ := RD.uniswapSwapInvariantProductEntry rd2570 hc0 hc1 hov
  by_cases hfit : adjusted0.toNat * adjusted1.toNat < UInt256.size
  · obtain ⟨_, _, rd2632⟩ := RD.uniswapSafeMathMulSuccess rdMul hfit (by jump_dest)
      (by simp only [List.length_cons]; omega)
    by_cases hle : (swapInvariantReserveWord reserve0 reserve1).toNat ≤ (UInt256.mul adjusted0 adjusted1).toNat
    · have r2698 := uniswapV2Pair_block_2632_taken (by rd_stack) (by rw [ult_zero hle]; decide) rd2632
      have rd2701 := uniswapV2Pair_seg_2698_2701 (by rd_stack) r2698
      exact Or.inr ⟨⟨hfit, hle⟩, _, _, rd2701⟩
    · have r2639 := uniswapV2Pair_block_2632_fallthrough (by rd_stack)
        (by rw [ult_one (Nat.lt_of_not_ge hle)]; rfl) rd2632
      exact Or.inl ⟨fun h ↦ hle h.2, uniswapV2Pair_block_2639 (by rd_stack) r2639⟩
  · exact Or.inl ⟨fun h ↦ hfit h.1, RD.uniswapSafeMathMulOverflow_dynamic rdMul
      (Nat.le_of_not_lt hfit) hin hlo hgap hfitPtr haw hawLo hread
      (by simp only [List.length_cons]; omega)⟩

end UniswapV2Pair
