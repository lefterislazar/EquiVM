import Examples.UniswapV2Pair.ErrorDynamicRuntime
import Examples.UniswapV2Pair.Routines
import Examples.UniswapV2Pair.RuntimeBlocks_026

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapUpdateOverflowGuardFirstToRevert {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {aw : UInt256} {reserve1 reserve0 balance1 balance0 : UInt256}
    {R : List UInt256} {mem : ByteArray} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6959⟩
      (reserve1 :: reserve0 :: balance1 :: balance0 :: R) mem aw rdata acc
      k C)
    (hfail0 : UniswapV2Pair.reserve112Mask.toNat < balance0.toNat)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨6994⟩
      (reserve1 :: reserve0 :: balance1 :: balance0 :: R) mem aw rdata acc k' C' := by
  have hgt0 : UInt256.gt balance0 UniswapV2Pair.reserve112Mask = ⟨1⟩ := ugt_one hfail0
  have rd6989 := uniswapV2Pair_block_6959_taken (by rd_stack) (by erw [hgt0]; decide) h
  exact ⟨_, _, uniswapV2Pair_block_6989_fallthrough (by rd_stack) (by erw [hgt0]; decide) rd6989⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapUpdateOverflowGuardSecondToRevert {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {aw : UInt256} {reserve1 reserve0 balance1 balance0 : UInt256}
    {R : List UInt256} {mem : ByteArray} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6959⟩
      (reserve1 :: reserve0 :: balance1 :: balance0 :: R) mem aw rdata acc
      k C)
    (hfit0 : balance0.toNat ≤ UniswapV2Pair.reserve112Mask.toNat)
    (hfail1 : UniswapV2Pair.reserve112Mask.toNat < balance1.toNat)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨6994⟩
      (reserve1 :: reserve0 :: balance1 :: balance0 :: R) mem aw rdata acc k' C' := by
  have hgt0 : UInt256.gt balance0 UniswapV2Pair.reserve112Mask = ⟨0⟩ := ugt_zero hfit0
  have hgt1 : UInt256.gt balance1 UniswapV2Pair.reserve112Mask = ⟨1⟩ := ugt_one hfail1
  have rd6977 := uniswapV2Pair_block_6959_fallthrough (by rd_stack) (by erw [hgt0]; decide) h
  have rd6989 := uniswapV2Pair_block_6977 (by rd_stack) rd6977
  exact ⟨_, _, uniswapV2Pair_block_6989_fallthrough (by rd_stack) (by erw [hgt1]; decide) rd6989⟩

theorem RD.uniswapUpdateOverflowStringRevertTail_dynamic
    {g : Sat256} {s0 : State} {I : ExecutionEnv} {k C : Nat}
    {R : List UInt256} {mem rdata : ByteArray} {aw ptr : UInt256}
    {acc : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨6994⟩ R mem aw rdata acc k C)
    (_hin : 96 ≤ mem.size) (_hlo : 96 ≤ ptr.toNat) (_hgap : ptr.toNat - mem.size < USize.size)
    (_hfit : ptr.toNat + 131 < UInt256.size) (_haw : aw.toNat * 32 < UInt256.size)
    (_hawLo : 96 ≤ aw.toNat * 32) (_hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 5 ≤ 1024) : RDrev fork uniswapV2PairBytecode g s0 := by
  exact uniswapV2Pair_block_6994 (by omega) rd

theorem RD.uniswapUpdateOverflowReverts_dynamic
    {g : Sat256} {s0 : State} {I : ExecutionEnv} {k C : Nat}
    {reserve1 reserve0 balance1 balance0 aw ptr : UInt256} {R : List UInt256} {mem rdata : ByteArray}
    {acc : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨6959⟩
      (reserve1 :: reserve0 :: balance1 :: balance0 :: R) mem aw rdata acc k C)
    (hbad : reserve112Mask.toNat < balance0.toNat ∨ reserve112Mask.toNat < balance1.toNat)
    (hin : 96 ≤ mem.size) (hlo : 96 ≤ ptr.toNat) (hgap : ptr.toNat - mem.size < USize.size)
    (hfit : ptr.toNat + 131 < UInt256.size) (haw : aw.toNat * 32 < UInt256.size)
    (hawLo : 96 ≤ aw.toNat * 32) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 9 ≤ 1024) : RDrev fork uniswapV2PairBytecode g s0 := by
  have hentry : ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6994⟩
      (reserve1 :: reserve0 :: balance1 :: balance0 :: R) mem aw rdata acc k' C' := by
    by_cases hfirst : reserve112Mask.toNat < balance0.toNat
    · exact RD.uniswapUpdateOverflowGuardFirstToRevert rd hfirst hov
    · exact RD.uniswapUpdateOverflowGuardSecondToRevert rd (by omega) (hbad.resolve_left hfirst) hov
  obtain ⟨_, _, rd6994⟩ := hentry
  exact RD.uniswapUpdateOverflowStringRevertTail_dynamic rd6994 hin hlo hgap hfit haw hawLo hread
    (by simp only [List.length_cons]; omega)

end UniswapV2Pair
