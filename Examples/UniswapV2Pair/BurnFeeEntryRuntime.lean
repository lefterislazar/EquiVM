import Examples.UniswapV2Pair.MintFeeCallRuntimeCases
import Examples.UniswapV2Pair.BurnInternalCases
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000


set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeMintFeeEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {balance0 balance1 token0 token1 reserve0 reserve1 : UInt256}
    {R : List UInt256} {k C : ℕ}
    (rd4444 : RD fork uniswapV2PairBytecode I g s0 ⟨4444⟩
      (balance1 :: ⟨0⟩ :: balance0 :: token1 :: token0 :: reserve1 :: reserve0 :: R)
      mem feeToStaticcallActiveWords rdata σ k C)
    (hov : R.length + 24 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨7696⟩
      (reserve1 :: reserve0 :: ⟨4472⟩ :: ⟨0⟩ ::
        uniswapCodeOwnerStorageWord I σ
          (uniswapInternalMintBalanceHashSlot (UInt256.ofNat I.codeOwner.val) mem) ::
        balance1 :: balance0 :: token1 :: token0 :: reserve1 :: reserve0 :: R)
      (uniswapInternalMintBalanceHashMem (UInt256.ofNat I.codeOwner.val) mem)
      feeToStaticcallActiveWords rdata σ k' C' := by
  have hclean := codeOwnerWord_clean I
  have hmem : (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.ofNat I.codeOwner.val).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32)
      (UInt256.ofNat 32).toNat 32 =
      uniswapInternalMintBalanceHashMem (UInt256.ofNat I.codeOwner.val) mem := by
    simp only [uniswapInternalMintBalanceHashMem, hclean]; rfl
  have haw : M (M (M feeToStaticcallActiveWords (UInt256.ofNat 0) ⟨32⟩) (UInt256.ofNat 32) ⟨32⟩)
      (UInt256.ofNat 0) (UInt256.ofNat 64) = feeToStaticcallActiveWords := by decide
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_4444_4472 (by rd_stack) rd4444
  simp only [rd_block] at r
  rw [hmem, haw] at r
  exact ⟨_, _, r⟩

end UniswapV2Pair
