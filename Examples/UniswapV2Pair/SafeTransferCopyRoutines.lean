import Examples.UniswapV2Pair.MemorySteps
import Examples.UniswapV2Pair.SkimSafeTransferReturn
import Examples.UniswapV2Pair.RuntimeBlocks_024
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferCopyWord
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {src dst len aw word : UInt256} {R : List UInt256} {k C : Nat}
    (rd6512 : RD fork uniswapV2PairBytecode I g s0 ⟨6512⟩ (src :: dst :: len :: R) mem aw rdata σ k C)
    (hlen : UInt256.lt len ⟨32⟩ = ⟨0⟩) (hload : memoryWordLoad mem src = word)
    (haw : memoryWordActiveWords aw src = aw) (hov : R.length + 8 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6512⟩
      ((⟨32⟩ + src) :: (⟨32⟩ + dst) :: (len + UInt256.lnot ⟨31⟩) :: R)
      (word.toByteArray.write 0 mem dst.toNat 32) (memoryWordActiveWords aw dst) rdata σ k' C' := by
  have r1 := uniswapV2Pair_block_6512_fallthrough (by rd_stack) hlen rd6512
  have r2 := uniswapV2Pair_block_6521 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad src mem = word from hload, show M aw src ⟨32⟩ = aw from haw] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferCopyTail4
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {src dst aw sourceWord : UInt256} {R : List UInt256} {k C : Nat}
    (rd6512 : RD fork uniswapV2PairBytecode I g s0 ⟨6512⟩ (src :: dst :: ⟨4⟩ :: R) mem aw rdata σ k C)
    (hloadSrc : memoryWordLoad mem src = sourceWord)
    (hawSrc : memoryWordActiveWords aw src = aw)
    (hloadDst : memoryWordLoad mem dst = ⟨0⟩)
    (hawDst : memoryWordActiveWords (memoryWordActiveWords aw dst) dst = memoryWordActiveWords aw dst)
    (hov : R.length + 8 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6575⟩ R
      ((UInt256.lor (UInt256.land sourceWord (UInt256.lnot skimSafeTransferTailMask))
        (UInt256.land ⟨0⟩ skimSafeTransferTailMask)).toByteArray.write 0 mem dst.toNat 32)
      (memoryWordActiveWords aw dst) rdata σ k' C' := by
  have r1 := uniswapV2Pair_block_6512_taken (by rd_stack) (by decide) rd6512
  have r2 := uniswapV2Pair_seg_6543_6575 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad src mem = sourceWord from hloadSrc, show memLoad dst mem = ⟨0⟩ from hloadDst,
    show M aw src ⟨32⟩ = aw from hawSrc, show M (M aw dst ⟨32⟩) dst ⟨32⟩ = M aw dst ⟨32⟩ from hawDst]
    at r2
  exact ⟨_, _, r2⟩

end UniswapV2Pair
