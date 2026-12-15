import Examples.UniswapV2Pair.SwapTransfersRuntime
import Examples.UniswapV2Pair.MemorySteps
import Examples.UniswapV2Pair.MintCommon

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

abbrev swapCallbackSelectorWord : UInt256 := UInt256.shiftLeft ⟨282191964⟩ ⟨224⟩
def swapCallbackHeadMem0 (mem : ByteArray) (ptr _senderWord _amount0Out _amount1Out _dataLen : UInt256) : ByteArray :=
  (swapCallbackSelectorWord : UInt256).toByteArray.write 0 mem ptr.toNat 32
abbrev swapCallbackHeadWords0 (aw ptr : UInt256) : UInt256 :=
  memoryWordActiveWords aw ptr
def swapCallbackHeadMem1 (mem : ByteArray) (ptr senderWord amount0Out amount1Out dataLen : UInt256) : ByteArray :=
  (senderWord : UInt256).toByteArray.write 0 (swapCallbackHeadMem0 mem ptr senderWord amount0Out amount1Out dataLen) (ptr + ⟨4⟩).toNat 32
abbrev swapCallbackHeadWords1 (aw ptr : UInt256) : UInt256 :=
  memoryWordActiveWords (swapCallbackHeadWords0 aw ptr) (ptr + ⟨4⟩)
def swapCallbackHeadMem2 (mem : ByteArray) (ptr senderWord amount0Out amount1Out dataLen : UInt256) : ByteArray :=
  (amount0Out : UInt256).toByteArray.write 0 (swapCallbackHeadMem1 mem ptr senderWord amount0Out amount1Out dataLen) (ptr + ⟨36⟩).toNat 32
abbrev swapCallbackHeadWords2 (aw ptr : UInt256) : UInt256 :=
  memoryWordActiveWords (swapCallbackHeadWords1 aw ptr) (ptr + ⟨36⟩)
def swapCallbackHeadMem3 (mem : ByteArray) (ptr senderWord amount0Out amount1Out dataLen : UInt256) : ByteArray :=
  (amount1Out : UInt256).toByteArray.write 0 (swapCallbackHeadMem2 mem ptr senderWord amount0Out amount1Out dataLen) (ptr + ⟨68⟩).toNat 32
abbrev swapCallbackHeadWords3 (aw ptr : UInt256) : UInt256 :=
  memoryWordActiveWords (swapCallbackHeadWords2 aw ptr) (ptr + ⟨68⟩)
def swapCallbackHeadMem4 (mem : ByteArray) (ptr senderWord amount0Out amount1Out dataLen : UInt256) : ByteArray :=
  (⟨128⟩ : UInt256).toByteArray.write 0 (swapCallbackHeadMem3 mem ptr senderWord amount0Out amount1Out dataLen) (ptr + ⟨100⟩).toNat 32
abbrev swapCallbackHeadWords4 (aw ptr : UInt256) : UInt256 :=
  memoryWordActiveWords (swapCallbackHeadWords3 aw ptr) (ptr + ⟨100⟩)
def swapCallbackHeadMem5 (mem : ByteArray) (ptr senderWord amount0Out amount1Out dataLen : UInt256) : ByteArray :=
  (dataLen : UInt256).toByteArray.write 0 (swapCallbackHeadMem4 mem ptr senderWord amount0Out amount1Out dataLen) (ptr + ⟨132⟩).toNat 32
abbrev swapCallbackHeadWords5 (aw ptr : UInt256) : UInt256 :=
  memoryWordActiveWords (swapCallbackHeadWords4 aw ptr) (ptr + ⟨132⟩)

set_option maxHeartbeats 1000000 in
theorem uniswapSwapCallbackHeadStored
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {ptr aw token1 token0 scratch1 scratch0 reserve1 reserve0
      dataLen dataPtr toWord amount1Out amount0Out : UInt256} {R : List UInt256} {k C : Nat}
    (rd1911 : RD fork uniswapV2PairBytecode I g s0 ⟨1911⟩
      (token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k C)
    (hload : memoryWordLoad mem ⟨64⟩ = ptr) (hw64 : memoryWordActiveWords aw ⟨64⟩ = aw)
    (hov : R.length + 28 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2001⟩
      ((ptr + ⟨132⟩) :: dataLen :: dataPtr :: (ptr + ⟨132⟩) :: (ptr + ⟨100⟩) :: (ptr + ⟨4⟩) ::
        dataLen :: dataPtr :: amount1Out :: amount0Out :: UInt256.ofNat I.source.val :: ⟨282191964⟩ ::
        UInt256.land solcAddrMask toWord :: token1 :: token0 :: scratch1 :: scratch0 ::
        reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
      (swapCallbackHeadMem5 mem ptr (UInt256.land solcAddrMask (UInt256.ofNat I.source.val))
        amount0Out amount1Out dataLen) (swapCallbackHeadWords5 aw ptr) rdata σ k' C' := by
  have hL : memLoad (UInt256.ofNat 64) mem = ptr := hload
  have hW : M aw (UInt256.ofNat 64) ⟨32⟩ = aw := hw64
  have h4 : UInt256.ofNat 4 + ptr = ptr + ⟨4⟩ := u256_add_comm _ _
  have hstep : ∀ (c d : UInt256), c + UInt256.ofNat 32 = d →
      UInt256.ofNat 32 + (ptr + c) = ptr + d := by
    intro c d hc
    rw [← hc, u256_add_comm (UInt256.ofNat 32), u256_add_assoc]
  have h36 := hstep ⟨4⟩ ⟨36⟩ (by decide)
  have h68 := hstep ⟨36⟩ ⟨68⟩ (by decide)
  have h100 := hstep ⟨68⟩ ⟨100⟩ (by decide)
  have h132 := hstep ⟨100⟩ ⟨132⟩ (by decide)
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have hsel : UInt256.shiftLeft (UInt256.land (UInt256.ofNat 4294967295) (UInt256.ofNat 282191964))
      (UInt256.ofNat 224) = swapCallbackSelectorWord := by decide
  have hsub : UInt256.sub (ptr + ⟨132⟩) (ptr + ⟨4⟩) = ⟨128⟩ := by
    rw [show (⟨132⟩ : UInt256) = ⟨4⟩ + ⟨128⟩ from by decide, ← u256_add_assoc]
    simpa only [u256_ofNat_toNat] using!
      usub_uadd_lit_cancel_mod (base := (ptr + ⟨4⟩).toNat) (n := 128) (ptr + (⟨4⟩ : UInt256)).val.isLt (by decide)
  have r1999 := uniswapV2Pair_block_1911 (by rd_stack) rd1911
  have r2001 := uniswapV2Pair_seg_1999_2001 (by rd_stack) r1999
  simp only [rd_block] at r2001
  rw [hL, hW, h4] at r2001
  rw [h36] at r2001
  rw [h68] at r2001
  rw [h100] at r2001
  rw [h132] at r2001
  rw [hsub, hmask, solcAddrMask_idem_left_left, hsel] at r2001
  exact ⟨_, _, r2001⟩

end UniswapV2Pair
