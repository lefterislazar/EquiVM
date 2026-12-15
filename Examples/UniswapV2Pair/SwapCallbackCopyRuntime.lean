import Examples.UniswapV2Pair.SwapCallbackHeadRuntime
import Examples.UniswapV2Pair.CalldataCopyStep

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

abbrev swapCallbackPaddedLen (dataLen : UInt256) : UInt256 :=
  UInt256.land (dataLen + ⟨31⟩) (UInt256.lnot ⟨31⟩)
def swapCallbackCopyMem (calldata mem : ByteArray) (ptr dataPtr dataLen : UInt256) : ByteArray :=
  calldata.write dataPtr.toNat mem (ptr + ⟨164⟩).toNat dataLen.toNat
def swapCallbackPaddedMem (calldata mem : ByteArray) (ptr dataPtr dataLen : UInt256) : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0 (swapCallbackCopyMem calldata mem ptr dataPtr dataLen)
    ((ptr + ⟨164⟩) + dataLen).toNat 32
abbrev swapCallbackCopyWords (aw ptr dataLen : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M aw.toNat (ptr + ⟨164⟩).toNat dataLen.toNat)
abbrev swapCallbackPaddedWords (aw ptr dataLen : UInt256) : UInt256 :=
  memoryWordActiveWords (swapCallbackCopyWords aw ptr dataLen) ((ptr + ⟨164⟩) + dataLen)

set_option maxHeartbeats 1000000 in
theorem uniswapSwapCallbackPayloadCopied
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {ptr aw dataLen dataPtr amount1Out amount0Out senderWord selector target : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd2001 : RD fork uniswapV2PairBytecode I g s0 ⟨2001⟩
      ((ptr + ⟨132⟩) :: dataLen :: dataPtr :: (ptr + ⟨132⟩) :: (ptr + ⟨100⟩) :: (ptr + ⟨4⟩) ::
        dataLen :: dataPtr :: amount1Out :: amount0Out :: senderWord :: selector :: target :: R)
      mem aw rdata σ k C)
    (hov : R.length + 18 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2041⟩
      (((ptr + ⟨164⟩) + swapCallbackPaddedLen dataLen) :: selector :: target :: R)
      (swapCallbackPaddedMem I.calldata mem ptr dataPtr dataLen)
      (swapCallbackPaddedWords aw ptr dataLen) rdata σ k' C' := by
  have h164 : UInt256.ofNat 32 + (ptr + ⟨132⟩) = ptr + ⟨164⟩ := by
    rw [u256_add_comm (UInt256.ofNat 32), u256_add_assoc]; rfl
  have r := uniswapV2Pair_seg_2001_2041 (by rd_stack) rd2001
  simp only [rd_block] at r
  rw [h164] at r
  exact ⟨_, _, r⟩

end UniswapV2Pair
