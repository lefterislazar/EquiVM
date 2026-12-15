import Examples.UniswapV2Pair.QuadDynamicMemory
import Examples.UniswapV2Pair.SwapUpdateRuntime

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapEmitEvent {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {amount1In amount0In balance1 balance0 reserve1 reserve0 dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {aw ptr : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {σ : AccountMap}
    (rd2712 : RD fork uniswapV2PairBytecode I g s0 ⟨2712⟩
      (amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata σ k C)
    (hin : 96 ≤ mem.size) (hlo : 96 ≤ ptr.toNat) (hgap : ptr.toNat - mem.size < USize.size)
    (hfit : ptr.toNat + 159 < UInt256.size) (haw : aw.toNat * 32 < UInt256.size)
    (_hcover : ptr.toNat + 64 ≤ aw.toNat * 32) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hperm : I.perm = true) (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2797⟩
      (amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R)
      (quadDynamicMem mem ptr amount0In amount1In amount0Out amount1Out)
      (quadDynamicWords aw ptr) rdata σ k' C' := by
  have h64 : (⟨64⟩ : UInt256).toNat + 32 ≤ aw.toNat * 32 := by change 64 + 32 ≤ _; omega
  have hw64 : M aw (UInt256.ofNat 64) ⟨32⟩ = aw := UInt256_M_same_of_cover aw ⟨64⟩ haw h64
  have hload : memLoad (UInt256.ofNat 64) mem = ptr := mloadWordValue_of_readWithPadding
    (by change 64 < _; omega) hread
  have hc64 : UInt256.ofNat 64 + ptr = ptr + ⟨64⟩ := u256_add_comm _ _
  have hc96 : ptr + UInt256.ofNat 96 = ptr + ⟨64⟩ + ⟨32⟩ := by
    rw [u256_add_assoc]; rfl
  obtain ⟨hmLog, hwLog64⟩ :=
    quadDynamicMem_mload64 aw ptr amount0In amount1In amount0Out amount1Out hin hlo hgap hfit haw hread
  have hwLog := UInt256_M_same_of_cover_len (quadDynamicWords aw ptr) ptr 128
    (quadDynamicWords_bounds aw ptr haw hfit).2
  have r := uniswapV2Pair_seg_2712_2797 (by rd_stack) hperm rd2712
  simp only [rd_block] at r
  rw [hload, hw64, hc64, hc96] at r
  have r' : RD fork uniswapV2PairBytecode I g s0 (UInt256.ofNat 2797)
      (amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R)
      (quadDynamicMem mem ptr amount0In amount1In amount0Out amount1Out)
      (M (M (quadDynamicWords aw ptr) (UInt256.ofNat 64) ⟨32⟩)
        (memLoad (UInt256.ofNat 64) (quadDynamicMem mem ptr amount0In amount1In amount0Out amount1Out))
        (UInt256.ofNat 128 + UInt256.sub ptr
          (memLoad (UInt256.ofNat 64) (quadDynamicMem mem ptr amount0In amount1In amount0Out amount1Out))))
      rdata σ _ _ := r
  rw [show memLoad (UInt256.ofNat 64) (quadDynamicMem mem ptr amount0In amount1In amount0Out amount1Out) = ptr
      from hmLog,
    show M (quadDynamicWords aw ptr) (UInt256.ofNat 64) ⟨32⟩ = quadDynamicWords aw ptr from hwLog64,
    u256_sub_self, show UInt256.ofNat 128 + ⟨0⟩ = ⟨128⟩ by decide,
    show M (quadDynamicWords aw ptr) ptr ⟨128⟩ = quadDynamicWords aw ptr from hwLog] at r'
  exact ⟨_, _, r'⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapUnlockAndStop {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {amount1In amount0In balance1 balance0 reserve1 reserve0 dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {aw : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {σ : AccountMap}
    (rd2797 : RD fork uniswapV2PairBytecode I g s0 ⟨2797⟩
      (amount1In :: amount0In :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: ⟨570⟩ :: R) mem aw rdata σ k C)
    (hperm : I.perm = true) (hov : R.length + 14 ≤ 1024) :
    RDret fork uniswapV2PairBytecode g s0 (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨1⟩) ByteArray.empty := by
  obtain ⟨_, _, r570⟩ := uniswapV2Pair_seg_2797_2814 (by rd_stack) hperm (by jump_dest) rd2797
  exact uniswapV2Pair_block_570 (by rd_stack) r570

end UniswapV2Pair
