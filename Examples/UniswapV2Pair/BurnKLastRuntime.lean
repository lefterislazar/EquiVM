import Examples.UniswapV2Pair.Routines
import Examples.UniswapV2Pair.RuntimeBlocks_020

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000


set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnAfterUpdateFeeOff {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {supply fee aw : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {acc : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4885⟩ (supply :: fee :: R) mem aw rdata acc k C)
    (hfee : fee = ⟨0⟩) (hov : R.length + 4 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4933⟩ (supply :: fee :: R) mem aw rdata acc k' C' := by
  exact ⟨_, _, uniswapV2Pair_block_4885_taken (by rd_stack) (by rw [hfee]; decide) rd⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnAfterUpdateFeeOn {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {supply fee aw : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {σ : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4885⟩ (supply :: fee :: R) mem aw rdata σ k C)
    (hfee : fee ≠ ⟨0⟩)
    (hfit : (UInt256.land (solcSlotWordAt ⟨8⟩ σ I) reserve112Mask).toNat *
      (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σ I) reserve112Shift) reserve112Mask).toNat < UInt256.size)
    (hperm : I.perm = true) (hov : R.length + 11 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4933⟩ (supply :: fee :: R) mem aw rdata
      (sstoreAccountMap I.codeOwner σ ⟨11⟩
        (UInt256.mul (UInt256.land (solcSlotWordAt ⟨8⟩ σ I) reserve112Mask)
          (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σ I) reserve112Shift) reserve112Mask))) k' C' := by
  let slot8 := solcSlotWordAt ⟨8⟩ σ I
  let packedReserve0 := UInt256.land slot8 reserve112Mask
  let packedReserve1 := UInt256.land (UInt256.div slot8 reserve112Shift) reserve112Mask
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have rd4892 := uniswapV2Pair_block_4885_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hfee) rd
  obtain ⟨_, _, rd6780⟩ := uniswapV2Pair_block_4892 (by rd_stack) (by rw [h6780]; jump_dest) rd4892
  simp only [rd_block] at rd6780
  rw [h6780] at rd6780
  obtain ⟨_, _, rd4929⟩ := RD.uniswapSafeMathMulSuccess
    (a := packedReserve0) (b := packedReserve1) rd6780 hfit (by jump_dest)
    (by simp only [List.length_cons]; omega)
  obtain ⟨_, _, rd4933⟩ := uniswapV2Pair_block_4929 (by rd_stack) hperm rd4929
  exact ⟨_, _, rd4933⟩

end UniswapV2Pair
