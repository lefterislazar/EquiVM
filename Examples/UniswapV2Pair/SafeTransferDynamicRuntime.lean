import Examples.UniswapV2Pair.SafeTransferDynamicMemory
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferDynamicSignatureStored
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {base rdata : ByteArray} {ptr aw value toWord token ret : UInt256} {R : List UInt256} {k C : Nat}
    (rd6370 : RD fork uniswapV2PairBytecode I g s0 ⟨6370⟩ (value :: toWord :: token :: ret :: R)
      base aw rdata σ k C)
    (hload : memoryWordLoad base ⟨64⟩ = ptr)
    (haw64 : memoryWordActiveWords aw ⟨64⟩ = aw)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6423⟩ (⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem2 base ptr) (safeTransferDynamicWords2 aw ptr) rdata σ k' C' := by
  have r := uniswapV2Pair_seg_6370_6423 (by rd_stack) rd6370
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) base = ptr from hload,
    show M aw (UInt256.ofNat 64) ⟨32⟩ = aw from haw64, show M aw (UInt256.ofNat 64) ⟨32⟩ = aw from haw64,
    u256_add_comm (UInt256.ofNat 64) ptr, u256_add_comm (UInt256.ofNat 32) ptr] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferDynamicArgsStored
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {base rdata : ByteArray} {ptr aw value toWord token ret : UInt256} {R : List UInt256} {k C : Nat}
    (rd6423 : RD fork uniswapV2PairBytecode I g s0 ⟨6423⟩
      (⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem2 base ptr) (safeTransferDynamicWords2 aw ptr) rdata σ k C)
    (hin : 96 ≤ base.size) (hgap : ptr.toNat - base.size < USize.size) (hptrLo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hptr : ptr.toNat + 95 < UInt256.size)
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6449⟩
      (⟨68⟩ :: solcAddrMask :: (ptr + ⟨64⟩) :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem4 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k' C' := by
  obtain ⟨hload, haw64⟩ := safeTransferDynamicMem2_mload64 aw ptr hin hgap hptrLo haw hptr
  have r := uniswapV2Pair_seg_6423_6449 (by rd_stack) rd6423
  simp only [rd_block] at r
  rw [show memLoad ⟨64⟩ (safeTransferDynamicMem2 base ptr) = ptr + ⟨64⟩ from hload,
    show M (safeTransferDynamicWords2 aw ptr) ⟨64⟩ ⟨32⟩ = safeTransferDynamicWords2 aw ptr from haw64,
    u256_add_assoc ptr ⟨64⟩ (UInt256.ofNat 36), u256_add_assoc ptr ⟨64⟩ (UInt256.ofNat 68)] at r
  exact ⟨_, _, r⟩


set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferDynamicLengthStored
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {base rdata : ByteArray} {ptr aw value toWord token ret : UInt256} {R : List UInt256} {k C : Nat}
    (rd6449 : RD fork uniswapV2PairBytecode I g s0 ⟨6449⟩
      (⟨68⟩ :: solcAddrMask :: (ptr + ⟨64⟩) :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem4 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k C)
    (hin : 96 ≤ base.size) (hgap : ptr.toNat - base.size < USize.size) (hptrLo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hptr : ptr.toNat + 195 < UInt256.size)
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6466⟩
      (solcAddrMask :: (ptr + ⟨64⟩) :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem6 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k' C' := by
  obtain ⟨hload, haw64⟩ := safeTransferDynamicMem4_mload64 aw ptr toWord value hin hgap hptrLo haw hptr
  obtain ⟨hb4, hc4⟩ := safeTransferDynamicWords4_bounds aw ptr haw hptr
  have h64 : (ptr + ⟨64⟩).toNat = ptr.toNat + 64 :=
    uadd_word_ofNat_toNat ptr 64 (by omega)
  have hp64 : memoryWordActiveWords (safeTransferDynamicWords4 aw ptr) (ptr + ⟨64⟩) =
      safeTransferDynamicWords4 aw ptr := UInt256_M_same_of_cover _ _ hb4 (by rw [h64]; omega)
  have r := uniswapV2Pair_seg_6449_6466 (by rd_stack) rd6449
  simp only [rd_block] at r
  rw [show memLoad ⟨64⟩ (safeTransferDynamicMem4 base ptr toWord value) = ptr + ⟨64⟩ from hload,
    show M (safeTransferDynamicWords4 aw ptr) ⟨64⟩ ⟨32⟩ = safeTransferDynamicWords4 aw ptr from haw64,
    show M (safeTransferDynamicWords4 aw ptr) (ptr + ⟨64⟩) ⟨32⟩ = safeTransferDynamicWords4 aw ptr from hp64,
    show M (safeTransferDynamicWords4 aw ptr) ⟨64⟩ ⟨32⟩ = safeTransferDynamicWords4 aw ptr from haw64,
    u256_sub_self, u256_add_assoc ptr ⟨64⟩ (UInt256.ofNat 100)] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferDynamicSelectorPatched
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {base rdata : ByteArray} {ptr aw value toWord token ret : UInt256} {R : List UInt256} {k C : Nat}
    (rd6466 : RD fork uniswapV2PairBytecode I g s0 ⟨6466⟩
      (solcAddrMask :: (ptr + ⟨64⟩) :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem6 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k C)
    (hin : 96 ≤ base.size) (hgap : ptr.toNat - base.size < USize.size)
    (haw : aw.toNat * 32 < UInt256.size) (hptr : ptr.toNat + 195 < UInt256.size)
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6491⟩
      ((ptr + ⟨96⟩) :: (ptr + ⟨64⟩) :: solcAddrMask :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem7 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k' C' := by
  obtain ⟨hload, haw96⟩ := safeTransferDynamicMem6_mload96 aw ptr toWord value hin hgap haw hptr
  have r1 := uniswapV2Pair_seg_6466_6478 (by rd_stack) rd6466
  simp only [rd_block] at r1
  rw [u256_add_assoc ptr ⟨64⟩ ⟨32⟩, show (⟨64⟩ : UInt256) + ⟨32⟩ = ⟨96⟩ by decide,
    show memLoad (ptr + ⟨96⟩) (safeTransferDynamicMem6 base ptr toWord value) =
      safeTransferDynamicWord96 base ptr toWord value from hload,
    show M (safeTransferDynamicWords4 aw ptr) (ptr + ⟨96⟩) ⟨32⟩ = safeTransferDynamicWords4 aw ptr
      from haw96] at r1
  have r2 := uniswapV2Pair_seg_6478_6491 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show M (safeTransferDynamicWords4 aw ptr) (ptr + ⟨96⟩) ⟨32⟩ = safeTransferDynamicWords4 aw ptr
      from haw96] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferDynamicCopyEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {base rdata : ByteArray} {ptr aw value toWord token ret : UInt256} {R : List UInt256} {k C : Nat}
    (rd6491 : RD fork uniswapV2PairBytecode I g s0 ⟨6491⟩
      ((ptr + ⟨96⟩) :: (ptr + ⟨64⟩) :: solcAddrMask :: ⟨64⟩ :: value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem7 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k C)
    (hin : 96 ≤ base.size) (hgap : ptr.toNat - base.size < USize.size) (hptrLo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hptr : ptr.toNat + 195 < UInt256.size)
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6512⟩
      ((ptr + ⟨96⟩) :: (ptr + ⟨164⟩) :: ⟨68⟩ :: ⟨68⟩ ::
        (ptr + ⟨96⟩) :: (ptr + ⟨164⟩) :: (ptr + ⟨164⟩) :: (ptr + ⟨64⟩) :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: R)
      (safeTransferDynamicMem7 base ptr toWord value) (safeTransferDynamicWords4 aw ptr) rdata σ k' C' := by
  obtain ⟨hread64, hreadLen, _⟩ := safeTransferDynamicMem7_reads ptr toWord value hin hgap hptrLo (by omega)
  change (safeTransferDynamicMem7 base ptr toWord value).readWithPadding (⟨64⟩ : UInt256).toNat 32 =
    (ptr + ⟨164⟩).toByteArray at hread64
  obtain ⟨hb4, hc4⟩ := safeTransferDynamicWords4_bounds aw ptr haw hptr
  have hc64 : (⟨64⟩ : UInt256).toNat + 32 ≤ (safeTransferDynamicWords4 aw ptr).toNat * 32 := by
    change 64 + 32 ≤ _
    omega
  have hload64 : memoryWordLoad (safeTransferDynamicMem7 base ptr toWord value) ⟨64⟩ = ptr + ⟨164⟩ := by
    apply mloadWordValue_of_readWithPadding
    · change 64 < _
      rw [safeTransferDynamicMem7_size ptr toWord value hin hgap (by omega)]
      omega
    · exact hread64
  have haw64 : memoryWordActiveWords (safeTransferDynamicWords4 aw ptr) ⟨64⟩ =
      safeTransferDynamicWords4 aw ptr := UInt256_M_same_of_cover _ _ hb4 hc64
  have hp64 : (ptr + ⟨64⟩).toNat = ptr.toNat + 64 := uadd_word_ofNat_toNat ptr 64 (by omega)
  have hcLen : (ptr + ⟨64⟩).toNat + 32 ≤ (safeTransferDynamicWords4 aw ptr).toNat * 32 := by rw [hp64]; omega
  have hloadLen : memoryWordLoad (safeTransferDynamicMem7 base ptr toWord value) (ptr + ⟨64⟩) = ⟨68⟩ := by
    apply mloadWordValue_of_readWithPadding
    · rw [hp64, safeTransferDynamicMem7_size ptr toWord value hin hgap (by omega)]
      omega
    · exact hreadLen
  have hawLen : memoryWordActiveWords (safeTransferDynamicWords4 aw ptr) (ptr + ⟨64⟩) =
      safeTransferDynamicWords4 aw ptr := UInt256_M_same_of_cover _ _ hb4 hcLen
  have r := uniswapV2Pair_seg_6491_6512 (by rd_stack) rd6491
  simp only [rd_block] at r
  rw [show memLoad ⟨64⟩ (safeTransferDynamicMem7 base ptr toWord value) = ptr + ⟨164⟩ from hload64,
    show memLoad (ptr + ⟨64⟩) (safeTransferDynamicMem7 base ptr toWord value) = ⟨68⟩ from hloadLen,
    show M (safeTransferDynamicWords4 aw ptr) ⟨64⟩ ⟨32⟩ = safeTransferDynamicWords4 aw ptr from haw64,
    show M (safeTransferDynamicWords4 aw ptr) (ptr + ⟨64⟩) ⟨32⟩ = safeTransferDynamicWords4 aw ptr
      from hawLen] at r
  exact ⟨_, _, r⟩

end UniswapV2Pair
