import Examples.UniswapV2Pair.MintInternalMintRuntime
import Examples.UniswapV2Pair.RuntimeBlocks_030

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
set_option maxRecDepth 2000000
namespace UniswapV2Pair
open uniswapV2PairBlocks

theorem uniswapBurnMask160 :
    UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1) =
      solcAddrMask := by decide

theorem uniswapBurnJump6879 :
    UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by decide

theorem uniswapBurnHashWords :
    M (M (M feeToStaticcallActiveWords (UInt256.ofNat 0) ⟨32⟩) (UInt256.ofNat 32) ⟨32⟩)
      (UInt256.ofNat 0) (UInt256.ofNat 64) = feeToStaticcallActiveWords := by decide

set_option maxHeartbeats 1000000 in
theorem uniswapInternalBurnRuntimeBalanceSubEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ} {value holder ret : UInt256} {R : List UInt256}
    (rd8302 : RD fork uniswapV2PairBytecode I g s0 ⟨8302⟩ (value :: holder :: ret :: R)
      mem feeToStaticcallActiveWords rdata σ k C)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6879⟩
      (value :: uniswapCodeOwnerStorageWord I σ
        (uniswapInternalMintBalanceHashSlot holder mem) ::
        ⟨8343⟩ :: value :: holder :: ret :: R)
      (uniswapInternalMintBalanceHashMem holder mem) feeToStaticcallActiveWords rdata
      σ k' C' := by
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_8302 (by rd_stack)
    (by rw [uniswapBurnJump6879]; jump_dest) rd8302
  simp only [rd_block] at r
  rw [uniswapBurnMask160, uniswapBurnJump6879, uniswapBurnHashWords] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapInternalBurnRuntimeStoreBalanceSupplySubEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {newBalance value holder ret : UInt256} {R : List UInt256}
    (rd8343 : RD fork uniswapV2PairBytecode I g s0 ⟨8343⟩
      (newBalance :: value :: holder :: ret :: R)
      mem feeToStaticcallActiveWords rdata σ k C)
    (hperm : I.perm = true) (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6879⟩
      (value :: uniswapCodeOwnerStorageWord I
        (sstoreAccountMap I.codeOwner σ
          (uniswapInternalMintBalanceHashSlot holder mem) newBalance) ⟨0⟩ ::
        ⟨8388⟩ :: value :: holder :: ret :: R)
      (uniswapInternalMintBalanceHashMem holder mem) feeToStaticcallActiveWords rdata
      (sstoreAccountMap I.codeOwner σ
        (uniswapInternalMintBalanceHashSlot holder mem) newBalance) k' C' := by
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_8343 (by rd_stack) hperm
    (by rw [uniswapBurnJump6879]; jump_dest) rd8343
  simp only [rd_block] at r
  rw [uniswapBurnMask160, uniswapBurnJump6879, uniswapBurnHashWords] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapInternalBurnRuntimeStoreSupplyEmitAndJump
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {newSupply value holder ret : UInt256} {R : List UInt256}
    (rd8388 : RD fork uniswapV2PairBytecode I g s0 ⟨8388⟩
      (newSupply :: value :: holder :: ret :: R)
      mem feeToStaticcallActiveWords rdata σ k C)
    (hperm : I.perm = true) (hmem : 160 ≤ mem.size)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ret R
      (uniswapInternalMintLogMem value mem) feeToStaticcallActiveWords rdata
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ newSupply) k' C' := by
  have hload : memLoad (UInt256.ofNat 64) mem = ⟨128⟩ := mloadFreePtrValue (by omega) hread64
  have hloadLog : memLoad (UInt256.ofNat 64) (uniswapInternalMintLogMem value mem) = ⟨128⟩ :=
    mloadFreePtrValue (by rw [uniswapInternalMintLogMem_size_of_ge160 value hmem]; omega)
      (uniswapInternalMintLogMem_read64_of_ge160 value hmem hread64)
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_8388 (by rd_stack) hperm hret rd8388
  simp only [rd_block] at r
  rw [hload] at r
  have r' : RD fork uniswapV2PairBytecode I g s0 ret R (uniswapInternalMintLogMem value mem)
      (M (M (M (M feeToStaticcallActiveWords (UInt256.ofNat 64) ⟨32⟩) ⟨128⟩ ⟨32⟩)
        (UInt256.ofNat 64) ⟨32⟩) (memLoad (UInt256.ofNat 64) (uniswapInternalMintLogMem value mem))
        (UInt256.ofNat 32 + UInt256.sub ⟨128⟩
          (memLoad (UInt256.ofNat 64) (uniswapInternalMintLogMem value mem))))
      rdata (sstoreAccountMap I.codeOwner σ (UInt256.ofNat 0) newSupply) _ _ := r
  rw [hloadLog] at r'
  exact ⟨_, _, r'⟩

end UniswapV2Pair
