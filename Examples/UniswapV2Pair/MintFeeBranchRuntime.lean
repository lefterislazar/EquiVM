import Examples.UniswapV2Pair.Routines
import Examples.UniswapV2Pair.RuntimeBlocks_016
import Examples.UniswapV2Pair.RuntimeBlocks_027
import Examples.UniswapV2Pair.RuntimeBlocks_028
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
set_option maxRecDepth 2000000
namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOffEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7825 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7825⟩
      (kLast :: feeTo :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hfeeToZero : UInt256.land feeTo solcAddrMask = ⟨0⟩)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨8026⟩
      (kLast :: feeTo :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r := uniswapV2Pair_seg_7825_7848_taken (by rd_stack)
    (by rw [hmask, hfeeToZero]; decide) rd7825
  simp only [rd_block] at r
  rw [hmask, hfeeToZero, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide,
    show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOffKLastZeroReturnOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd8026 : RD fork uniswapV2PairBytecode I g
      s0 ⟨8026⟩
      (kLast :: feeTo :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hkLastZero : kLast = ⟨0⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ret
      (⟨0⟩ :: R)
      mem aw rdata σFee k' C' := by
  subst hkLastZero
  have r1 := uniswapV2Pair_block_8026_taken (by rd_stack) (by decide) rd8026
  exact ⟨_, _, uniswapV2Pair_block_8038 (by rd_stack) hret r1⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOffKLastNonzeroReturnOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd8026 : RD fork uniswapV2PairBytecode I g
      s0 ⟨8026⟩
      (kLast :: feeTo :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hperm : I.perm = true) (hkLastNonzero : kLast ≠ ⟨0⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ret
      (⟨0⟩ :: R)
      mem aw rdata (sstoreAccountMap I.codeOwner σFee ⟨11⟩ ⟨0⟩) k' C' := by
  have r1 := uniswapV2Pair_block_8026_fallthrough (by rd_stack)
    (isZero_eq_zero_of_ne hkLastNonzero) rd8026
  obtain ⟨_, _, r2⟩ := uniswapV2Pair_block_8033 (by rd_stack) hperm r1
  exact ⟨_, _, uniswapV2Pair_block_8038 (by rd_stack) hret r2⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOnEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7825 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7825⟩
      (kLast :: feeTo :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hfeeToNonzero : UInt256.land feeTo solcAddrMask ≠ ⟨0⟩)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7848⟩
      (kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r := uniswapV2Pair_seg_7825_7848_fallthrough (by rd_stack)
    (by rw [hmask]; exact isZero_eq_zero_of_ne hfeeToNonzero) rd7825
  simp only [rd_block] at r
  rw [hmask, isZero_eq_zero_of_ne hfeeToNonzero,
    show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOnKLastZeroReturnOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7848 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7848⟩
      (kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hkLastZero : kLast = ⟨0⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ret
      (⟨1⟩ :: R)
      mem aw rdata σFee k' C' := by
  subst hkLastZero
  have r1 := uniswapV2Pair_block_7848_taken (by rd_stack) (by decide) rd7848
  have r2 := uniswapV2Pair_block_8021 (by rd_stack) r1
  exact ⟨_, _, uniswapV2Pair_block_8038 (by rd_stack) hret r2⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOnKLastNonzeroMulEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7848 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7848⟩
      (kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hkLastNonzero : kLast ≠ ⟨0⟩)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨6780⟩
      (reserve1 :: reserve0 :: ⟨3737⟩ :: ⟨7886⟩ :: ⟨0⟩ :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have r1 := uniswapV2Pair_block_7848_fallthrough (by rd_stack)
    (isZero_eq_zero_of_ne hkLastNonzero) rd7848
  have r2 := uniswapV2Pair_block_7854 (by rd_stack) (by rw [h6780]; jump_dest) r1
  simp only [rd_block] at r2
  rw [hmask, u256_land_comm reserve112Mask reserve0, hclean0, hclean1, h6780] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeFeeOnKLastNonzeroRootKEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd6780 : RD fork uniswapV2PairBytecode I g
      s0 ⟨6780⟩
      (reserve1 :: reserve0 :: ⟨3737⟩ :: ⟨7886⟩ :: ⟨0⟩ :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨8046⟩
      (UInt256.mul reserve0 reserve1 :: ⟨7886⟩ :: ⟨0⟩ :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have hreserve0Lt : reserve0.toNat < 2 ^ 112 := by
    have h := uniswapUint112Masked_lt reserve0
    simpa [hclean0] using h
  have hreserve1Lt : reserve1.toNat < 2 ^ 112 := by
    have h := uniswapUint112Masked_lt reserve1
    simpa [hclean1] using h
  have hfit : reserve0.toNat * reserve1.toNat < UInt256.size := by
    have hprodLt224 : reserve0.toNat * reserve1.toNat < 2 ^ 224 := by
      nlinarith [hreserve0Lt, hreserve1Lt]
    exact lt_trans hprodLt224 (by norm_num [UInt256.size])
  obtain ⟨_, _, rd3737⟩ := RD.uniswapSafeMathMulSuccess
    (a := reserve0) (b := reserve1) rd6780 hfit (by jump_dest)
    (by simp only [List.length_cons]; omega)
  exact ⟨_, _, uniswapV2Pair_block_3737 (by rd_stack) rd3737⟩

end UniswapV2Pair
