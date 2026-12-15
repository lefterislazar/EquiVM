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
theorem uniswapMintFeeRuntimeAfterRootsNoMintReturnOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7899 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7899⟩
      (rootKLast :: ⟨0⟩ :: rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hrootLe : rootK.toNat ≤ rootKLast.toNat)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ret
      (⟨1⟩ :: R)
      mem aw rdata σFee k' C' := by
  have hgt : UInt256.gt rootK rootKLast = ⟨0⟩ := ugt_zero hrootLe
  have r1 := uniswapV2Pair_block_7899_taken (by rd_stack) (by rw [hgt]; decide) rd7899
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_8018 (by rd_stack) r1
  simp only [rd_block] at r2
  have r3 := uniswapV2Pair_block_8021 (by rd_stack) r2
  exact ⟨_, _, uniswapV2Pair_block_8038 (by rd_stack) hret r3⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeAfterRootsPositiveSubEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7899 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7899⟩
      (rootKLast :: ⟨0⟩ :: rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hrootGt : rootKLast.toNat < rootK.toNat)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨6879⟩
      (rootKLast :: rootK :: ⟨7930⟩ :: ⟨7945⟩ :: ⟨0⟩ :: rootKLast :: rootK :: kLast :: feeTo ::
        ⟨1⟩ ::
        reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have hgt : UInt256.gt rootK rootKLast = ⟨1⟩ := ugt_one hrootGt
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have r1 := uniswapV2Pair_block_7899_fallthrough (by rd_stack) (by rw [hgt]; decide) rd7899
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_7910 (by rd_stack) (by rw [h6879]; jump_dest) r1
  simp only [rd_block] at r2
  rw [h6879] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeAfterRootsPositiveSupplyMulEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd6879 : RD fork uniswapV2PairBytecode I g
      s0 ⟨6879⟩
      (rootKLast :: rootK :: ⟨7930⟩ :: ⟨7945⟩ :: ⟨0⟩ :: rootKLast :: rootK :: kLast :: feeTo ::
        ⟨1⟩ ::
        reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hrootGt : rootKLast.toNat < rootK.toNat)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨6780⟩
      (UInt256.sub rootK rootKLast :: solcSlotWordAt ⟨0⟩ σFee I :: ⟨7945⟩ :: ⟨0⟩ :: rootKLast ::
        rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  obtain ⟨_, _, rd7930⟩ :=
    RD.uniswapSafeMathSubSuccess rd6879 (Nat.le_of_lt hrootGt) (by jump_dest)
      (by simp only [List.length_cons]; omega)
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_7930 (by rd_stack) (by rw [h6780]; jump_dest) rd7930
  simp only [rd_block] at r
  rw [h6780] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveNumeratorEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd6780 : RD fork uniswapV2PairBytecode I g
      s0 ⟨6780⟩
      (UInt256.sub rootK rootKLast :: solcSlotWordAt ⟨0⟩ σFee I :: ⟨7945⟩ :: ⟨0⟩ :: rootKLast ::
        rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hnumFit :
      (solcSlotWordAt ⟨0⟩ σFee I).toNat * (UInt256.sub rootK rootKLast).toNat <
        UInt256.size)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7945⟩
      (UInt256.mul (solcSlotWordAt ⟨0⟩ σFee I) (UInt256.sub rootK rootKLast) :: ⟨0⟩ :: rootKLast ::
        rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  exact RD.uniswapSafeMathMulSuccess rd6780 hnumFit (by jump_dest)
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveDenominatorMulEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7945 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7945⟩
      (numerator :: ⟨0⟩ :: rootKLast :: rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 ::
        ret :: R)
      mem aw rdata σFee k C)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨6780⟩
      (⟨5⟩ :: rootK :: ⟨7970⟩ :: rootKLast :: ⟨7982⟩ :: ⟨0⟩ :: numerator :: rootKLast :: rootK ::
        kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have r := uniswapV2Pair_block_7945 (by rd_stack) (by rw [h6780]; jump_dest) rd7945
  simp only [rd_block] at r
  rw [h6780] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveDenominatorProductEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd6780 : RD fork uniswapV2PairBytecode I g
      s0 ⟨6780⟩
      (⟨5⟩ :: rootK :: ⟨7970⟩ :: rootKLast :: ⟨7982⟩ :: ⟨0⟩ :: numerator :: rootKLast :: rootK ::
        kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hrootK5Fit : rootK.toNat * 5 < UInt256.size)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7970⟩
      (UInt256.mul rootK ⟨5⟩ :: rootKLast :: ⟨7982⟩ :: ⟨0⟩ :: numerator :: rootKLast :: rootK ::
        kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  exact RD.uniswapSafeMathMulSuccess rd6780 (by simpa using! hrootK5Fit) (by jump_dest)
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveDenominatorAddEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {denProduct numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7970 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7970⟩
      (denProduct :: rootKLast :: ⟨7982⟩ :: ⟨0⟩ :: numerator :: rootKLast :: rootK :: kLast ::
        feeTo ::
        ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨8515⟩
      (rootKLast :: denProduct :: ⟨7982⟩ :: ⟨0⟩ :: numerator :: rootKLast :: rootK :: kLast ::
        feeTo ::
        ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have h8515 : UInt256.land (UInt256.ofNat 8515) (UInt256.ofNat 4294967295) = ⟨8515⟩ := by
    decide
  have r := uniswapV2Pair_block_7970 (by rd_stack) (by rw [h8515]; jump_dest) rd7970
  simp only [rd_block] at r
  rw [h8515] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveDenominatorEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {denProduct numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd8515 : RD fork uniswapV2PairBytecode I g
      s0 ⟨8515⟩
      (rootKLast :: denProduct :: ⟨7982⟩ :: ⟨0⟩ :: numerator :: rootKLast :: rootK :: kLast ::
        feeTo ::
        ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hdenFit : denProduct.toNat + rootKLast.toNat < UInt256.size)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7982⟩
      ((denProduct + rootKLast) :: ⟨0⟩ :: numerator :: rootKLast :: rootK :: kLast :: feeTo ::
        ⟨1⟩ ::
        reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  exact RD.uniswapSafeMathAddSuccess rd8515 hdenFit (by jump_dest)
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveLiquidityEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {denominator numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7982 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7982⟩
      (denominator :: ⟨0⟩ :: numerator :: rootKLast :: rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 ::
        reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hdenominatorNe : denominator ≠ ⟨0⟩)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7999⟩
      (UInt256.div numerator denominator :: denominator :: numerator :: rootKLast :: rootK ::
        kLast ::
        feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have r1 := uniswapV2Pair_block_7982_taken (by rd_stack) hdenominatorNe rd7982
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_seg_7995_7999 (by rd_stack) r1
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveLiquidityZeroNoMintReturnOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity denominator numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7999 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7999⟩
      (liquidity :: denominator :: numerator :: rootKLast :: rootK :: kLast :: feeTo :: ⟨1⟩ ::
        reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hliqZero : liquidity = ⟨0⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ret
      (⟨1⟩ :: R)
      mem aw rdata σFee k' C' := by
  subst liquidity
  have r1 := uniswapV2Pair_seg_7999_8005_taken (by rd_stack) (by decide) rd7999
  have r2 := uniswapV2Pair_block_8014 (by rd_stack) r1
  simp only [rd_block] at r2
  have r3 := uniswapV2Pair_block_8018 (by rd_stack) r2
  simp only [rd_block] at r3
  have r4 := uniswapV2Pair_block_8021 (by rd_stack) r3
  exact ⟨_, _, uniswapV2Pair_block_8038 (by rd_stack) hret r4⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeAfterInternalMintReturnOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity denominator numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd8014 : RD fork uniswapV2PairBytecode I g
      s0 ⟨8014⟩
      (liquidity :: denominator :: numerator :: rootKLast :: rootK :: kLast :: feeTo :: ⟨1⟩ ::
        reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ret
      (⟨1⟩ :: R)
      mem aw rdata σFee k' C' := by
  have r1 := uniswapV2Pair_block_8014 (by rd_stack) rd8014
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_8018 (by rd_stack) r1
  simp only [rd_block] at r2
  have r3 := uniswapV2Pair_block_8021 (by rd_stack) r2
  exact ⟨_, _, uniswapV2Pair_block_8038 (by rd_stack) hret r3⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimePositiveLiquidityMintEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity denominator numerator rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7999 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7999⟩
      (liquidity :: denominator :: numerator :: rootKLast :: rootK :: kLast :: feeTo :: ⟨1⟩ ::
        reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hliqNonzero : liquidity ≠ ⟨0⟩)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨8128⟩
      (liquidity :: feeTo :: ⟨8014⟩ :: liquidity :: denominator :: numerator :: rootKLast ::
        rootK ::
        kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  have r1 := uniswapV2Pair_seg_7999_8005_fallthrough (by rd_stack)
    (isZero_eq_zero_of_ne hliqNonzero) rd7999
  exact ⟨_, _, uniswapV2Pair_block_8005 (by rd_stack) r1⟩

set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeRuntimeAfterRootsPositiveComputedLiquidityEntryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7899 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7899⟩
      (rootKLast :: ⟨0⟩ :: rootK :: kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k C)
    (hrootGt : rootKLast.toNat < rootK.toNat)
    (hnumFit :
      (solcSlotWordAt ⟨0⟩ σFee I).toNat * (UInt256.sub rootK rootKLast).toNat <
        UInt256.size)
    (hrootK5Fit : rootK.toNat * 5 < UInt256.size)
    (hdenFit : (UInt256.mul rootK ⟨5⟩).toNat + rootKLast.toNat < UInt256.size)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7982⟩
      ((UInt256.mul rootK ⟨5⟩ + rootKLast) :: ⟨0⟩ ::
        UInt256.mul (solcSlotWordAt ⟨0⟩ σFee I) (UInt256.sub rootK rootKLast) :: rootKLast :: rootK ::
        kLast :: feeTo :: ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd6879⟩ :=
    uniswapMintFeeRuntimeAfterRootsPositiveSubEntryOfTail (hov := hov) rd7899 hrootGt
  obtain ⟨_, _, rd6780Num⟩ :=
    uniswapMintFeeRuntimeAfterRootsPositiveSupplyMulEntryOfTail (hov := hov) rd6879 hrootGt
  obtain ⟨_, _, rd7945⟩ :=
    uniswapMintFeeRuntimePositiveNumeratorEntryOfTail (hov := hov) rd6780Num hnumFit
  obtain ⟨_, _, rd6780Den⟩ :=
    uniswapMintFeeRuntimePositiveDenominatorMulEntryOfTail (hov := hov) rd7945
  obtain ⟨_, _, rd7970⟩ :=
    uniswapMintFeeRuntimePositiveDenominatorProductEntryOfTail (hov := hov) rd6780Den hrootK5Fit
  obtain ⟨_, _, rd8515⟩ :=
    uniswapMintFeeRuntimePositiveDenominatorAddEntryOfTail (hov := hov) rd7970
  exact uniswapMintFeeRuntimePositiveDenominatorEntryOfTail (hov := hov) rd8515 hdenFit

end UniswapV2Pair
