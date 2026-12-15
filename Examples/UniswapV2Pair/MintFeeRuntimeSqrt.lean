import Examples.UniswapV2Pair.MintFeeRootRuntime
import Examples.UniswapV2Pair.MintFeeRuntimeFactory
import Examples.UniswapV2Pair.RuntimeBlocks_029

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxHeartbeats 1000000 in
/- Runtime-only `sqrt(uint256)` small branch.  For `y <= 3`, the routine returns `0` when
`y = 0` and `1` otherwise. -/
theorem uniswapSqrtRuntimeSmallReturns {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {y ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (rd8046 : RD fork uniswapV2PairBytecode ee g s0 ⟨8046⟩ (y :: ret :: R)
      mem aw rdata acc k C)
    (hsmall : y.toNat ≤ 3)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ret
      ((if y = ⟨0⟩ then ⟨0⟩ else ⟨1⟩) :: R) mem aw rdata acc k' C' := by
  have hgt : UInt256.gt y (UInt256.ofNat 3) = ⟨0⟩ := by
    apply ugt_zero
    rw [show (UInt256.ofNat 3).toNat = 3 from by decide]
    exact hsmall
  have r1 := uniswapV2Pair_block_8046_taken (by rd_stack) (by rw [hgt]; decide) rd8046
  simp only [rd_block] at r1
  by_cases hy : y = ⟨0⟩
  · have r2 := uniswapV2Pair_block_8113_taken (by rd_stack) (by rw [hy]; decide) r1
    have r3 := uniswapV2Pair_block_8123 (by rd_stack) hret r2
    rw [if_pos hy]
    exact ⟨_, _, r3⟩
  · have r2 := uniswapV2Pair_block_8113_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hy) r1
    have r3 := uniswapV2Pair_block_8120 (by rd_stack) r2
    simp only [rd_block] at r3
    have r4 := uniswapV2Pair_block_8123 (by rd_stack) hret r3
    rw [if_neg hy]
    exact ⟨_, _, r4⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only `sqrt(uint256)` large branch prefix, stopping at the loop header. -/
theorem uniswapSqrtRuntimeLargePrefix {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {y ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (rd8046 : RD fork uniswapV2PairBytecode ee g s0 ⟨8046⟩ (y :: ret :: R)
      mem aw rdata acc k C)
    (hlarge : 3 < y.toNat)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨8067⟩
      ((UInt256.div y ⟨2⟩ + ⟨1⟩) :: y :: y :: ret :: R) mem aw rdata acc k' C' := by
  have hgt : UInt256.gt y (UInt256.ofNat 3) = ⟨1⟩ := by
    apply ugt_one
    rw [show (UInt256.ofNat 3).toNat = 3 from by decide]
    exact hlarge
  have r1 := uniswapV2Pair_block_8046_fallthrough (by rd_stack) (by rw [hgt]; decide) rd8046
  simp only [rd_block] at r1
  exact ⟨_, _, uniswapV2Pair_block_8058 (by rd_stack) r1⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only `sqrt(uint256)` loop iteration. -/
theorem uniswapSqrtRuntimeLoopStep {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {x z y ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (rd8067 : RD fork uniswapV2PairBytecode ee g s0 ⟨8067⟩ (x :: z :: y :: ret :: R)
      mem aw rdata acc k C)
    (hlt : x.toNat < z.toNat)
    (hx : x ≠ ⟨0⟩)
    (hov : R.length + 10 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨8067⟩
      (UInt256.div (UInt256.div y x + x) ⟨2⟩ :: x :: y :: ret :: R)
      mem aw rdata acc k' C' := by
  have hltw : UInt256.lt x z = ⟨1⟩ := ult_one hlt
  have r1 := uniswapV2Pair_block_8067_fallthrough (by rd_stack) (by rw [hltw]; decide) rd8067
  have r2 := uniswapV2Pair_block_8076_taken (by rd_stack) hx r1
  simp only [rd_block] at r2
  have r3 := uniswapV2Pair_block_8090_taken (by rd_stack) (by decide) r2
  simp only [rd_block] at r3
  exact ⟨_, _, uniswapV2Pair_block_8099 (by rd_stack) r3⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only `sqrt(uint256)` loop exit. -/
theorem uniswapSqrtRuntimeLoopExit {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {x z y ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (rd8067 : RD fork uniswapV2PairBytecode ee g s0 ⟨8067⟩ (x :: z :: y :: ret :: R)
      mem aw rdata acc k C)
    (hnlt : ¬ x.toNat < z.toNat)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ret (z :: R) mem aw rdata acc k' C' := by
  have hltw : UInt256.lt x z = ⟨0⟩ := ult_zero (by omega)
  have r1 := uniswapV2Pair_block_8067_taken (by rd_stack) (by rw [hltw]; decide) rd8067
  have r2 := uniswapV2Pair_block_8107 (by rd_stack) r1
  simp only [rd_block] at r2
  exact ⟨_, _, uniswapV2Pair_block_8123 (by rd_stack) hret r2⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` fee-on/nonzero-`kLast` small first-`sqrt` branch, continuing to
the second `sqrt(_kLast)` routine entry. -/
theorem uniswapMintFeeRuntimeFirstSqrtSmallToRootKLastEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd8046 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩, kLast, feeTo, ⟨1⟩,
        reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hsmall : (UInt256.mul reserve0 reserve1).toNat ≤ 3) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [kLast, ⟨7899⟩, ⟨0⟩,
        if UInt256.mul reserve0 reserve1 = ⟨0⟩ then ⟨0⟩ else ⟨1⟩,
        kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd7886⟩ := uniswapSqrtRuntimeSmallReturns rd8046 hsmall
    (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_7886 (by rd_stack) rd7886⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` branch after both roots are loaded where `rootK <= rootKLast`, so no
fee liquidity is minted and `_mintFee` returns `feeOn = true`. -/
theorem uniswapMintFeeRuntimeAfterRootsNoMintReturn
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord
      sel : UInt256}
    (rd7899 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7899⟩
      [rootKLast, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hrootLe : rootK.toNat ≤ rootKLast.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimeAfterRootsNoMintReturnOfTail
    rd7899 hrootLe (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` branch where the second `sqrt(_kLast)` takes the small path and the
root comparison skips fee minting. -/
theorem uniswapMintFeeRuntimeSecondSqrtSmallNoMintReturn
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd8046 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [kLast, ⟨7899⟩, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩,
        ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hkLastSmall : kLast.toNat ≤ 3)
    (hrootLe :
      rootK.toNat ≤
        (if kLast = ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd7899⟩ := uniswapSqrtRuntimeSmallReturns rd8046 hkLastSmall
    (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  exact uniswapMintFeeRuntimeAfterRootsNoMintReturn rd7899 hrootLe

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` fee-on/nonzero-`kLast` branch where both square-root calls take the
small path and the root comparison skips fee minting. -/
theorem uniswapMintFeeRuntimeBothSqrtSmallNoMintReturn
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd8046 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩, kLast, feeTo, ⟨1⟩,
        reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hprodSmall : (UInt256.mul reserve0 reserve1).toNat ≤ 3)
    (hkLastSmall : kLast.toNat ≤ 3)
    (hrootLe :
      (if UInt256.mul reserve0 reserve1 = ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat ≤
        (if kLast = ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rdRootKLast⟩ :=
    uniswapMintFeeRuntimeFirstSqrtSmallToRootKLastEntry rd8046 hprodSmall
  exact uniswapMintFeeRuntimeSecondSqrtSmallNoMintReturn rdRootKLast hkLastSmall hrootLe

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` fee-on/nonzero-`kLast` decoded branch where both `sqrt` calls take
the small branch and no fee liquidity is minted. -/
theorem uniswapMintFeeRuntimeFeeOnKLastNonzeroBothSqrtSmallNoMintFromDecodeReturn
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd7825 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7825⟩
      [kLast, feeTo, ⟨0⟩, ⟨0⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hfeeToNonzero : UInt256.land feeTo solcAddrMask ≠ ⟨0⟩)
    (hkLastNonzero : kLast ≠ ⟨0⟩)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hprodSmall : (UInt256.mul reserve0 reserve1).toNat ≤ 3)
    (hkLastSmall : kLast.toNat ≤ 3)
    (hrootLe :
      (if UInt256.mul reserve0 reserve1 = ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat ≤
        (if kLast = ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd7848⟩ := uniswapMintFeeRuntimeFeeOnEntry rd7825 hfeeToNonzero
  obtain ⟨_, _, rd6780⟩ :=
    uniswapMintFeeRuntimeFeeOnKLastNonzeroMulEntry rd7848 hkLastNonzero hclean0 hclean1
  obtain ⟨_, _, rd8046⟩ :=
    uniswapMintFeeRuntimeFeeOnKLastNonzeroRootKEntry rd6780 hclean0 hclean1
  exact uniswapMintFeeRuntimeBothSqrtSmallNoMintReturn rd8046 hprodSmall hkLastSmall hrootLe

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` factory-call success path where fee-on/nonzero-`kLast` uses the
small `sqrt` paths and returns without fee minting. -/
theorem uniswapMintFeeRuntimeFactoryResultFeeOnKLastNonzeroBothSqrtSmallNoMintReturn
    {σ A I} {g : UInt256}
    {σFee σ'' : AccountMap}
    {o o1 outFee : ByteArray} {k C : ℕ}
    {amount0 amount1 balance0 balance1 toWord sel : UInt256} {zFee : Bool}
    (rd7781 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7781⟩
      [(if zFee then (⟨1⟩ : UInt256) else ⟨0⟩), ⟨132⟩,
        feeToSelectorWord, mintFeeFactoryWord σ'' I, ⟨0⟩, ⟨0⟩,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (feeToStaticcallMem
        (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
        outFee)
      feeToStaticcallActiveWords outFee σFee k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (ho132 : 32 ≤ o1.size) (ho1Size : o1.size < UInt256.size)
    (houtFeeSize : outFee.size < UInt256.size)
    (hzFee : zFee = true)
    (hout32 : 32 ≤ outFee.size)
    (hfeeToNonzero :
      UInt256.land (UInt256.ofNat (fromByteArrayBigEndian (outFee.extract 0 32)))
          solcAddrMask ≠
        ⟨0⟩)
    (hkLastNonzero : mintFeeKLastSlotWord σFee I ≠ ⟨0⟩)
    (hclean0 :
      UInt256.land (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          reserve112Mask =
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
    (hclean1 :
      UInt256.land (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          reserve112Mask =
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
    (hprodSmall :
      (UInt256.mul
        (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
        (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)).toNat ≤ 3)
    (hkLastSmall : (mintFeeKLastSlotWord σFee I).toNat ≤ 3)
    (hrootLe :
      (if UInt256.mul
            (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
            (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I) =
          ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat ≤
        (if mintFeeKLastSlotWord σFee I = ⟨0⟩ then (⟨0⟩ : UInt256) else ⟨1⟩).toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (feeToStaticcallMem
        (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
        outFee)
      feeToStaticcallActiveWords outFee σFee k' C' := by
  obtain ⟨_, _, hdecoded⟩ :=
    uniswapMintFeeRuntimeFactoryResultBranchesFromCall rd7781 ho32 hoSize ho132 ho1Size
      houtFeeSize
  obtain ⟨_, _, rd7825⟩ := hdecoded hzFee hout32
  exact uniswapMintFeeRuntimeFeeOnKLastNonzeroBothSqrtSmallNoMintFromDecodeReturn rd7825
    hfeeToNonzero hkLastNonzero hclean0 hclean1 hprodSmall hkLastSmall hrootLe

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` fee-on/nonzero-`kLast` first `sqrt` large branch, stopping at
the sqrt loop header. -/
theorem uniswapMintFeeRuntimeFirstSqrtLargeLoopEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd8046 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩, kLast, feeTo, ⟨1⟩,
        reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hlarge : 3 < (UInt256.mul reserve0 reserve1).toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [UInt256.div (UInt256.mul reserve0 reserve1) ⟨2⟩ + ⟨1⟩,
        UInt256.mul reserve0 reserve1, UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩,
        kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0,
        balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapSqrtRuntimeLargePrefix rd8046 hlarge
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only first `sqrt` loop step with the `_mintFee` continuation stack. -/
theorem uniswapMintFeeRuntimeFirstSqrtLoopStep
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {x z kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd8067 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [x, z, UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩, kLast, feeTo, ⟨1⟩,
        reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hlt : x.toNat < z.toNat) (hx : x ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [UInt256.div (UInt256.div (UInt256.mul reserve0 reserve1) x + x) ⟨2⟩, x,
        UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩, kLast, feeTo, ⟨1⟩, reserve1,
        reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1,
        reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapSqrtRuntimeLoopStep rd8067 hlt hx
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only first `sqrt` loop exit, continuing to the second `sqrt(_kLast)` entry. -/
theorem uniswapMintFeeRuntimeFirstSqrtLoopExitToRootKLastEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {x rootK kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel :
      UInt256}
    (rd8067 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [x, rootK, UInt256.mul reserve0 reserve1, ⟨7886⟩, ⟨0⟩, kLast, feeTo, ⟨1⟩,
        reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hnlt : ¬ x.toNat < rootK.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [kLast, ⟨7899⟩, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0,
        ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd7886⟩ := uniswapSqrtRuntimeLoopExit rd8067 hnlt (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_7886 (by rd_stack) rd7886⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only second `sqrt(_kLast)` large branch, stopping at the sqrt loop header. -/
theorem uniswapMintFeeRuntimeSecondSqrtLargeLoopEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel :
      UInt256}
    (rd8046 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8046⟩
      [kLast, ⟨7899⟩, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0,
        ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hlarge : 3 < kLast.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [UInt256.div kLast ⟨2⟩ + ⟨1⟩, kLast, kLast, ⟨7899⟩, ⟨0⟩, rootK,
        kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0,
        balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapSqrtRuntimeLargePrefix rd8046 hlarge
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only second `sqrt(_kLast)` loop step with the `_mintFee` continuation stack. -/
theorem uniswapMintFeeRuntimeSecondSqrtLoopStep
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {x z rootK kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel :
      UInt256}
    (rd8067 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [x, z, kLast, ⟨7899⟩, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0,
        ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hlt : x.toNat < z.toNat) (hx : x ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [UInt256.div (UInt256.div kLast x + x) ⟨2⟩, x, kLast, ⟨7899⟩, ⟨0⟩,
        rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1,
        amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩,
        sel]
      mem aw rdata σFee k' C' := by
  exact uniswapSqrtRuntimeLoopStep rd8067 hlt hx
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only second `sqrt(_kLast)` loop exit, reaching the root comparison block. -/
theorem uniswapMintFeeRuntimeSecondSqrtLoopExitToRootComparison
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {x rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord
      sel : UInt256}
    (rd8067 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8067⟩
      [x, rootKLast, kLast, ⟨7899⟩, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1,
        reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1,
        reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hnlt : ¬ x.toNat < rootKLast.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7899⟩
      [rootKLast, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩,
        ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapSqrtRuntimeLoopExit rd8067 hnlt (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` branch after both roots are loaded where `rootK > rootKLast`,
setting up the checked subtraction `rootK - rootKLast`. -/
theorem uniswapMintFeeRuntimeAfterRootsPositiveSubEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord
      sel : UInt256}
    (rd7899 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7899⟩
      [rootKLast, ⟨0⟩, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hrootGt : rootKLast.toNat < rootK.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨6879⟩
      [rootKLast, rootK, ⟨7930⟩, ⟨7945⟩, ⟨0⟩, rootKLast, rootK, kLast, feeTo,
        ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimeAfterRootsPositiveSubEntryOfTail
    rd7899 hrootGt (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch through the checked subtraction and
slot-0 `totalSupply` load, stopping at the checked multiplication entry. -/
theorem uniswapMintFeeRuntimeAfterRootsPositiveSupplyMulEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord
      sel : UInt256}
    (rd6879 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨6879⟩
      [rootKLast, rootK, ⟨7930⟩, ⟨7945⟩, ⟨0⟩, rootKLast, rootK, kLast, feeTo,
        ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hrootGt : rootKLast.toNat < rootK.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨6780⟩
      [UInt256.sub rootK rootKLast, solcSlotWordAt ⟨0⟩ σFee I, ⟨7945⟩, ⟨0⟩,
        rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩,
        sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimeAfterRootsPositiveSupplyMulEntryOfTail
    rd6879 hrootGt (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch through the checked numerator multiplication. -/
theorem uniswapMintFeeRuntimePositiveNumeratorEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0 reserve1 toWord
      sel : UInt256}
    (rd6780 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨6780⟩
      [UInt256.sub rootK rootKLast, solcSlotWordAt ⟨0⟩ σFee I, ⟨7945⟩, ⟨0⟩,
        rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩,
        sel]
      mem aw rdata σFee k C)
    (hnumFit :
      (solcSlotWordAt ⟨0⟩ σFee I).toNat * (UInt256.sub rootK rootKLast).toNat <
        UInt256.size) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7945⟩
      [UInt256.mul (solcSlotWordAt ⟨0⟩ σFee I) (UInt256.sub rootK rootKLast),
        ⟨0⟩, rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩,
        amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩,
        sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveNumeratorEntryOfTail
    rd6780 hnumFit (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch setting up the denominator multiplication
`rootK * 5`. -/
theorem uniswapMintFeeRuntimePositiveDenominatorMulEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {numerator rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0
      reserve1 toWord sel : UInt256}
    (rd7945 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7945⟩
      [numerator, ⟨0⟩, rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0,
        ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨6780⟩
      [⟨5⟩, rootK, ⟨7970⟩, rootKLast, ⟨7982⟩, ⟨0⟩, numerator, rootKLast,
        rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1,
        amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveDenominatorMulEntryOfTail
    rd7945 (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch through checked denominator multiplication. -/
theorem uniswapMintFeeRuntimePositiveDenominatorProductEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {numerator rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1 reserve0
      reserve1 toWord sel : UInt256}
    (rd6780 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨6780⟩
      [⟨5⟩, rootK, ⟨7970⟩, rootKLast, ⟨7982⟩, ⟨0⟩, numerator, rootKLast,
        rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1,
        amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hrootK5Fit : rootK.toNat * 5 < UInt256.size) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7970⟩
      [UInt256.mul rootK ⟨5⟩, rootKLast, ⟨7982⟩, ⟨0⟩, numerator, rootKLast,
        rootK, kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1,
        amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveDenominatorProductEntryOfTail
    rd6780 hrootK5Fit (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch setting up the checked denominator addition. -/
theorem uniswapMintFeeRuntimePositiveDenominatorAddEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {denProduct numerator rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1
      reserve0 reserve1 toWord sel : UInt256}
    (rd7970 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7970⟩
      [denProduct, rootKLast, ⟨7982⟩, ⟨0⟩, numerator, rootKLast, rootK, kLast,
        feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1,
        balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8515⟩
      [rootKLast, denProduct, ⟨7982⟩, ⟨0⟩, numerator, rootKLast, rootK, kLast,
        feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1,
        balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveDenominatorAddEntryOfTail
    rd7970 (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch through checked denominator addition. -/
theorem uniswapMintFeeRuntimePositiveDenominatorEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {denProduct numerator rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1
      reserve0 reserve1 toWord sel : UInt256}
    (rd8515 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8515⟩
      [rootKLast, denProduct, ⟨7982⟩, ⟨0⟩, numerator, rootKLast, rootK, kLast,
        feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1,
        balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hdenFit : denProduct.toNat + rootKLast.toNat < UInt256.size) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7982⟩
      [denProduct + rootKLast, ⟨0⟩, numerator, rootKLast, rootK, kLast, feeTo,
        ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveDenominatorEntryOfTail
    rd8515 hdenFit (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch computing liquidity after the denominator is
known nonzero. -/
theorem uniswapMintFeeRuntimePositiveLiquidityEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {denominator numerator rootK rootKLast kLast feeTo amount0 amount1 balance0 balance1
      reserve0 reserve1 toWord sel : UInt256}
    (rd7982 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7982⟩
      [denominator, ⟨0⟩, numerator, rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1,
        reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1,
        reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hdenominatorNe : denominator ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7999⟩
      [UInt256.div numerator denominator, denominator, numerator, rootKLast, rootK, kLast,
        feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1,
        balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveLiquidityEntryOfTail
    rd7982 hdenominatorNe (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch where computed liquidity is zero, so the routine
returns without minting a fee. -/
theorem uniswapMintFeeRuntimePositiveLiquidityZeroNoMintReturn
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity denominator numerator rootK rootKLast kLast feeTo amount0 amount1 balance0
      balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd7999 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7999⟩
      [liquidity, denominator, numerator, rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1,
        reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1,
        reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hliqZero : liquidity = ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveLiquidityZeroNoMintReturnOfTail
    rd7999 hliqZero (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` continuation after the internal `_mint` call returns to pc 8014. -/
theorem uniswapMintFeeRuntimeAfterInternalMintReturn
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity denominator numerator rootK rootKLast kLast feeTo amount0 amount1 balance0
      balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd8014 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8014⟩
      [liquidity, denominator, numerator, rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1,
        reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1,
        reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3701⟩
      [⟨1⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimeAfterInternalMintReturnOfTail
    rd8014 (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only `_mintFee` positive-root branch where computed liquidity is nonzero, entering the
shared internal `_mint` routine. -/
theorem uniswapMintFeeRuntimePositiveLiquidityMintEntry
    {σ A I} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity denominator numerator rootK rootKLast kLast feeTo amount0 amount1 balance0
      balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd7999 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7999⟩
      [liquidity, denominator, numerator, rootKLast, rootK, kLast, feeTo, ⟨1⟩, reserve1,
        reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1,
        reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hliqNonzero : liquidity ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨8128⟩
      [liquidity, feeTo, ⟨8014⟩, liquidity, denominator, numerator, rootKLast, rootK,
        kLast, feeTo, ⟨1⟩, reserve1, reserve0, ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1,
        balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact uniswapMintFeeRuntimePositiveLiquidityMintEntryOfTail
    rd7999 hliqNonzero (by simp only [List.length_cons, List.length_nil]; omega)


end UniswapV2Pair
