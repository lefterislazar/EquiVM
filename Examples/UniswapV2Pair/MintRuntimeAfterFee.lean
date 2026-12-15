import Reasoning.Stepping
import Reasoning.Reach
import Examples.UniswapV2Pair.MintProportionalRuntimeCalls
import Examples.UniswapV2Pair.RuntimeBlocks_006
import Examples.UniswapV2Pair.RuntimeBlocks_013
import Examples.UniswapV2Pair.RuntimeBlocks_015
import Examples.UniswapV2Pair.RuntimeBlocks_016
import Examples.UniswapV2Pair.RuntimeBlocks_017
import Examples.UniswapV2Pair.RuntimeBlocks_029
import Examples.UniswapV2Pair.RuntimeBlocks_030
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxHeartbeats 1000000 in
/- Runtime-only `mint(address)` slice after `_mintFee`, branching into the initial-liquidity path
when `_totalSupply` is zero. -/
theorem uniswapMintRuntimeAfterMintFeeTotalSupplyZero
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd3701 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3701⟩
      [feeOn, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (htotalZero : solcSlotWordAt ⟨0⟩ σFee I = ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3713⟩
      [⟨0⟩, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  have hz : (σFee.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
      (fun ac => ac.storage.getD (UInt256.ofNat 0) (⟨0⟩ : UInt256))) = UInt256.ofNat 0 :=
    htotalZero
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_3701_fallthrough (by rd_stack) hz rd3701
  simp only [rd_block] at r
  rw [hz] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only `mint(address)` slice after `_mintFee`, branching into the proportional-liquidity
path when `_totalSupply` is nonzero. -/
theorem uniswapMintRuntimeAfterMintFeeTotalSupplyNonzero
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {feeOn totalSupply amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel :
      UInt256}
    (rd3701 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3701⟩
      [feeOn, ⟨0⟩, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (htotal : solcSlotWordAt ⟨0⟩ σFee I = totalSupply)
    (htotalNonzero : totalSupply ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3762⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  have ht : (σFee.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
      (fun ac => ac.storage.getD (UInt256.ofNat 0) (⟨0⟩ : UInt256))) = totalSupply := htotal
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_3701_taken (by rd_stack)
    (by rw [ht]; exact htotalNonzero) rd3701
  simp only [rd_block] at r
  rw [ht] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only initial-liquidity branch: checked `amount0 * amount1` and entry into
`sqrt(amount0 * amount1)`. -/
theorem uniswapMintRuntimeInitialLiquidityRootEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd3713 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3713⟩
      [⟨0⟩, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hfit : amount0.toNat * amount1.toNat < UInt256.size) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨8046⟩
      [UInt256.mul amount0 amount1, ⟨2531⟩, ⟨1000⟩, ⟨3742⟩, ⟨0⟩, feeOn, amount1,
        amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have r1 := uniswapV2Pair_block_3713 (by rd_stack) (by rw [h6780]; jump_dest) rd3713
  simp only [rd_block] at r1
  rw [h6780] at r1
  obtain ⟨_, _, r2⟩ := RD.uniswapSafeMathMulSuccess
    (a := amount0) (b := amount1) r1 hfit (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_3737 (by rd_stack) r2⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only initial-liquidity branch: if `sqrt(amount0 * amount1)` takes the small path,
the subsequent subtraction of `MINIMUM_LIQUIDITY` underflows and reverts. -/
theorem uniswapMintRuntimeInitialLiquiditySmallRootReverts
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd3713 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3713⟩
      [⟨0⟩, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σFee k C)
    (hfit : amount0.toNat * amount1.toNat < UInt256.size)
    (hsmall : (UInt256.mul amount0 amount1).toNat ≤ 3)
    (hmem : mem.size = 164)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      s0 := by
  obtain ⟨_, _, rd8046⟩ :=
    uniswapMintRuntimeInitialLiquidityRootEntry rd3713 hfit
  obtain ⟨_, _, rd2531⟩ :=
    uniswapSqrtRuntimeSmallReturns rd8046 hsmall (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have rd6879 := uniswapV2Pair_block_2531 (by rd_stack) (by rw [h6879]; jump_dest) rd2531
  simp only [rd_block] at rd6879
  rw [h6879] at rd6879
  have hrootLt :
      ((if UInt256.mul amount0 amount1 = ⟨0⟩ then ⟨0⟩ else ⟨1⟩) : UInt256).toNat <
        (⟨1000⟩ : UInt256).toNat := by
    by_cases hzero : UInt256.mul amount0 amount1 = ⟨0⟩
    · simp [hzero]
      decide
    · simp [hzero]
      decide
  exact RD.uniswapSafeMathSubUnderflow_aw6_size164_shared rd6879
    hrootLt hmem hmem64
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only initial-liquidity branch: if `sqrt(amount0 * amount1)` takes the large path,
continue to the sqrt loop header. -/
theorem uniswapMintRuntimeInitialLiquidityLargeRootLoopEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel : UInt256}
    (rd3713 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3713⟩
      [⟨0⟩, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hfit : amount0.toNat * amount1.toNat < UInt256.size)
    (hlarge : 3 < (UInt256.mul amount0 amount1).toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨8067⟩
      [UInt256.div (UInt256.mul amount0 amount1) ⟨2⟩ + ⟨1⟩,
        UInt256.mul amount0 amount1, UInt256.mul amount0 amount1, ⟨2531⟩, ⟨1000⟩,
        ⟨3742⟩, ⟨0⟩, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd8046⟩ :=
    uniswapMintRuntimeInitialLiquidityRootEntry rd3713 hfit
  exact uniswapSqrtRuntimeLargePrefix rd8046 hlarge
    (by simp only [List.length_cons, List.length_nil]; omega)


set_option maxHeartbeats 1000000 in
/- Runtime-only initial-liquidity branch from the checked `root - 1000` subtraction to the
internal `_mint(address(0), 1000)` entry. -/
theorem uniswapMintRuntimeInitialMinimumMintEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {root feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd2531 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨2531⟩
      [root, ⟨1000⟩, ⟨3742⟩, ⟨0⟩, feeOn, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σFee k C)
    (hliquidity : liquidity = UInt256.sub root ⟨1000⟩)
    (hrootGeMin : (⟨1000⟩ : UInt256).toNat ≤ root.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨8128⟩
      [⟨1000⟩, ⟨0⟩, ⟨3757⟩, ⟨0⟩, feeOn, amount1, amount0, balance1, balance0,
        reserve1, reserve0, liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σFee k' C' := by
  subst hliquidity
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have rd6879 := uniswapV2Pair_block_2531 (by rd_stack) (by rw [h6879]; jump_dest) rd2531
  simp only [rd_block] at rd6879
  rw [h6879] at rd6879
  obtain ⟨_, _, rd3742⟩ :=
    RD.uniswapSafeMathSubSuccess rd6879 hrootGeMin (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_3742 (by rd_stack) rd3742⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only initial-liquidity branch after `sqrt` has returned: subtract
`MINIMUM_LIQUIDITY`, mint that minimum amount to the zero address, and rejoin the shared
`liquidity > 0` check. -/
theorem uniswapMintRuntimeInitialLiquidityAfterRootEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {root feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd2531 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨2531⟩
      [root, ⟨1000⟩, ⟨3742⟩, ⟨0⟩, feeOn, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σFee k C)
    (hliquidity : liquidity = UInt256.sub root ⟨1000⟩)
    (hrootGeMin : (⟨1000⟩ : UInt256).toNat ≤ root.toNat)
    (hperm : I.perm = true)
    (htotalFitMin :
      (solcSlotWordAt ⟨0⟩ σFee I).toNat + (⟨1000⟩ : UInt256).toNat < UInt256.size)
    (hbalanceFitMin :
      (uniswapCodeOwnerStorageWord I
        (sstoreAccountMap I.codeOwner σFee ⟨0⟩
          (solcSlotWordAt ⟨0⟩ σFee I + (⟨1000⟩ : UInt256)))
        (uniswapInternalMintBalanceHashSlot ⟨0⟩ mem)).toNat +
          (⟨1000⟩ : UInt256).toNat < UInt256.size)
    (hmem : mem.size = 164)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    let minimumMem :=
      uniswapInternalMintLogMem (⟨1000⟩ : UInt256)
        (uniswapInternalMintBalanceHashMem ⟨0⟩
          (uniswapInternalMintBalanceHashMem ⟨0⟩ mem))
    let σAfterMinimum :=
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σFee ⟨0⟩
          (solcSlotWordAt ⟨0⟩ σFee I + (⟨1000⟩ : UInt256)))
        (uniswapInternalMintBalanceHashSlot ⟨0⟩
          (uniswapInternalMintBalanceHashMem ⟨0⟩ mem))
        (uniswapCodeOwnerStorageWord I
          (sstoreAccountMap I.codeOwner σFee ⟨0⟩
            (solcSlotWordAt ⟨0⟩ σFee I + (⟨1000⟩ : UInt256)))
          (uniswapInternalMintBalanceHashSlot ⟨0⟩ mem) + (⟨1000⟩ : UInt256))
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3841⟩
      [⟨0⟩, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      minimumMem feeToStaticcallActiveWords rdata σAfterMinimum k' C' := by
  let minimumMem :=
    uniswapInternalMintLogMem (⟨1000⟩ : UInt256)
      (uniswapInternalMintBalanceHashMem ⟨0⟩
        (uniswapInternalMintBalanceHashMem ⟨0⟩ mem))
  let σAfterMinimum :=
    sstoreAccountMap I.codeOwner
      (sstoreAccountMap I.codeOwner σFee ⟨0⟩
        (solcSlotWordAt ⟨0⟩ σFee I + (⟨1000⟩ : UInt256)))
      (uniswapInternalMintBalanceHashSlot ⟨0⟩
        (uniswapInternalMintBalanceHashMem ⟨0⟩ mem))
      (uniswapCodeOwnerStorageWord I
        (sstoreAccountMap I.codeOwner σFee ⟨0⟩
          (solcSlotWordAt ⟨0⟩ σFee I + (⟨1000⟩ : UInt256)))
        (uniswapInternalMintBalanceHashSlot ⟨0⟩ mem) + (⟨1000⟩ : UInt256))
  obtain ⟨_, _, rd8128⟩ :=
    uniswapMintRuntimeInitialMinimumMintEntry rd2531 hliquidity hrootGeMin
  obtain ⟨_, _, rd3757⟩ :=
    uniswapInternalMintRuntimeSuccess rd8128 hperm htotalFitMin hbalanceFitMin
      (uniswapInternalMintDoubleBalanceHashMem_mload64_of_ge160 ⟨0⟩
        (by rw [hmem]; omega) hmem64)
      (uniswapInternalMintSuccessMem_mload64_of_ge160 ⟨0⟩ (⟨1000⟩ : UInt256)
        (by rw [hmem]; omega) hmem64)
      (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_3757 (by rd_stack) rd3757⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only proportional-liquidity branch: checked `amount0 * _totalSupply`, denominator
guard for `_reserve0`, and division by `_reserve0`. -/
theorem uniswapMintRuntimeProportionalLiquidity0Entry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {feeOn totalSupply amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel :
      UInt256}
    (rd3762 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3762⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hfit : amount0.toNat * totalSupply.toNat < UInt256.size)
    (hreserve0Nonzero : reserve0 ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3800⟩
      [UInt256.div (UInt256.mul amount0 totalSupply) reserve0, ⟨3838⟩, totalSupply,
        feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩, toWord,
        ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd6780⟩ := RD.uniswapMintProportionalMul0Entry rd3762 hclean0
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, rd3791⟩ := RD.uniswapSafeMathMulSuccess
    (a := amount0) (b := totalSupply) rd6780 hfit (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rd3798 := uniswapV2Pair_block_3791_taken (by rd_stack) hreserve0Nonzero rd3791
  exact ⟨_, _, uniswapV2Pair_seg_3798_3800 (by rd_stack) rd3798⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only proportional-liquidity branch: checked `amount1 * _totalSupply`, denominator
guard for `_reserve1`, division by `_reserve1`, and entry into `min(liquidity0, liquidity1)`. -/
theorem uniswapMintRuntimeProportionalLiquidity1MinEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {liquidity0 feeOn totalSupply amount0 amount1 balance0 balance1 reserve0 reserve1 toWord
      sel : UInt256}
    (rd3800 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3800⟩
      [liquidity0, ⟨3838⟩, totalSupply, feeOn, amount1, amount0, balance1, balance0,
        reserve1, reserve0, ⟨0⟩, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hfit : amount1.toNat * totalSupply.toNat < UInt256.size)
    (hreserve1Nonzero : reserve1 ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨8278⟩
      [UInt256.div (UInt256.mul amount1 totalSupply) reserve1, liquidity0, ⟨3838⟩,
        totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd6780⟩ := RD.uniswapMintProportionalMul1Entry rd3800 hclean1
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, rd3825⟩ := RD.uniswapSafeMathMulSuccess
    (a := amount1) (b := totalSupply) rd6780 hfit (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rd3832 := uniswapV2Pair_block_3825_taken (by rd_stack) hreserve1Nonzero rd3825
  exact ⟨_, _, uniswapV2Pair_block_3832 (by rd_stack) rd3832⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only shared `min(uint256,uint256)` routine.  The compiler pushes `y` above `x`; the
routine returns the same word as the Stele `minFunctionResultWord x y`. -/
theorem uniswapMinRuntimeReturns {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {x y ret : UInt256} {R : List UInt256}
    (rd8278 : RD fork uniswapV2PairBytecode ee g s0 ⟨8278⟩ (y :: x :: ret :: R)
      mem aw rdata σ k C)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ret (minFunctionResultWord x y :: R)
      mem aw rdata σ k' C' := by
  by_cases hlt : x.toNat < y.toNat
  · have r1 := uniswapV2Pair_block_8278_taken (by rd_stack) (by rw [ult_one hlt]; decide) rd8278
    have r2 := uniswapV2Pair_block_8293 (by rd_stack) r1
    have r3 := uniswapV2Pair_block_8295 (by rd_stack) hret r2
    simp only [rd_block] at r3
    exact ⟨_, _, by simpa [minFunctionResultWord, hlt] using r3⟩
  · have hle : y.toNat ≤ x.toNat := by omega
    have r1 := uniswapV2Pair_block_8278_fallthrough (by rd_stack) (by rw [ult_zero hle]; rfl) rd8278
    have r2 := uniswapV2Pair_block_8288 (by rd_stack) r1
    have r3 := uniswapV2Pair_block_8295 (by rd_stack) hret r2
    simp only [rd_block] at r3
    exact ⟨_, _, by simpa [minFunctionResultWord, hlt] using r3⟩


set_option maxHeartbeats 1000000 in
/- Runtime-only proportional-liquidity branch through `min(liquidity0, liquidity1)`, rejoining at
the common `liquidity > 0` check. -/
theorem uniswapMintRuntimeProportionalLiquidityEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {feeOn totalSupply amount0 amount1 balance0 balance1 reserve0 reserve1 toWord sel :
      UInt256}
    (rd3762 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3762⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0, ⟨0⟩,
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hclean0 : UInt256.land reserve0 reserve112Mask = reserve0)
    (hclean1 : UInt256.land reserve1 reserve112Mask = reserve1)
    (hfit0 : amount0.toNat * totalSupply.toNat < UInt256.size)
    (hfit1 : amount1.toNat * totalSupply.toNat < UInt256.size)
    (hreserve0Nonzero : reserve0 ≠ ⟨0⟩)
    (hreserve1Nonzero : reserve1 ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3841⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        minFunctionResultWord (UInt256.div (UInt256.mul amount0 totalSupply) reserve0)
          (UInt256.div (UInt256.mul amount1 totalSupply) reserve1),
        toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  obtain ⟨_, _, rd3800⟩ :=
    uniswapMintRuntimeProportionalLiquidity0Entry rd3762 hclean0 hfit0 hreserve0Nonzero
  obtain ⟨_, _, rd8278⟩ :=
    uniswapMintRuntimeProportionalLiquidity1MinEntry rd3800 hclean1 hfit1 hreserve1Nonzero
  obtain ⟨_, _, rd3838⟩ := uniswapMinRuntimeReturns rd8278 (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_3838 (by rd_stack) rd3838⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only common Mint branch: the `liquidity > 0` check succeeds and control enters the
internal `_mint(to, liquidity)` routine. -/
theorem uniswapMintRuntimeLiquidityMintEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3841 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3841⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C)
    (hliqNonzero : liquidity ≠ ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨8128⟩
      [liquidity, toWord, ⟨3914⟩, totalSupply, feeOn, amount1, amount0, balance1, balance0,
        reserve1, reserve0, liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  have hgt : UInt256.gt liquidity (UInt256.ofNat 0) = ⟨1⟩ := by
    apply ugt_one
    rw [show (UInt256.ofNat 0).toNat = 0 from by decide]
    exact Nat.pos_of_ne_zero (by
      intro hzero
      exact hliqNonzero (uint256_toNat_eq_zero hzero))
  have rd3904 := uniswapV2Pair_block_3841_taken (by rd_stack) (by rw [hgt]; decide) rd3841
  exact ⟨_, _, uniswapV2Pair_block_3904 (by rd_stack) rd3904⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only common Mint branch through the internal `_mint(to, liquidity)` routine. -/
theorem uniswapMintRuntimeLiquidityMintReturn
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3841 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3841⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σFee k C)
    (hliqNonzero : liquidity ≠ ⟨0⟩)
    (hperm : I.perm = true)
    (htotalFit : (solcSlotWordAt ⟨0⟩ σFee I).toNat + liquidity.toNat < UInt256.size)
    (hbalanceFit :
      (uniswapCodeOwnerStorageWord I
        (sstoreAccountMap I.codeOwner σFee ⟨0⟩ (solcSlotWordAt ⟨0⟩ σFee I + liquidity))
        (uniswapInternalMintBalanceHashSlot toWord mem)).toNat + liquidity.toNat <
          UInt256.size)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥
            (uniswapInternalMintBalanceHashMem toWord
              (uniswapInternalMintBalanceHashMem toWord mem)).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((uniswapInternalMintBalanceHashMem toWord
            (uniswapInternalMintBalanceHashMem toWord mem)).readWithPadding
              (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩)
    (hlogMload64 :
      (if (⟨64⟩ : UInt256).toNat ≥
            (uniswapInternalMintLogMem liquidity
              (uniswapInternalMintBalanceHashMem toWord
                (uniswapInternalMintBalanceHashMem toWord mem))).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((uniswapInternalMintLogMem liquidity
            (uniswapInternalMintBalanceHashMem toWord
              (uniswapInternalMintBalanceHashMem toWord mem))).readWithPadding
              (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3914⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      (uniswapInternalMintLogMem liquidity
        (uniswapInternalMintBalanceHashMem toWord
          (uniswapInternalMintBalanceHashMem toWord mem)))
      feeToStaticcallActiveWords rdata
      (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σFee ⟨0⟩ (solcSlotWordAt ⟨0⟩ σFee I + liquidity))
          (uniswapInternalMintBalanceHashSlot toWord (uniswapInternalMintBalanceHashMem toWord mem))
          (uniswapCodeOwnerStorageWord I
            (sstoreAccountMap I.codeOwner σFee ⟨0⟩ (solcSlotWordAt ⟨0⟩ σFee I + liquidity))
            (uniswapInternalMintBalanceHashSlot toWord mem) + liquidity)) k' C' := by
  obtain ⟨_, _, rd8128⟩ := uniswapMintRuntimeLiquidityMintEntry rd3841 hliqNonzero
  exact uniswapInternalMintRuntimeSuccess rd8128 hperm htotalFit hbalanceFit hmload64
    hlogMload64 (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix: setup for the internal `_update(balance0, balance1, _reserve0,
_reserve1)` routine after `_mint(to, liquidity)` returns. -/
theorem uniswapMintRuntimeUpdateEntry
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σFee : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3914 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3914⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨6959⟩
      [reserve1, reserve0, balance1, balance0, ⟨3926⟩, totalSupply, feeOn, amount1, amount0,
        balance1, balance0, reserve1, reserve0, liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σFee k' C' := by
  exact ⟨_, _, uniswapV2Pair_block_3914 (by rd_stack) rd3914⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint `_update` elapsed-zero path through the packed reserve `SSTORE`, stopping
before `Sync` event emission. -/
theorem uniswapMintRuntimeUpdateElapsedZeroStore
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σMint : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd6959 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨6959⟩
      [reserve1, reserve0, balance1, balance0, ⟨3926⟩, totalSupply, feeOn, amount1, amount0,
        balance1, balance0, reserve1, reserve0, liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σMint k C)
    (hfit0 : balance0.toNat ≤ reserve112Mask.toNat)
    (hfit1 : balance1.toNat ≤ reserve112Mask.toNat)
    (helapsed0 :
      UInt256.land (uniswapUpdateElapsedWord (solcSlotWordAt ⟨8⟩ σMint I) I) reserve32Mask =
        ⟨0⟩)
    (hperm : I.perm = true) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨7339⟩
      [reserve112Shift, reserve112Mask,
        uniswapUpdatePackedReserveWord (solcSlotWordAt ⟨8⟩ σMint I)
          (uniswapUpdateTimestampWord I) balance1 balance0,
        uniswapUpdateElapsedWord (solcSlotWordAt ⟨8⟩ σMint I) I,
        uniswapUpdateTimestampWord I,
        reserve1, reserve0, balance1, balance0, ⟨3926⟩, totalSupply, feeOn, amount1, amount0,
        balance1, balance0, reserve1, reserve0, liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata
      (sstoreAccountMap I.codeOwner σMint ⟨8⟩
        (uniswapUpdatePackedReserveWord (solcSlotWordAt ⟨8⟩ σMint I)
          (uniswapUpdateTimestampWord I) balance1 balance0)) k' C' := by
  obtain ⟨_, _, rd7060⟩ := RD.uniswapUpdateOverflowGuardOk rd6959 hfit0 hfit1
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, rd7241⟩ := RD.uniswapUpdateElapsedZeroSkipsCumulatives rd7060
    (by
      simpa [uniswapUpdateElapsedWord, uniswapUpdateTimestampWord, solcSlotWordAt, solcSlotWord]
        using helapsed0)
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, rd7339⟩ := RD.uniswapUpdateStorePackedReserves
    (by
      simpa [uniswapUpdateElapsedWord, uniswapUpdateTimestampWord, solcSlotWordAt,
        solcSlotWord] using rd7241)
    hperm
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, by
    simpa [uniswapUpdateElapsedWord, uniswapUpdateTimestampWord, solcSlotWordAt,
      solcSlotWord] using rd7339⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint `_update` suffix: emit `Sync` and return from `_update` to pc 3926.  The
memory hypotheses are explicit because callers may enter `_update` with different memory shapes. -/
theorem uniswapMintRuntimeUpdateEmitSyncReturn
    {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {packed elapsed timestamp reserve1 reserve0 balance1 balance0 totalSupply feeOn amount1
      amount0 liquidity toWord sel : UInt256}
    {mem rdata : ByteArray} {aw awLoad awLog : UInt256}
    {mcostLoad mcostStore0 mcostStore1 mcostLoadLog mcostLog : ℕ}
    {σUpd : AccountMap}
    (rd7339 : RD fork uniswapV2PairBytecode ee g s0 ⟨7339⟩
      [reserve112Shift, reserve112Mask, packed, elapsed, timestamp, reserve1, reserve0,
        balance1, balance0, ⟨3926⟩, totalSupply, feeOn, amount1, amount0, balance1,
        balance0, reserve1, reserve0, liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σUpd k C)
    (hmcLoad : Cₘ (M aw ⟨64⟩ ⟨32⟩) - Cₘ aw = mcostLoad)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hawLoad : UInt256.ofNat (MachineState.M aw.toNat 64 32) = awLoad)
    (hmcStore0 : Cₘ (M awLoad ⟨128⟩ ⟨32⟩) - Cₘ awLoad = mcostStore0)
    (hawStore0 : UInt256.ofNat (MachineState.M awLoad.toNat 128 32) = awLog)
    (hmcStore1 : Cₘ (M awLog (⟨128⟩ + ⟨32⟩) ⟨32⟩) - Cₘ awLog = mcostStore1)
    (hawStore1 :
      UInt256.ofNat (MachineState.M awLog.toNat (((⟨128⟩ : UInt256) + ⟨32⟩).toNat) 32) =
        awLog)
    (hmcLoadLog : Cₘ (M awLog ⟨64⟩ ⟨32⟩) - Cₘ awLog = mcostLoadLog)
    (hmload64Log :
      (if (⟨64⟩ : UInt256).toNat ≥ (uniswapSyncLogMem packed mem).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((uniswapSyncLogMem packed mem).readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hawLoadLog : UInt256.ofNat (MachineState.M awLog.toNat 64 32) = awLog)
    (hmcLog : Cₘ (M awLog ⟨128⟩ (⟨64⟩ + UInt256.sub ⟨128⟩ ⟨128⟩)) - Cₘ awLog = mcostLog)
    (hawLog : UInt256.ofNat
      (MachineState.M awLog.toNat 128
        (((⟨64⟩ : UInt256) + UInt256.sub ⟨128⟩ ⟨128⟩).toNat)) = awLog)
    (hperm : ee.perm = true) :
    ∃ k' C', RD fork uniswapV2PairBytecode ee g s0 ⟨3926⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      (uniswapSyncLogMem packed mem) awLog rdata σUpd k' C' := by
  exact RD.uniswapUpdateEmitSyncAndJump
    (packed := packed) (elapsed := elapsed) (timestamp := timestamp) (reserve1 := reserve1)
    (reserve0 := reserve0) (balance1 := balance1) (balance0 := balance0) (ret := ⟨3926⟩)
    (R := [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
      liquidity, toWord, ⟨861⟩, sel])
    rd7339 hmcLoad hmload64 hawLoad hmcStore0 hawStore0 hmcStore1 hawStore1 hmcLoadLog
    hmload64Log hawLoadLog hmcLog hawLog hperm (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix after `_update`: when `feeOn` is false, skip the `kLast` update. -/
theorem uniswapMintRuntimeAfterUpdateFeeOff
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σUpd : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3926 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3926⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σUpd k C)
    (hfeeOff : feeOn = ⟨0⟩) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3974⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σUpd k' C' := by
  exact ⟨_, _, uniswapV2Pair_block_3926_taken (by rd_stack) (by rw [hfeeOff]; decide) rd3926⟩

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix after `_update`: when `feeOn` is true, update `kLast` from the
freshly packed reserves in slot 8 and rejoin at pc 3974. -/
theorem uniswapMintRuntimeAfterUpdateFeeOn
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σUpd : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3926 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3926⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata σUpd k C)
    (hfeeOn : feeOn ≠ ⟨0⟩)
    (hfit :
      (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask).toNat *
          (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
            reserve112Mask).toNat < UInt256.size)
    (hperm : I.perm = true) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3974⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem aw rdata
      (sstoreAccountMap I.codeOwner σUpd ⟨11⟩
        (UInt256.mul (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask)
          (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
            reserve112Mask))) k' C' := by
  let slot8 := solcSlotWordAt ⟨8⟩ σUpd I
  let packedReserve0 := UInt256.land slot8 reserve112Mask
  let packedReserve1 := UInt256.land (UInt256.div slot8 reserve112Shift) reserve112Mask
  have h6780 : UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ := by
    decide
  have rd3933 := uniswapV2Pair_block_3926_fallthrough (by rd_stack)
    (isZero_eq_zero_of_ne hfeeOn) rd3926
  obtain ⟨_, _, rd6780⟩ := uniswapV2Pair_block_3933 (by rd_stack) (by rw [h6780]; jump_dest)
    rd3933
  simp only [rd_block] at rd6780
  rw [h6780] at rd6780
  obtain ⟨_, _, rd3970⟩ := RD.uniswapSafeMathMulSuccess
    (a := packedReserve0) (b := packedReserve1) rd6780 hfit (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, rd3974⟩ := uniswapV2Pair_block_3970 (by rd_stack) hperm rd3970
  exact ⟨_, _, rd3974⟩

abbrev uniswapMintTopic : UInt256 :=
  ⟨0x4c209b5fc8ad50758f13e2e1088ba56a560dff690a1c6fef26394f4c03821c4f⟩

abbrev uniswapMintLogMem
    (amount0 amount1 : UInt256) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray amount1).write 0
    ((UInt256.toByteArray amount0).write 0 mem 128 32) 160 32

abbrev uniswapMintReturnMem
    (liquidity amount0 amount1 : UInt256) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray liquidity).write 0 (uniswapMintLogMem amount0 amount1 mem) 128 32

theorem uniswapMintLogMem_size
    (amount0 amount1 : UInt256) {mem : ByteArray} (hmem : mem.size = 192) :
    (uniswapMintLogMem amount0 amount1 mem).size = 192 := by
  unfold uniswapMintLogMem
  have hamount0 :
      ((UInt256.toByteArray amount0).write 0 mem 128 32).size = 192 := by
    exact toByteArray_write32_size_of_le mem amount0 128 192 192 hmem
      (by rw [hmem]; omega) (by omega)
  exact toByteArray_write32_size_of_le
    ((UInt256.toByteArray amount0).write 0 mem 128 32) amount1 160 192 192 hamount0
    (by rw [hamount0]; omega) (by omega)

theorem uniswapMintLogMem_read64
    (amount0 amount1 : UInt256) {mem : ByteArray}
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (uniswapMintLogMem amount0 amount1 mem).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold uniswapMintLogMem
  have hamount0 :
      ((UInt256.toByteArray amount0).write 0 mem 128 32).size = 192 := by
    exact toByteArray_write32_size_of_le mem amount0 128 192 192 hmem
      (by rw [hmem]; omega) (by omega)
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
      (by rw [hamount0]; omega) (by omega)]
  rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size])
      (by rw [hmem]; omega) (by omega)]
  exact hmem64

theorem uniswapMintLogMem_mload64
    (amount0 amount1 : UInt256) {mem : ByteArray}
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (if (⟨64⟩ : UInt256).toNat ≥ (uniswapMintLogMem amount0 amount1 mem).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((uniswapMintLogMem amount0 amount1 mem).readWithPadding (⟨64⟩ : UInt256).toNat
          32))) =
      ⟨128⟩ :=
  mloadFreePtrValue
    (by rw [uniswapMintLogMem_size amount0 amount1 hmem]; decide)
    (uniswapMintLogMem_read64 amount0 amount1 hmem hmem64)

theorem uniswapMintReturnMem_size
    (liquidity amount0 amount1 : UInt256) {mem : ByteArray} (hmem : mem.size = 192) :
    (uniswapMintReturnMem liquidity amount0 amount1 mem).size = 192 := by
  unfold uniswapMintReturnMem
  exact toByteArray_write32_size_of_le
    (uniswapMintLogMem amount0 amount1 mem) liquidity 128 192 192
    (uniswapMintLogMem_size amount0 amount1 hmem)
    (by rw [uniswapMintLogMem_size amount0 amount1 hmem]; omega) (by omega)

theorem uniswapMintReturnMem_read64
    (liquidity amount0 amount1 : UInt256) {mem : ByteArray}
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (uniswapMintReturnMem liquidity amount0 amount1 mem).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold uniswapMintReturnMem
  rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size])
      (by rw [uniswapMintLogMem_size amount0 amount1 hmem]; omega) (by omega),
    uniswapMintLogMem_read64 amount0 amount1 hmem hmem64]

theorem uniswapMintReturnMem_mload64
    (liquidity amount0 amount1 : UInt256) {mem : ByteArray}
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (if (⟨64⟩ : UInt256).toNat ≥ (uniswapMintReturnMem liquidity amount0 amount1 mem).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((uniswapMintReturnMem liquidity amount0 amount1 mem).readWithPadding
          (⟨64⟩ : UInt256).toNat 32))) =
      ⟨128⟩ :=
  mloadFreePtrValue
    (by rw [uniswapMintReturnMem_size liquidity amount0 amount1 hmem]; decide)
    (uniswapMintReturnMem_read64 liquidity amount0 amount1 hmem hmem64)

theorem uniswapMintReturnMem_read128
    (liquidity amount0 amount1 : UInt256) {mem : ByteArray} (hmem : mem.size = 192) :
    (uniswapMintReturnMem liquidity amount0 amount1 mem).readWithPadding 128 32 =
      UInt256.toByteArray liquidity := by
  unfold uniswapMintReturnMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (by rw [uniswapMintLogMem_size amount0 amount1 hmem]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray liquidity).size ≤ 32
    rw [toByteArray_size])

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix from the post-`_update` rejoin: emit `Mint`, unlock the pair, clean
the stack, and jump to the shared uint256 return wrapper at pc 861. -/
theorem uniswapMintRuntimeFinalizeToReturnWrapper
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σPost : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3974 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3974⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σPost k C)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hlogMload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (uniswapMintLogMem amount0 amount1 mem).size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian
          ((uniswapMintLogMem amount0 amount1 mem).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hperm : I.perm = true) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨861⟩
      [liquidity, sel]
      (uniswapMintLogMem amount0 amount1 mem) feeToStaticcallActiveWords rdata
      (sstoreAccountMap I.codeOwner σPost ⟨12⟩ (⟨1⟩ : UInt256)) k' C' := by
  have hld : memLoad (UInt256.ofNat 64) mem = ⟨128⟩ := hmload64
  obtain ⟨_, _, r⟩ := uniswapV2Pair_block_3974 (by rd_stack) hperm (by jump_dest) rd3974
  simp only [rd_block] at r
  rw [hld] at r
  have hld2 : memLoad (UInt256.ofNat 64)
      (amount1.toByteArray.write 0 (amount0.toByteArray.write 0 mem (⟨128⟩ : UInt256).toNat 32)
        ((⟨128⟩ : UInt256) + UInt256.ofNat 32).toNat 32) = ⟨128⟩ := hlogMload64
  rw [hld2] at r
  have haw : M (M (M (M (M feeToStaticcallActiveWords (UInt256.ofNat 64) ⟨32⟩) ⟨128⟩ ⟨32⟩)
      ((⟨128⟩ : UInt256) + UInt256.ofNat 32) ⟨32⟩) (UInt256.ofNat 64) ⟨32⟩) ⟨128⟩
      (UInt256.sub (⟨128⟩ : UInt256) ⟨128⟩ + UInt256.ofNat 64) = feeToStaticcallActiveWords := by
    decide
  rw [haw] at r
  exact ⟨_, _, r⟩

theorem RD.uniswapReturnWord861FromFeeMem {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {val ret : UInt256} {R : List UInt256} {mem memout rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨861⟩ (val :: ret :: R)
      mem feeToStaticcallActiveWords rdata acc k C)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32)))
        = ⟨128⟩)
    (hmemout : (UInt256.toByteArray val).write 0 mem 128 32 = memout)
    (hmemoutLoad64 :
      (if (⟨64⟩ : UInt256).toNat ≥ memout.size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian (memout.readWithPadding (⟨64⟩ : UInt256).toNat 32)))
        = ⟨128⟩)
    (hread128 : memout.readWithPadding 128 32 = UInt256.toByteArray val)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0 acc (UInt256.toByteArray val) := by
  have r := uniswapV2Pair_block_861 (by rd_stack) h
  have hld : memLoad (UInt256.ofNat 64) mem = ⟨128⟩ := hmload64
  rw [hld, show (⟨128⟩ : UInt256).toNat = 128 from rfl, hmemout] at r
  have hld2 : memLoad (UInt256.ofNat 64) memout = ⟨128⟩ := hmemoutLoad64
  rw [hld2, show (UInt256.ofNat 32 + UInt256.sub (⟨128⟩ : UInt256) ⟨128⟩).toNat = 32 from by
    decide, show (⟨128⟩ : UInt256).toNat = 128 from rfl, hread128] at r
  exact r

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix from the post-`_update` rejoin through the final ABI `uint256`
return. -/
theorem uniswapMintRuntimeFinalizeReturns
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σPost : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3974 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3974⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σPost k C)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hlogMload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (uniswapMintLogMem amount0 amount1 mem).size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian
          ((uniswapMintLogMem amount0 amount1 mem).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hretMload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (uniswapMintReturnMem liquidity amount0 amount1 mem).size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian
          ((uniswapMintReturnMem liquidity amount0 amount1 mem).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (hretRead128 :
      (uniswapMintReturnMem liquidity amount0 amount1 mem).readWithPadding 128 32 =
        UInt256.toByteArray liquidity)
    (hperm : I.perm = true) :
    RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      s0
      (sstoreAccountMap I.codeOwner σPost ⟨12⟩ (⟨1⟩ : UInt256))
      (UInt256.toByteArray liquidity) := by
  obtain ⟨_, _, rd861⟩ :=
    uniswapMintRuntimeFinalizeToReturnWrapper rd3974 hmload64 hlogMload64 hperm
  exact RD.uniswapReturnWord861FromFeeMem
    (val := liquidity) (ret := sel) (R := []) rd861 hlogMload64
    (by unfold uniswapMintReturnMem; rfl)
    hretMload64 hretRead128
    (by simp only [List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix after `_update` through the final ABI return, fee-off branch. -/
theorem uniswapMintRuntimeAfterUpdateFeeOffReturns
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σUpd : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3926 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3926⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σUpd k C)
    (hfeeOff : feeOn = ⟨0⟩)
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hperm : I.perm = true) :
    RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      s0
      (sstoreAccountMap I.codeOwner σUpd ⟨12⟩ (⟨1⟩ : UInt256))
      (UInt256.toByteArray liquidity) := by
  obtain ⟨_, _, rd3974⟩ := uniswapMintRuntimeAfterUpdateFeeOff rd3926 hfeeOff
  have hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩ :=
    mloadFreePtrValue (by rw [hmem]; decide) hmem64
  exact uniswapMintRuntimeFinalizeReturns rd3974 hmload64
    (uniswapMintLogMem_mload64 amount0 amount1 hmem hmem64)
    (uniswapMintReturnMem_mload64 liquidity amount0 amount1 hmem hmem64)
    (uniswapMintReturnMem_read128 liquidity amount0 amount1 hmem) hperm

set_option maxHeartbeats 1000000 in
/- Runtime-only Mint suffix after `_update` through the final ABI return, fee-on branch. -/
theorem uniswapMintRuntimeAfterUpdateFeeOnReturns
    {s0 : State} {I : ExecutionEnv} {g : UInt256}
    {σUpd : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256}
    (rd3926 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      s0 ⟨3926⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σUpd k C)
    (hfeeOn : feeOn ≠ ⟨0⟩)
    (hfit :
      (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask).toNat *
          (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
            reserve112Mask).toNat < UInt256.size)
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hperm : I.perm = true) :
    RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      s0
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σUpd ⟨11⟩
          (UInt256.mul (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask)
            (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
              reserve112Mask))) ⟨12⟩ (⟨1⟩ : UInt256))
      (UInt256.toByteArray liquidity) := by
  obtain ⟨_, _, rd3974⟩ := uniswapMintRuntimeAfterUpdateFeeOn rd3926 hfeeOn hfit hperm
  have hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩ :=
    mloadFreePtrValue (by rw [hmem]; decide) hmem64
  exact uniswapMintRuntimeFinalizeReturns rd3974 hmload64
    (uniswapMintLogMem_mload64 amount0 amount1 hmem hmem64)
    (uniswapMintReturnMem_mload64 liquidity amount0 amount1 hmem hmem64)
    (uniswapMintReturnMem_read128 liquidity amount0 amount1 hmem) hperm

end UniswapV2Pair
