import Examples.UniswapV2Pair.BurnBeforeFeeSource
import Examples.UniswapV2Pair.Invalid
import Examples.UniswapV2Pair.RuntimeSegments
import Examples.UniswapV2Pair.RuntimeBlocks_018
import Examples.UniswapV2Pair.RuntimeBlocks_019

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeTotalSupplyLoaded
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw feeOn : UInt256} {R : List UInt256} {k C : ℕ}
    (rd4472 : RD fork uniswapV2PairBytecode I g s0 ⟨4472⟩ (feeOn :: ⟨0⟩ :: R)
      mem aw rdata σ k C) (hov : R.length + 8 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4479⟩
      (solcSlotWordAt ⟨0⟩ σ I :: feeOn :: R) mem aw rdata σ k' C' := by
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_4472_4479 (by rd_stack) rd4472
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount0MulEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw totalSupply feeOn liquidity balance0 balance1 : UInt256}
    {R : List UInt256} {k C : ℕ}
    (rd4479 : RD fork uniswapV2PairBytecode I g s0 ⟨4479⟩
      (totalSupply :: feeOn :: liquidity :: balance1 :: balance0 :: R) mem aw rdata σ k C)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6780⟩
      (balance0 :: liquidity :: ⟨4495⟩ :: totalSupply :: totalSupply :: feeOn :: liquidity ::
        balance1 :: balance0 :: R) mem aw rdata σ k' C' := by
  have r := uniswapV2Pair_seg_4479_4495 (by rd_stack) (by jump_dest) rd4479
  simp only [rd_block] at r
  rw [show UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ from by decide]
    at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount1MulEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw totalSupply feeOn liquidity balance0 balance1 : UInt256}
    {R : List UInt256} {k C : ℕ}
    (rd4506 : RD fork uniswapV2PairBytecode I g s0 ⟨4506⟩
      (totalSupply :: feeOn :: liquidity :: balance1 :: balance0 :: R) mem aw rdata σ k C)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6780⟩
      (balance1 :: liquidity :: ⟨4522⟩ :: totalSupply :: totalSupply :: feeOn :: liquidity ::
        balance1 :: balance0 :: R) mem aw rdata σ k' C' := by
  have r := uniswapV2Pair_seg_4506_4522 (by rd_stack) (by jump_dest) rd4506
  simp only [rd_block] at r
  rw [show UInt256.land (UInt256.ofNat 6780) (UInt256.ofNat 4294967295) = ⟨6780⟩ from by decide]
    at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount0DivSuccess
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw product totalSupply : UInt256}
    {R : List UInt256} {k C : ℕ}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4495⟩ (product :: totalSupply :: R)
      mem aw rdata σ k C)
    (hnonzero : totalSupply ≠ ⟨0⟩) (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4504⟩
      (UInt256.div product totalSupply :: R) mem aw rdata σ k' C' := by
  exact ⟨_, _, uniswapV2Pair_seg_4502_4504 (by rd_stack)
    (uniswapV2Pair_block_4495_taken (by rd_stack) hnonzero rd)⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount0DivZero
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw product : UInt256} {R : List UInt256} {k C : ℕ}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4495⟩ (product :: ⟨0⟩ :: R)
      mem aw rdata σ k C) (hov : R.length + 6 ≤ 1024) :
    RDinvalid fork uniswapV2PairBytecode g s0 := by
  exact uniswapV2Pair_block_4501 (uniswapV2Pair_block_4495_fallthrough (by rd_stack) rfl rd)

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount1DivSuccess
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw product totalSupply : UInt256}
    {R : List UInt256} {k C : ℕ}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4522⟩ (product :: totalSupply :: R)
      mem aw rdata σ k C)
    (hnonzero : totalSupply ≠ ⟨0⟩) (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4531⟩
      (UInt256.div product totalSupply :: R) mem aw rdata σ k' C' := by
  exact ⟨_, _, uniswapV2Pair_seg_4529_4531 (by rd_stack)
    (uniswapV2Pair_block_4522_taken (by rd_stack) hnonzero rd)⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount1DivZero
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw product : UInt256} {R : List UInt256} {k C : ℕ}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4522⟩ (product :: ⟨0⟩ :: R)
      mem aw rdata σ k C) (hov : R.length + 6 ≤ 1024) :
    RDinvalid fork uniswapV2PairBytecode g s0 := by
  exact uniswapV2Pair_block_4528 (uniswapV2Pair_block_4522_fallthrough (by rd_stack) rfl rd)

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount0Computed
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw product totalSupply feeOn liquidity balance0 balance1
      token0 token1 reserve0 reserve1 : UInt256} {R : List UInt256} {k C : ℕ}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4495⟩
      (product :: totalSupply :: totalSupply :: feeOn :: liquidity :: balance1 :: balance0 ::
        token1 :: token0 :: reserve1 :: reserve0 :: ⟨0⟩ :: ⟨0⟩ :: R) mem aw rdata σ k C)
    (hnonzero : totalSupply ≠ ⟨0⟩) (hov : R.length + 24 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4506⟩
      (totalSupply :: feeOn :: liquidity :: balance1 :: balance0 :: token1 :: token0 ::
        reserve1 :: reserve0 :: ⟨0⟩ :: UInt256.div product totalSupply :: R) mem aw rdata σ k' C' := by
  obtain ⟨_, _, rdDiv⟩ := uniswapBurnRuntimeAmount0DivSuccess rd hnonzero
    (by simp only [List.length_cons]; omega)
  exact ⟨_, _, uniswapV2Pair_seg_4504_4506 (by rd_stack) rdDiv⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeAmount1Computed
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw product totalSupply feeOn liquidity balance0 balance1
      token0 token1 reserve0 reserve1 amount0 : UInt256} {R : List UInt256} {k C : ℕ}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4522⟩
      (product :: totalSupply :: totalSupply :: feeOn :: liquidity :: balance1 :: balance0 ::
        token1 :: token0 :: reserve1 :: reserve0 :: ⟨0⟩ :: amount0 :: R) mem aw rdata σ k C)
    (hnonzero : totalSupply ≠ ⟨0⟩) (hov : R.length + 24 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4533⟩
      (totalSupply :: feeOn :: liquidity :: balance1 :: balance0 :: token1 :: token0 ::
        reserve1 :: reserve0 :: UInt256.div product totalSupply :: amount0 :: R) mem aw rdata σ k' C' := by
  obtain ⟨_, _, rdDiv⟩ := uniswapBurnRuntimeAmount1DivSuccess rd hnonzero
    (by simp only [List.length_cons]; omega)
  exact ⟨_, _, uniswapV2Pair_seg_4531_4533 (by rd_stack) rdDiv⟩

end UniswapV2Pair
