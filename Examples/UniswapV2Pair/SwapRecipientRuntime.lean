import Examples.UniswapV2Pair.SwapReserveGuardRuntime

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapSwapRuntimeTokensLoaded
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw reserve1 reserve0 dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd1735 : RD fork uniswapV2PairBytecode I g s0 ⟨1735⟩
      (reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
      mem aw rdata σ k C)
    (hov : R.length + 15 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨1765⟩
      (UInt256.land toWord solcAddrMask :: UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ I) ::
        UInt256.land solcAddrMask (solcSlotWordAt ⟨6⟩ σ I) :: ⟨0⟩ :: ⟨0⟩ ::
        reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
      mem aw rdata σ k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_1735_1765 (by rd_stack) rd1735
  simp only [rd_block, hmask] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapSwapRecipientGuardRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {token1 token0 reserve1 reserve0 dataLen dataPtr toWord amount1Out amount0Out : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd1765 : RD fork uniswapV2PairBytecode I g s0 ⟨1765⟩
      (UInt256.land toWord solcAddrMask :: token1 :: token0 :: ⟨0⟩ :: ⟨0⟩ ::
        reserve1 :: reserve0 :: dataLen :: dataPtr :: toWord :: amount1Out :: amount0Out :: R)
      mem (UInt256.ofNat 3) rdata σ k C)
    (hclean1 : UInt256.land token1 solcAddrMask = token1)
    (_hmem : mem.size = 96) (_hread : mem.readWithPadding 64 32 = (⟨128⟩ : UInt256).toByteArray)
    (hov : R.length + 17 ≤ 1024) :
    (¬ (UInt256.land toWord solcAddrMask ≠ token0 ∧ UInt256.land toWord solcAddrMask ≠ token1)) ∧
      RDrev fork uniswapV2PairBytecode g s0 ∨
    (UInt256.land toWord solcAddrMask ≠ token0 ∧ UInt256.land toWord solcAddrMask ≠ token1) ∧ ∃ k' C',
      RD fork uniswapV2PairBytecode I g s0 ⟨1870⟩
        (token1 :: token0 :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
          toWord :: amount1Out :: amount0Out :: R) mem (UInt256.ofNat 3) rdata σ k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  by_cases heq0 : UInt256.land toWord solcAddrMask = token0
  · have r1797 := uniswapV2Pair_seg_1765_1774_taken (by rd_stack)
      (by rw [heq0, u256_eq_refl]; decide) rd1765
    have r1802 := uniswapV2Pair_block_1797_fallthrough (by rd_stack)
      (by rw [heq0, u256_eq_refl]; rfl) r1797
    exact Or.inl ⟨fun h => h.1 heq0, uniswapV2Pair_block_1802 (by rd_stack) r1802⟩
  · have r1774 := uniswapV2Pair_seg_1765_1774_fallthrough (by rd_stack)
      (by rw [u256_eq_of_ne (Ne.symm heq0)]; rfl) rd1765
    have r1797 := uniswapV2Pair_block_1774 (by rd_stack) r1774
    simp only [rd_block] at r1797
    rw [hmask, u256_land_comm solcAddrMask token1, hclean1, u256_land_comm solcAddrMask toWord] at r1797
    by_cases heq1 : UInt256.land toWord solcAddrMask = token1
    · rw [heq1, u256_eq_refl] at r1797
      have r1802 := uniswapV2Pair_block_1797_fallthrough (by rd_stack) (by rfl) r1797
      exact Or.inl ⟨fun h => h.2 heq1, uniswapV2Pair_block_1802 (by rd_stack) r1802⟩
    · rw [u256_eq_of_ne heq1] at r1797
      have r1870 := uniswapV2Pair_block_1797_taken (by rd_stack) (by decide) r1797
      exact Or.inr ⟨⟨heq0, heq1⟩, _, _, r1870⟩

end UniswapV2Pair
