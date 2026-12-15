import Examples.UniswapV2Pair.BurnUpdatedBalanceRuntime
import Examples.UniswapV2Pair.StackRoutines
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnUpdatedBalance1Prepared
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw ptr supply fee liquidity balance1 balance0 newBalance0 token1 token0 : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd4754 : RD fork uniswapV2PairBytecode I g s0 ⟨4754⟩
      (newBalance0 :: supply :: fee :: liquidity :: balance1 :: balance0 :: token1 :: token0 :: R) mem aw rdata acc k C)
    (hin : 96 ≤ mem.size) (hgap : ptr.toNat - mem.size < USize.size) (hlo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hawLo : 96 ≤ aw.toNat * 32)
    (hfit : ptr.toNat + 67 < UInt256.size) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4815⟩
      (UInt256.land token1 solcAddrMask :: UInt256.land token1 solcAddrMask ::
        ptr :: ⟨36⟩ :: ptr :: ⟨32⟩ :: (ptr + ⟨36⟩) :: balanceOfSelectorWord ::
        UInt256.land token1 solcAddrMask ::
        supply :: fee :: liquidity :: balance1 :: newBalance0 :: token1 :: token0 :: R)
      (balanceDynamicCalldataMem mem ptr (UInt256.ofNat I.codeOwner.val))
      (balanceDynamicCalldataWords aw ptr) rdata acc k' C' := by
  obtain ⟨_, _, rd4776⟩ := RD.uniswapPairBalanceHeaderStored (site := .burn1) rd4754
    hin hgap hlo haw hawLo hfit hread (by simp only [List.length_cons]; omega)
  have r := uniswapV2Pair_seg_4776_4815 (by rd_stack) rd4776
  simp only [rd_block] at r
  rw [u256_sub_self, show (⟨0⟩ : UInt256) + UInt256.ofNat 36 = ⟨36⟩ by decide] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnUpdateEntry
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {acc : AccountMap} {mem rdata : ByteArray}
    {aw newBalance1 supply fee liquidity balance1 newBalance0 token1 token0 reserve1 reserve0 : UInt256}
    {R : List UInt256} {k C : Nat}
    (rd4872 : RD fork uniswapV2PairBytecode I g s0 ⟨4872⟩
      (newBalance1 :: supply :: fee :: liquidity :: balance1 :: newBalance0 :: token1 :: token0 :: reserve1 :: reserve0 :: R)
      mem aw rdata acc k C) (hov : R.length + 18 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨6959⟩
      (reserve1 :: reserve0 :: newBalance1 :: newBalance0 :: ⟨4885⟩ ::
        supply :: fee :: liquidity :: newBalance1 :: newBalance0 :: token1 :: token0 :: reserve1 :: reserve0 :: R)
      mem aw rdata acc k' C' := by
  have r := uniswapV2Pair_seg_4872_4885 (by rd_stack) rd4872
  simp only [rd_block] at r
  exact ⟨_, _, r⟩

end UniswapV2Pair
