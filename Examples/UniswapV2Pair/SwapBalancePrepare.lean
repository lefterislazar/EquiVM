import Examples.UniswapV2Pair.PairBalanceHeaderRuntime

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapBalance0Prepared
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw ptr token1 token0 scratch1 scratch0 reserve1 reserve0
      dataLen dataPtr toWord amount1Out amount0Out : UInt256} {R : List UInt256} {k C : Nat}
    (rd2091 : RD fork uniswapV2PairBytecode I g s0 ⟨2091⟩
      (token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata acc k C)
    (hin : 96 ≤ mem.size) (hgap : ptr.toNat - mem.size < USize.size) (hlo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hawLo : 96 ≤ aw.toNat * 32)
    (hfit : ptr.toNat + 67 < UInt256.size) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 24 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2149⟩
      (UInt256.land token0 solcAddrMask :: UInt256.land token0 solcAddrMask ::
        ptr :: ⟨36⟩ :: ptr :: ⟨32⟩ :: (ptr + ⟨36⟩) :: balanceOfSelectorWord :: UInt256.land token0 solcAddrMask ::
        token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R)
      (balanceDynamicCalldataMem mem ptr (UInt256.ofNat I.codeOwner.val))
      (balanceDynamicCalldataWords aw ptr) rdata acc k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have rd2092 := rd2091.jumpdest (by uniswap_decode) (by rd_stack)
  obtain ⟨_, _, rd2114⟩ := RD.uniswapPairBalanceHeaderStored (site := .swap0) rd2092
    hin hgap hlo haw hawLo hfit hread (by simp only [List.length_cons]; omega)
  have r := uniswapV2Pair_seg_2114_2149 (by rd_stack) rd2114
  simp only [rd_block] at r
  rw [hmask, u256_sub_self, show (⟨0⟩ : UInt256) + UInt256.ofNat 36 = ⟨36⟩ by decide] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapBalance1Prepared
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw ptr newBalance0 token1 token0 scratch1 scratch0 reserve1 reserve0
      dataLen dataPtr toWord amount1Out amount0Out : UInt256} {R : List UInt256} {k C : Nat}
    (rd2206 : RD fork uniswapV2PairBytecode I g s0 ⟨2206⟩
      (newBalance0 :: token1 :: token0 :: scratch1 :: scratch0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata acc k C)
    (hin : 96 ≤ mem.size) (hgap : ptr.toNat - mem.size < USize.size) (hlo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hawLo : 96 ≤ aw.toNat * 32)
    (hfit : ptr.toNat + 67 < UInt256.size) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 24 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2267⟩
      (UInt256.land token1 solcAddrMask :: UInt256.land token1 solcAddrMask ::
        ptr :: ⟨36⟩ :: ptr :: ⟨32⟩ :: (ptr + ⟨36⟩) :: balanceOfSelectorWord :: UInt256.land token1 solcAddrMask ::
        token1 :: token0 :: scratch1 :: newBalance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R)
      (balanceDynamicCalldataMem mem ptr (UInt256.ofNat I.codeOwner.val))
      (balanceDynamicCalldataWords aw ptr) rdata acc k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  obtain ⟨_, _, rd2228⟩ := RD.uniswapPairBalanceHeaderStored (site := .swap1) rd2206
    hin hgap hlo haw hawLo hfit hread (by simp only [List.length_cons]; omega)
  have r := uniswapV2Pair_seg_2228_2267 (by rd_stack) rd2228
  simp only [rd_block] at r
  rw [hmask, u256_sub_self, show (⟨0⟩ : UInt256) + UInt256.ofNat 36 = ⟨36⟩ by decide] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSwapBalancesExit
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw balance1 balance0 token1 token0 scratch1 reserve1 reserve0
      dataLen dataPtr toWord amount1Out amount0Out : UInt256} {R : List UInt256} {k C : Nat}
    (rd2324 : RD fork uniswapV2PairBytecode I g s0 ⟨2324⟩
      (balance1 :: token1 :: token0 :: scratch1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata acc k C)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨2331⟩
      (⟨0⟩ :: balance1 :: balance0 :: reserve1 :: reserve0 :: dataLen :: dataPtr ::
        toWord :: amount1Out :: amount0Out :: R) mem aw rdata acc k' C' := by
  exact ⟨_, _, uniswapV2Pair_seg_2324_2331 (by rd_stack) rd2324⟩

end UniswapV2Pair
