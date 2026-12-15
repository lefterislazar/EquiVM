import Examples.UniswapV2Pair.SyncDynamicCore
import Examples.UniswapV2Pair.Dup16Routines
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach


namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnEmitEvent {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {supply fee liquidity balance1 balance0 token1 token0 reserve1 reserve0 amount1 amount0 toWord ret : UInt256}
    {aw ptr : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {σ : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨4933⟩
      (supply :: fee :: liquidity :: balance1 :: balance0 :: token1 :: token0 :: reserve1 :: reserve0 ::
        amount1 :: amount0 :: toWord :: ret :: R) mem aw rdata σ k C)
    (hin : 96 ≤ mem.size) (hlo : 96 ≤ ptr.toNat) (hgap : ptr.toNat - mem.size < USize.size)
    (hfit : ptr.toNat + 95 < UInt256.size) (haw : aw.toNat * 32 < UInt256.size)
    (hcover : ptr.toNat + 64 ≤ aw.toNat * 32) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hperm : I.perm = true) (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨5006⟩
      (supply :: fee :: liquidity :: balance1 :: balance0 :: token1 :: token0 :: reserve1 :: reserve0 ::
        amount1 :: amount0 :: toWord :: ret :: R)
      (pairDynamicMem mem ptr amount0 amount1) aw rdata σ k' C' := by
  have h64 : (⟨64⟩ : UInt256).toNat + 32 ≤ aw.toNat * 32 := by change 64 + 32 ≤ _; omega
  have hw64 := UInt256_M_same_of_cover aw ⟨64⟩ haw h64
  change memoryWordActiveWords aw ⟨64⟩ = aw at hw64
  have hm64 : memoryWordLoad mem ⟨64⟩ = ptr := mloadWordValue_of_readWithPadding
    (by change 64 < _; omega) hread
  have hw0 := UInt256_M_same_of_cover aw ptr haw (by omega)
  change memoryWordActiveWords aw ptr = aw at hw0
  have h32 : (ptr + ⟨32⟩).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  have hw1 := UInt256_M_same_of_cover aw (ptr + ⟨32⟩) haw (by rw [h32]; omega)
  change memoryWordActiveWords aw (ptr + ⟨32⟩) = aw at hw1
  have hmLog := (pairDynamicMem_mload64 aw ptr amount0 amount1 hin hlo hgap hfit haw hread).1
  have hwLog := UInt256_M_same_of_cover_len aw ptr 64 hcover
  have hload : memLoad (UInt256.ofNat 64) mem = ptr := hm64
  have r := uniswapV2Pair_seg_4933_5006 (by rd_stack) hperm rd
  simp only [rd_block] at r
  rw [hload] at r
  have r' : RD fork uniswapV2PairBytecode I g s0 (UInt256.ofNat 5006)
      (supply :: fee :: liquidity :: balance1 :: balance0 :: token1 :: token0 :: reserve1 :: reserve0 ::
        amount1 :: amount0 :: toWord :: ret :: R)
      (pairDynamicMem mem ptr amount0 amount1)
      (M (M (M (M (M aw (UInt256.ofNat 64) ⟨32⟩) ptr ⟨32⟩) (ptr + UInt256.ofNat 32) ⟨32⟩)
        (UInt256.ofNat 64) ⟨32⟩)
        (memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr amount0 amount1))
        (UInt256.ofNat 64 + UInt256.sub ptr
          (memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr amount0 amount1)))) rdata σ _ _ := r
  rw [show memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr amount0 amount1) = ptr from hmLog,
    show M aw (UInt256.ofNat 64) ⟨32⟩ = aw from hw64,
    show M aw ptr ⟨32⟩ = aw from hw0,
    show M aw (ptr + UInt256.ofNat 32) ⟨32⟩ = aw from hw1,
    show M aw (UInt256.ofNat 64) ⟨32⟩ = aw from hw64, u256_sub_self,
    show M aw ptr (UInt256.ofNat 64 + ⟨0⟩) = aw from hwLog] at r'
  exact ⟨_, _, r'⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnUnlockAndJump {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {supply fee liquidity balance1 balance0 token1 token0 reserve1 reserve0 amount1 amount0 toWord ret : UInt256}
    {aw : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {σ : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨5006⟩
      (supply :: fee :: liquidity :: balance1 :: balance0 :: token1 :: token0 :: reserve1 :: reserve0 ::
        amount1 :: amount0 :: toWord :: ret :: R) mem aw rdata σ k C)
    (hperm : I.perm = true) (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ret (amount1 :: amount0 :: R) mem aw rdata
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨1⟩) k' C' := by
  exact uniswapV2Pair_seg_5006_5027 (by rd_stack) hperm hret rd

end UniswapV2Pair
