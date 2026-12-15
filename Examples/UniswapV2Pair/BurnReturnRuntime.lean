import Examples.UniswapV2Pair.PairDynamicReturnMemory
import Examples.UniswapV2Pair.Routines
import Reasoning.HeapMemory
import Examples.UniswapV2Pair.RuntimeBlocks_008

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapBurnReturnPair {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {amount1 amount0 aw ptr : UInt256} {R : List UInt256} {mem rdata : ByteArray} {k C : Nat}
    {acc : AccountMap}
    (rd : RD fork uniswapV2PairBytecode I g s0 ⟨1201⟩ (amount1 :: amount0 :: R) mem aw rdata acc k C)
    (hin : 96 ≤ mem.size) (hlo : 96 ≤ ptr.toNat) (hgap : ptr.toNat - mem.size < USize.size)
    (hfit : ptr.toNat + 95 < UInt256.size) (haw : aw.toNat * 32 < UInt256.size)
    (_hcover : ptr.toNat + 64 ≤ aw.toNat * 32) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork uniswapV2PairBytecode g s0 acc (amount0.toByteArray ++ amount1.toByteArray) := by
  have hload : memLoad (UInt256.ofNat 64) mem = ptr :=
    mloadWordValue_of_readWithPadding (by change 64 < _; omega) hread
  have hmLog : memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr amount0 amount1) = ptr :=
    (pairDynamicMem_mload64 aw ptr amount0 amount1 hin hlo hgap hfit haw hread).1
  have r := uniswapV2Pair_block_1201 (by rd_stack) rd
  rw [hload] at r
  have r' : RDret fork uniswapV2PairBytecode g s0 acc
      ((pairDynamicMem mem ptr amount0 amount1).readWithPadding
        (memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr amount0 amount1)).toNat
        ((UInt256.sub ptr (memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr amount0 amount1))) +
          UInt256.ofNat 64).toNat) := r
  rw [hmLog, u256_sub_self, show ((⟨0⟩ : UInt256) + UInt256.ofNat 64).toNat = 64 by decide,
    pairDynamicMem_read_ptr ptr amount0 amount1 hgap (by omega)] at r'
  exact r'

end UniswapV2Pair
