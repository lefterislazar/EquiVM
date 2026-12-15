import Reasoning.WordArithmetic
import Examples.UniswapV2Pair.Bytecode
import Examples.UniswapV2Pair.Selectors
import Examples.UniswapV2Pair.ErrorDynamicRuntime
import Examples.UniswapV2Pair.RuntimeBlocks_025

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeMathMulOverflow_dynamic
    {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {a b ret aw ptr : UInt256} {R : List UInt256} {mem : ByteArray}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork uniswapV2PairBytecode ee g s0 ⟨6780⟩ (b :: a :: ret :: R)
      mem aw rdata acc k C)
    (hover : UInt256.size ≤ a.toNat * b.toNat)
    (_hin : 96 ≤ mem.size) (_hlo : 96 ≤ ptr.toNat) (_hgap : ptr.toNat - mem.size < USize.size)
    (_hfit : ptr.toNat + 131 < UInt256.size) (_haw : aw.toNat * 32 < UInt256.size)
    (_hawLo : 96 ≤ aw.toNat * 32) (_hread64 : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g s0 := by
  open uniswapV2PairBlocks in
  have hb : b ≠ ⟨0⟩ := by
    intro hb
    subst b
    have hle0 : UInt256.size ≤ 0 := by simpa using hover
    norm_num [UInt256.size] at hle0
  have heq : UInt256.eq (UInt256.div (UInt256.mul a b) b) a = ⟨0⟩ :=
    uint256_mul_div_eq_zero_of_overflow hover
  have r1 := uniswapV2Pair_block_6780_fallthrough (x0 := b) (by rd_stack)
    (isZero_eq_zero_of_ne hb) h
  have r2 := uniswapV2Pair_block_6790_taken (by rd_stack) hb r1
  have r3 := uniswapV2Pair_block_6804 (by rd_stack) r2
  have r4 := uniswapV2Pair_block_6807_fallthrough (by rd_stack) (by rw [heq]; rfl) r3
  exact uniswapV2Pair_block_6812 (by rd_stack) r4

end UniswapV2Pair
