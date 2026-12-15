import Examples.UniswapV2Pair.MintRuntimeAfterFee
import Examples.UniswapV2Pair.ErrorStringCopyRoutines

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

set_option maxHeartbeats 5000000 in
theorem uniswapMintRuntimeLiquidityZeroReverts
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
    (hliqZero : liquidity = ⟨0⟩)
    (_hmem : mem.size = 164)
    (_hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      s0 := by
  have rd3850 := uniswapV2PairBlocks.uniswapV2Pair_block_3841_fallthrough (by rd_stack)
    (by rw [hliqZero]; decide) rd3841
  exact uniswapV2PairBlocks.uniswapV2Pair_block_3850 (by rd_stack) rd3850

end UniswapV2Pair
