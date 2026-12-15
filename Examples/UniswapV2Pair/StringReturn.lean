import Examples.UniswapV2Pair.Dispatch
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## Shared dynamic string getter facts -/

theorem uniswapBytesLiteralBodyReturns (evm : EVM.State) (locals : Store) (bytes : ByteArray)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals (nonpayable ++ [ .return [(.bytesLit bytes)] ])
      (.returned { contract := contract, locals := locals } evm (some [(.bytes bytes)])) := by
  simpa [nonpayable] using
    nonpayableBytesLiteralBodyReturns (cfg := config) (contract := contract) evm locals bytes h

theorem uniswapDecode_name {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (nameTransition.params.map Param.name)
      (transitionSignature nameTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem uniswapDecode_symbol {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (symbolTransition.params.map Param.name)
      (transitionSignature symbolTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- Reach the `name()` body entry through the optimized dispatcher. -/
theorem uniswapReachNameBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x06, 0xfd, 0xde, 0x03]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨572⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x06fdde03⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x06 0xfd 0xde 0x03 ⟨0x06fdde03⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2PairBlocks.uniswapV2Pair_block_249_taken (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_358_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_370_taken (by rd_stack) (by decide)⟩

/-- Reach the `symbol()` body entry through the optimized dispatcher. -/
theorem uniswapReachSymbolBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x95, 0xd8, 0x9b, 0x41]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1226⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x95d89b41⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x95 0xd8 0x9b 0x41 ⟨0x95d89b41⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2PairBlocks.uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_151_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_163_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_174_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_185_taken (by rd_stack) (by decide)⟩

end UniswapV2Pair
