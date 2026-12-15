import Examples.UniswapV2Pair.Dispatch

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## Dispatcher reach lemmas for state-changing placeholder bodies -/

/-- Reach the `swap(uint256,uint256,address,bytes)` body entry through the optimized dispatcher. -/
theorem uniswapReachSwapBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨430⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x022c0d9f⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x02 0x2c 0x0d 0x9f ⟨0x022c0d9f⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2PairBlocks.uniswapV2Pair_block_249_taken (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_358_taken (by rd_stack) (by decide)⟩

/-- Reach the `mint(address)` body entry through the optimized dispatcher. -/
theorem uniswapReachMintBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x6a, 0x62, 0x78, 0x42]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1041⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x6a627842⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x6a 0x62 0x78 0x42 ⟨0x6a627842⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2PairBlocks.uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_151_taken (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_211_taken (by rd_stack) (by decide)⟩

/-- Reach the `burn(address)` body entry through the optimized dispatcher. -/
theorem uniswapReachBurnBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1163⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x89afcb44⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x89 0xaf 0xcb 0x44 ⟨0x89afcb44⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2PairBlocks.uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_151_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_163_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_174_taken (by rd_stack) (by decide)⟩

/-- Reach the `permit(address,address,uint256,uint256,uint8,bytes32,bytes32)` body entry through
    the optimized dispatcher. -/
theorem uniswapReachPermitBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xd5, 0x05, 0xac, 0xcf]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1340⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xd505accf⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xd5 0x05 0xac 0xcf ⟨0xd505accf⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2PairBlocks.uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_54_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_65_fallthrough (by rd_stack) (by decide)
    |> uniswapV2PairBlocks.uniswapV2Pair_block_76_taken (by rd_stack) (by decide)⟩

end UniswapV2Pair
