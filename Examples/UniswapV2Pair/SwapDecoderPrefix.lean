import Examples.UniswapV2Pair.SwapABI
import Examples.UniswapV2Pair.RuntimeBlocks_005

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

abbrev swapRuntimeDataSizeWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata ((⟨4⟩ : UInt256) + swapDataOffsetWord I).toNat
abbrev swapRuntimePayloadPtr (I : ExecutionEnv) : UInt256 :=
  ⟨32⟩ + ((⟨4⟩ : UInt256) + swapDataOffsetWord I)
abbrev swapRuntimeCalldataEnd (I : ExecutionEnv) : UInt256 :=
  ⟨4⟩ + UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩
theorem swapDataOffset_add4_toNat {I : ExecutionEnv}
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I) :
    ((⟨4⟩ : UInt256) + swapDataOffsetWord I).toNat = 4 + swapDataOffset I := by
  have hoff : swapDataOffset I ≤ 4294967296 := by
    simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hoffMax
  have hcap : 4 + 4294967296 < UInt256.size := by decide
  rw [uadd_toNat, show (⟨4⟩ : UInt256).toNat = 4 by rfl,
    Nat.mod_eq_of_lt (by change 4 + swapDataOffset I < UInt256.size; omega)]

theorem swapRuntimeWords_eq {I : ExecutionEnv}
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I) :
    swapRuntimeDataSizeWord I = swapDataSizeWord I ∧
    (swapRuntimePayloadPtr I).toNat = 4 + swapDataOffset I + 32 := by
  have hoff : swapDataOffset I ≤ 4294967296 := by simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hoffMax
  have hcap : 4 + 4294967296 + 32 < UInt256.size := by decide
  have h4 := swapDataOffset_add4_toNat hoffMax
  refine ⟨?_, ?_⟩
  · unfold swapRuntimeDataSizeWord swapDataSizeWord
    rw [h4]
  · unfold swapRuntimePayloadPtr
    rw [uadd_toNat, show (⟨32⟩ : UInt256).toNat = 32 by rfl, h4, Nat.mod_eq_of_lt (by omega)]
    omega

theorem swapRuntimeCalldataEnd_eq {I : ExecutionEnv}
    (hsize : I.calldata.size < UInt256.size) (hsz : 4 ≤ I.calldata.size) :
    swapRuntimeCalldataEnd I = UInt256.ofNat I.calldata.size :=
  uadd_word_usub_ofNat_word (n := I.calldata.size) (c := ⟨4⟩) hsz hsize

theorem swapRuntimePayloadEnd_toNat {I : ExecutionEnv}
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenMax : ¬ solcLegacyMaxU32 < swapDataSize I) :
    (swapRuntimePayloadPtr I + UInt256.mul (swapRuntimeDataSizeWord I) ⟨1⟩).toNat =
      4 + swapDataOffset I + 32 + swapDataSize I := by
  obtain ⟨hlen, hptr⟩ := swapRuntimeWords_eq hoffMax
  have hoff : swapDataOffset I ≤ 4294967296 := by simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hoffMax
  have hlenB : swapDataSize I ≤ 4294967296 := by simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hlenMax
  have hcap : 4 + 4294967296 + 32 + 4294967296 < UInt256.size := by decide
  have hmul : (UInt256.mul (swapRuntimeDataSizeWord I) ⟨1⟩).toNat = swapDataSize I := by
    rw [u256_mul_toNat, hlen, show (⟨1⟩ : UInt256).toNat = 1 by rfl, Nat.mul_one,
      Nat.mod_eq_of_lt (show (swapDataSizeWord I).toNat < UInt256.size from (swapDataSizeWord I).val.isLt)]
  rw [uadd_toNat, hptr, hmul, Nat.mod_eq_of_lt (by omega)]

/-- The decoder of `swap` after the head-length check (`RD.solcExternalStaticArgsLenOk`). -/
theorem uniswapSwapDecodeTo452 {s0 : State} {I : ExecutionEnv} {σ : AccountMap} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g s0 ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨452⟩
      [UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩, ⟨4⟩, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' :=
  RD.solcExternalStaticArgsLenOk
    (code := uniswapV2PairBytecode) (entry := ⟨430⟩) (ret := ⟨570⟩)
    (decoded := ⟨452⟩) (need := ⟨128⟩)
    hreach
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by jump_dest) (solcDecodeLenCheckOkUnsigned (by simpa using! hsz132) hsize)

/-- The decoder of `swap` up to the payload guard block at pc 525: the head-length check, the four
head words, the offset bound (block 452) and the length-word bound (block 507). -/
theorem uniswapSwapDecodeTo525 {s0 : State} {I : ExecutionEnv} {σ : AccountMap} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g s0 ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 (UInt256.ofNat 525)
      [⟨4⟩ + swapDataOffsetWord I, ⟨4⟩ + UInt256.ofNat 128, ⟨4⟩, swapRuntimeCalldataEnd I,
        UInt256.land (swapToWord I) solcAddrMask, swapAmount1OutWord I, swapAmount0OutWord I,
        ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, rd452⟩ := uniswapSwapDecodeTo452 hsize hsz132 hreach
  have hoffLe : swapDataOffset I ≤ 4294967296 := by
    simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hoffMax
  have hoffPass :
      UInt256.gt (swapDataOffsetWord I) (UInt256.ofNat 4294967296) = ⟨0⟩ := ugt_zero hoffLe
  have hgtLen :
      UInt256.gt ((⟨4⟩ + swapDataOffsetWord I) + UInt256.ofNat 32) (swapRuntimeCalldataEnd I) =
        ⟨0⟩ := by
    apply ugt_zero
    have hcap : 4 + 4294967296 + 32 < UInt256.size := by decide
    rw [uadd_toNat, swapDataOffset_add4_toNat hoffMax,
      show (UInt256.ofNat 32).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega),
      swapRuntimeCalldataEnd_eq hsize (by omega), ulit_toNat' I.calldata.size hsize]
    exact hlenWord
  have r507 := uniswapV2Pair_block_452_taken (by rd_stack)
    (by erw [hoffPass]; decide) rd452
  have r525 := uniswapV2Pair_block_507_taken (by rd_stack)
    (by erw [hgtLen]; decide) r507
  exact ⟨_, _, r525⟩

end UniswapV2Pair
