import Examples.UniswapV2Pair.SwapDecoderPrefix
import Examples.UniswapV2Pair.MemorySteps

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000


theorem swapRuntimePayloadGuard_ok {I : ExecutionEnv}
    (hsize : I.calldata.size < UInt256.size) (hsz : 4 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenMax : ¬ solcLegacyMaxU32 < swapDataSize I)
    (hpayload : 4 + swapDataOffset I + 32 + swapDataSize I ≤ I.calldata.size) :
    UInt256.gt (swapRuntimePayloadPtr I + UInt256.mul (swapRuntimeDataSizeWord I) ⟨1⟩)
      (swapRuntimeCalldataEnd I) = ⟨0⟩ ∧
    UInt256.gt (swapRuntimeDataSizeWord I) ⟨4294967296⟩ = ⟨0⟩ := by
  obtain ⟨hlen, hptr⟩ := swapRuntimeWords_eq hoffMax
  have hoff : swapDataOffset I ≤ 4294967296 := by simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hoffMax
  have hlenB : swapDataSize I ≤ 4294967296 := by simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hlenMax
  have hcap : 4 + 4294967296 + 32 + 4294967296 < UInt256.size := by decide
  have hmul : (UInt256.mul (swapRuntimeDataSizeWord I) ⟨1⟩).toNat = swapDataSize I := by
    rw [u256_mul_toNat, hlen, show (⟨1⟩ : UInt256).toNat = 1 by rfl, Nat.mul_one,
      Nat.mod_eq_of_lt (show (swapDataSizeWord I).toNat < UInt256.size from (swapDataSizeWord I).val.isLt)]
  have hsum : (swapRuntimePayloadPtr I + UInt256.mul (swapRuntimeDataSizeWord I) ⟨1⟩).toNat =
      4 + swapDataOffset I + 32 + swapDataSize I := by
    rw [uadd_toNat, hptr, hmul, Nat.mod_eq_of_lt (by omega)]
  have hend : swapRuntimeCalldataEnd I = UInt256.ofNat I.calldata.size :=
    uadd_word_usub_ofNat_word (n := I.calldata.size) (c := ⟨4⟩) hsz hsize
  refine ⟨ugt_zero ?_, ugt_zero ?_⟩
  · rw [hsum, hend, UInt256.toNat_ofNat_of_lt hsize]
    exact hpayload
  · rw [hlen]
    exact hlenB


set_option maxHeartbeats 1000000 in
theorem uniswapSwapDecodeRuntimeOk {s0 : State} {I : ExecutionEnv} {σ : AccountMap} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenMax : ¬ solcLegacyMaxU32 < swapDataSize I)
    (hpayload : 4 + swapDataOffset I + 32 + swapDataSize I ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g s0 ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨1475⟩
      [swapDataSizeWord I, swapRuntimePayloadPtr I, swapToMaskedWord I,
        swapAmount1OutWord I, swapAmount0OutWord I, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r525⟩ := uniswapSwapDecodeTo525 hsize hsz132 hoffMax hlenWord hreach
  obtain ⟨hgtPayload, hgtLen⟩ := swapRuntimePayloadGuard_ok hsize (by omega) hoffMax hlenMax hpayload
  have hcond : UInt256.isZero (UInt256.lor (UInt256.gt (swapRuntimeDataSizeWord I)
      (UInt256.ofNat 4294967296)) (UInt256.gt (swapRuntimePayloadPtr I +
        UInt256.mul (swapRuntimeDataSizeWord I) (UInt256.ofNat 1)) (swapRuntimeCalldataEnd I))) ≠
      UInt256.ofNat 0 := by
    rw [show UInt256.ofNat 1 = ⟨1⟩ from rfl, hgtPayload, show UInt256.ofNat 4294967296 = ⟨4294967296⟩ from rfl,
      hgtLen]
    decide
  have r559 := uniswapV2Pair_block_525_taken (by rd_stack) hcond r525
  have r1475 := uniswapV2Pair_block_559 (by rd_stack) r559
  simp only [rd_block] at r1475
  rw [show uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + swapDataOffsetWord I).toNat 32) =
      swapDataSizeWord I from (swapRuntimeWords_eq hoffMax).1, u256_land_comm (swapToWord I) solcAddrMask] at r1475
  exact ⟨_, _, r1475⟩

end UniswapV2Pair
