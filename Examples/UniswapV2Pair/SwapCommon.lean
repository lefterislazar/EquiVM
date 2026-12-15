import Examples.UniswapV2Pair.SwapDecoderPrefix

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
namespace UniswapV2Pair
open uniswapV2PairBlocks

theorem uniswapSwapX_shortHead {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 132)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  have hlt :
      UInt256.lt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨128⟩ = ⟨1⟩ := by
    apply ult_one
    rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide,
      usub_ofNat_word_toNat (c := (⟨4⟩ : UInt256)) (by simpa using! hsz4) hsize,
      show (⟨4⟩ : UInt256).toNat = 4 from by decide]
    omega
  exact RD.solcExternalStaticArgsShortReverts
    (code := uniswapV2PairBytecode) (entry := ⟨430⟩) (ret := ⟨570⟩)
    (decoded := ⟨452⟩) (need := ⟨128⟩)
    hreach
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) hlt

theorem uniswapSwapX_offsetHuge {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hoff : solcLegacyMaxU32 < swapDataOffset I)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd452⟩ := uniswapSwapDecodeTo452 hsize hsz132 hreach
  have hgt : UInt256.gt (swapDataOffsetWord I) (UInt256.ofNat 4294967296) = ⟨1⟩ :=
    ugt_one (by simpa [solcLegacyMaxU32] using! hoff)
  have r503 := uniswapV2Pair_block_452_fallthrough (by rd_stack) (by erw [hgt]; decide) rd452
  exact uniswapV2Pair_block_503 (by rd_stack) r503

theorem uniswapSwapX_lengthShort {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenShort : I.calldata.size < 4 + swapDataOffset I + 32)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd452⟩ := uniswapSwapDecodeTo452 hsize hsz132 hreach
  have hoffLe : swapDataOffset I ≤ 4294967296 := by
    simpa [solcLegacyMaxU32] using! Nat.le_of_not_gt hoffMax
  have hoffPass :
      UInt256.gt (swapDataOffsetWord I) (UInt256.ofNat 4294967296) = ⟨0⟩ := ugt_zero hoffLe
  have hgtLen :
      UInt256.gt ((⟨4⟩ + swapDataOffsetWord I) + UInt256.ofNat 32) (swapRuntimeCalldataEnd I) =
        ⟨1⟩ := by
    apply ugt_one
    have hcap : 4 + 4294967296 + 32 < UInt256.size := by decide
    rw [swapRuntimeCalldataEnd_eq hsize (by omega), ulit_toNat' I.calldata.size hsize,
      uadd_toNat, swapDataOffset_add4_toNat hoffMax,
      show (UInt256.ofNat 32).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega)]
    exact hlenShort
  have r507 := uniswapV2Pair_block_452_taken (by rd_stack) (by erw [hoffPass]; decide) rd452
  have r521 := uniswapV2Pair_block_507_fallthrough (by rd_stack) (by erw [hgtLen]; decide) r507
  exact uniswapV2Pair_block_521 (by rd_stack) r521

theorem uniswapSwapX_lengthHuge {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenHuge : solcLegacyMaxU32 < swapDataSize I)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r525⟩ := uniswapSwapDecodeTo525 hsize hsz132 hoffMax hlenWord hreach
  have hgtHuge :
      UInt256.gt (swapRuntimeDataSizeWord I) (UInt256.ofNat 4294967296) = ⟨1⟩ := by
    rw [(swapRuntimeWords_eq hoffMax).1]
    exact ugt_one (by simpa [solcLegacyMaxU32] using! hlenHuge)
  have hcond : UInt256.isZero (UInt256.lor (UInt256.gt (swapRuntimeDataSizeWord I)
      (UInt256.ofNat 4294967296)) (UInt256.gt (swapRuntimePayloadPtr I +
        UInt256.mul (swapRuntimeDataSizeWord I) (UInt256.ofNat 1)) (swapRuntimeCalldataEnd I))) =
      UInt256.ofNat 0 := by
    rw [hgtHuge]; exact isZero_eq_zero_of_ne (u256_lor_one_ne_zero' _)
  have r555 := uniswapV2Pair_block_525_fallthrough (by rd_stack) hcond r525
  exact uniswapV2Pair_block_555 (by rd_stack) r555

theorem uniswapSwapX_payloadShort {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenMax : ¬ solcLegacyMaxU32 < swapDataSize I)
    (hpayload : (((I.calldata.toList.drop 4).drop (swapDataOffset I + 32)).take
      (swapDataSize I)).length ≠ swapDataSize I)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r525⟩ := uniswapSwapDecodeTo525 hsize hsz132 hoffMax hlenWord hreach
  have hgtPayload :
      UInt256.gt (swapRuntimePayloadPtr I + UInt256.mul (swapRuntimeDataSizeWord I) ⟨1⟩)
        (swapRuntimeCalldataEnd I) = ⟨1⟩ := by
    apply ugt_one
    rw [swapRuntimePayloadEnd_toNat hoffMax hlenMax, swapRuntimeCalldataEnd_eq hsize (by omega),
      ulit_toNat' I.calldata.size hsize]
    exact swapPayloadShort_lt (I := I) hpayload
  have hcond : UInt256.isZero (UInt256.lor (UInt256.gt (swapRuntimeDataSizeWord I)
      (UInt256.ofNat 4294967296)) (UInt256.gt (swapRuntimePayloadPtr I +
        UInt256.mul (swapRuntimeDataSizeWord I) (UInt256.ofNat 1)) (swapRuntimeCalldataEnd I))) =
      UInt256.ofNat 0 := by
    rw [show UInt256.ofNat 1 = ⟨1⟩ from rfl, hgtPayload]
    exact isZero_eq_zero_of_ne (u256_lor_one_right_ne_zero _)
  have r555 := uniswapV2Pair_block_525_fallthrough (by rd_stack) hcond r525
  exact uniswapV2Pair_block_555 (by rd_stack) r555

theorem uniswapSwapBodyCoreDecodeFailed_headShort
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 132)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hdec := uniswapDecode_swap_none_head_short (I := I) hsz4 hshort
  exact (uniswapSwapX_shortHead (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

theorem uniswapSwapBodyDecodeFailed_headShort
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩)
    (hshort : I.calldata.size < 132)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ rfl hsel
  exact uniswapSwapBodyCoreDecodeFailed_headShort hcode hsize hsz4 hshort hdispatch
    (uniswapReachSwapBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

theorem uniswapSwapBodyCoreDecodeFailed_offsetHuge
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz132 : 132 ≤ I.calldata.size) (hoff : solcLegacyMaxU32 < swapDataOffset I)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hdec := uniswapDecode_swap_none_offset_huge (I := I) hsz132 hoff
  exact (uniswapSwapX_offsetHuge (g := Sat256.ofUInt256 g)
      hsize hsz132 hoff hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

theorem uniswapSwapBodyDecodeFailed_offsetHuge
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩)
    (hsz132 : 132 ≤ I.calldata.size) (hoff : solcLegacyMaxU32 < swapDataOffset I)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ rfl hsel
  exact uniswapSwapBodyCoreDecodeFailed_offsetHuge hcode hsize hsz132 hoff hdispatch
    (uniswapReachSwapBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

theorem uniswapSwapBodyCoreDecodeFailed_lengthShort
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenShort : I.calldata.size < 4 + swapDataOffset I + 32)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hdec := uniswapDecode_swap_none_length_short (I := I) hsz132 hoffMax hlenShort
  exact (uniswapSwapX_lengthShort (g := Sat256.ofUInt256 g)
      hsize hsz132 hoffMax hlenShort hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

theorem uniswapSwapBodyDecodeFailed_lengthShort
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩)
    (hsz132 : 132 ≤ I.calldata.size) (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenShort : I.calldata.size < 4 + swapDataOffset I + 32)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ rfl hsel
  exact uniswapSwapBodyCoreDecodeFailed_lengthShort hcode hsize hsz132 hoffMax hlenShort
    hdispatch
    (uniswapReachSwapBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

theorem uniswapSwapBodyCoreDecodeFailed_lengthHuge
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenHuge : solcLegacyMaxU32 < swapDataSize I)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hdec := uniswapDecode_swap_none_length_huge (I := I) hsz132 hoffMax hlenWord hlenHuge
  exact (uniswapSwapX_lengthHuge (g := Sat256.ofUInt256 g)
      hsize hsz132 hoffMax hlenWord hlenHuge hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

theorem uniswapSwapBodyDecodeFailed_lengthHuge
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩)
    (hsz132 : 132 ≤ I.calldata.size) (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenHuge : solcLegacyMaxU32 < swapDataSize I)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ rfl hsel
  exact uniswapSwapBodyCoreDecodeFailed_lengthHuge hcode hsize hsz132 hoffMax hlenWord
    hlenHuge hdispatch
    (uniswapReachSwapBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

theorem uniswapSwapBodyCoreDecodeFailed_payloadShort
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz132 : 132 ≤ I.calldata.size)
    (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenMax : ¬ solcLegacyMaxU32 < swapDataSize I)
    (hpayload : (((I.calldata.toList.drop 4).drop (swapDataOffset I + 32)).take
      (swapDataSize I)).length ≠ swapDataSize I)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨430⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hdec := uniswapDecode_swap_none_payload_short (I := I) hsz132 hoffMax hlenWord
    hlenMax hpayload
  exact (uniswapSwapX_payloadShort (g := Sat256.ofUInt256 g)
      hsize hsz132 hoffMax hlenWord hlenMax hpayload hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

theorem uniswapSwapBodyDecodeFailed_payloadShort
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩)
    (hsz132 : 132 ≤ I.calldata.size) (hoffMax : ¬ solcLegacyMaxU32 < swapDataOffset I)
    (hlenWord : 4 + swapDataOffset I + 32 ≤ I.calldata.size)
    (hlenMax : ¬ solcLegacyMaxU32 < swapDataSize I)
    (hpayload : (((I.calldata.toList.drop 4).drop (swapDataOffset I + 32)).take
      (swapDataSize I)).length ≠ swapDataSize I)
    (hdispatch : dispatchMsg contract I.calldata = some swapTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ rfl hsel
  exact uniswapSwapBodyCoreDecodeFailed_payloadShort hcode hsize hsz132 hoffMax hlenWord
    hlenMax hpayload hdispatch
    (uniswapReachSwapBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

end UniswapV2Pair
