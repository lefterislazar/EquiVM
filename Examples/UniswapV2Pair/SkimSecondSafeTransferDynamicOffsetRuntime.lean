import Examples.UniswapV2Pair.SkimSecondSafeTransferDynamicOffsetMemory
import Examples.UniswapV2Pair.SafeTransferDynamicCallRuntime

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

theorem skimSecondSafeTransferDynamicWordsCall2_cover_callPtr68 (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    (skimSecondSafeTransferDynamicCallPtr out).toNat + 68 ≤
      (skimSecondSafeTransferDynamicWordsCall2 out).toNat * 32 := by
  have hcover := UInt256_ofNat_M_covers
    (skimSecondSafeTransferDynamicWordsCall1 out)
    (skimSecondSafeTransferDynamicBasePtr out + ⟨228⟩)
    (skimSecondSafeTransferDynamicWordsCall1_mul32_lt out houtSize)
    (by
      simpa using!
        skimSecondSafeTransferDynamicBasePtr_window_lt out 228 32
          houtSize (by norm_num) (by norm_num))
  unfold skimSecondSafeTransferDynamicWordsCall2 at hcover
  have hcall := skimSecondSafeTransferDynamicCallPtr_toNat out houtSize
  have h228 :
      (skimSecondSafeTransferDynamicBasePtr out + (⟨228⟩ : UInt256)).toNat =
        (skimSecondSafeTransferDynamicBasePtr out).toNat + 228 := by
    simpa using!
      skimSecondSafeTransferDynamicBasePtr_add_toNat out 228 houtSize (by norm_num)
  rw [h228] at hcover
  have htarget :
      (skimSecondSafeTransferDynamicCallPtr out).toNat + 68 ≤
        (UInt256.ofNat
          (MachineState.M (skimSecondSafeTransferDynamicWordsCall1 out).toNat
            ((skimSecondSafeTransferDynamicBasePtr out).toNat + 228) 32)).toNat * 32 := by
    rw [hcall]
    omega
  simpa [skimSecondSafeTransferDynamicWordsCall2, h228] using htarget

theorem skimSecondSafeTransferDynamicCallMem0_size_ge_base_add196
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out1 out2 : ByteArray}
    (value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    (skimSecondSafeTransferDynamicBasePtr out1).toNat + 196 ≤
      (skimSecondSafeTransferDynamicCallMem0 self o toWord prevValue out1 out2 value).size := by
  unfold skimSecondSafeTransferDynamicCallMem0
  rw [skimSecondSafeTransferDynamicCallPtr_toNat out1 hout1Size]
  exact toByteArray_write_size_ge_off_add32
    (skimSecondSafeTransferDynamicPatchedSelectorWord self o toWord prevValue out1 out2 value)
    (skimSecondSafeTransferDynamicMem7 self o toWord prevValue out1 out2 value)
    ((skimSecondSafeTransferDynamicBasePtr out1).toNat + 164)
    (by
      have hmem7 :=
        skimSecondSafeTransferDynamicMem7_size_ge_base_add164 self toWord prevValue value
          ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
      exact lt_usize _ (by omega))

theorem skimSecondSafeTransferDynamicCallMem1_size_ge_base_add228
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out1 out2 : ByteArray}
    (value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    (skimSecondSafeTransferDynamicBasePtr out1).toNat + 228 ≤
      (skimSecondSafeTransferDynamicCallMem1 self o toWord prevValue out1 out2 value).size := by
  unfold skimSecondSafeTransferDynamicCallMem1
  rw [skimSecondSafeTransferDynamicRetPtr_toNat out1 hout1Size]
  exact toByteArray_write_size_ge_off_add32
    (skimSecondSafeTransferDynamicCopyWord1 self o toWord prevValue out1 out2 value)
    (skimSecondSafeTransferDynamicCallMem0 self o toWord prevValue out1 out2 value)
    ((skimSecondSafeTransferDynamicBasePtr out1).toNat + 196)
    (by
      have hmem0 :=
        skimSecondSafeTransferDynamicCallMem0_size_ge_base_add196 self toWord prevValue value
          ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
      exact lt_usize _ (by omega))

theorem skimSecondSafeTransferDynamicCallMem2_read64
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out1 out2 : ByteArray}
    (value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    ((skimSecondSafeTransferDynamicCallMem2 self o toWord prevValue out1 out2 value)
        |>.readWithPadding 64 32) =
      UInt256.toByteArray (skimSecondSafeTransferDynamicCallPtr out1) := by
  unfold skimSecondSafeTransferDynamicCallMem2
  rw [write32_read_below _ _ (skimSecondSafeTransferDynamicBasePtr out1 + ⟨228⟩).toNat
      64 (by rw [toByteArray_size])]
  · unfold skimSecondSafeTransferDynamicCallMem1
    rw [write32_read_below _ _ (skimSecondSafeTransferDynamicRetPtr out1).toNat
        64 (by rw [toByteArray_size])]
    · unfold skimSecondSafeTransferDynamicCallMem0
      rw [write32_read_below _ _ (skimSecondSafeTransferDynamicCallPtr out1).toNat
          64 (by rw [toByteArray_size])]
      · exact skimSecondSafeTransferDynamicMem7_read64 self toWord prevValue value
          ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
      · rw [skimSecondSafeTransferDynamicCallPtr_toNat out1 hout1Size]
        exact skimSecondSafeTransferDynamicMem7_size_ge_base_add164 self toWord
          prevValue value ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
      · rw [skimSecondSafeTransferDynamicCallPtr_toNat out1 hout1Size]
        have hptr := skimSecondSafeTransferDynamicBasePtr_toNat_ge out1 hout1Size
        omega
    · rw [skimSecondSafeTransferDynamicRetPtr_toNat out1 hout1Size]
      exact skimSecondSafeTransferDynamicCallMem0_size_ge_base_add196 self toWord
        prevValue value ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
    · rw [skimSecondSafeTransferDynamicRetPtr_toNat out1 hout1Size]
      have hptr := skimSecondSafeTransferDynamicBasePtr_toNat_ge out1 hout1Size
      omega
  · have h228 :
        (skimSecondSafeTransferDynamicBasePtr out1 + (⟨228⟩ : UInt256)).toNat =
          (skimSecondSafeTransferDynamicBasePtr out1).toNat + 228 := by
      simpa using! skimSecondSafeTransferDynamicBasePtr_add_toNat out1 228 hout1Size
        (by norm_num)
    rw [h228]
    exact skimSecondSafeTransferDynamicCallMem1_size_ge_base_add228 self toWord
      prevValue value ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
  · have h228 :
        (skimSecondSafeTransferDynamicBasePtr out1 + (⟨228⟩ : UInt256)).toNat =
          (skimSecondSafeTransferDynamicBasePtr out1).toNat + 228 := by
      simpa using! skimSecondSafeTransferDynamicBasePtr_add_toNat out1 228 hout1Size
        (by norm_num)
    rw [h228]
    have hptr := skimSecondSafeTransferDynamicBasePtr_toNat_ge out1 hout1Size
    omega

theorem skimSecondSafeTransferDynamicCallMem2_mload64
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out1 out2 : ByteArray}
    (value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (skimSecondSafeTransferDynamicCallMem2 self o toWord prevValue out1 out2 value).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondSafeTransferDynamicCallMem2 self o toWord prevValue out1 out2 value)
          |>.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
      skimSecondSafeTransferDynamicCallPtr out1 := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := skimSecondSafeTransferDynamicCallPtr out1)
    (by
      unfold skimSecondSafeTransferDynamicCallMem2
      have h228 :
          (skimSecondSafeTransferDynamicBasePtr out1 + (⟨228⟩ : UInt256)).toNat =
            (skimSecondSafeTransferDynamicBasePtr out1).toNat + 228 := by
        simpa using! skimSecondSafeTransferDynamicBasePtr_add_toNat out1 228 hout1Size
          (by norm_num)
      rw [h228]
      have hge :=
        toByteArray_write_size_ge_off_add32
          (skimSecondSafeTransferDynamicTailWord self o toWord prevValue out1 out2 value)
          (skimSecondSafeTransferDynamicCallMem1 self o toWord prevValue out1 out2 value)
          ((skimSecondSafeTransferDynamicBasePtr out1).toNat + 228)
          (by
            have hmem1 :=
              skimSecondSafeTransferDynamicCallMem1_size_ge_base_add228 self toWord
                prevValue value ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
            exact lt_usize _ (by omega))
      have hptr := skimSecondSafeTransferDynamicBasePtr_toNat_ge out1 hout1Size
      change 64 <
        ((UInt256.toByteArray
          (skimSecondSafeTransferDynamicTailWord self o toWord prevValue out1 out2 value)).write
            0 (skimSecondSafeTransferDynamicCallMem1 self o toWord prevValue out1 out2 value)
            ((skimSecondSafeTransferDynamicBasePtr out1).toNat + 228) 32).size
      omega)
    (by
      simpa [show (⟨64⟩ : UInt256).toNat = 64 from rfl] using
        skimSecondSafeTransferDynamicCallMem2_read64 self toWord prevValue value
          ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size)

theorem skimSecondBalanceDynamicSelectorMem_size_le_base_add32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) {out1 : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255) :
    (skimSecondBalanceDynamicSelectorMem self o toWord value out1).size ≤
      (skimSecondSafeTransferDynamicBasePtr out1).toNat + 32 := by
  unfold skimSecondBalanceDynamicSelectorMem
  have hwrite := byteArray_write_size_le
    (source := UInt256.toByteArray balanceOfSelectorShifted)
    (destination := skimSafeTransferReturnDataMem self o toWord value out1)
    (sourceOffset := 0) (destinationOffset := (skimSafeTransferReturnDataPtr out1).toNat)
    (length := 32)
  have hbase := skimSafeTransferReturnDataMem_size_le_ptr_add32 self toWord value
    ho32 hoSize hout1Ne hout1Size
  simpa [skimSecondSafeTransferDynamicBasePtr, toByteArray_size] using
    le_trans hwrite (by omega)

theorem skimSecondBalanceDynamicCalldataMem_size_le_base_add36
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) {out1 : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255) :
    (skimSecondBalanceDynamicCalldataMem self o toWord value out1).size ≤
      (skimSecondSafeTransferDynamicBasePtr out1).toNat + 36 := by
  unfold skimSecondBalanceDynamicCalldataMem
  have hwrite := byteArray_write_size_le
    (source := UInt256.toByteArray self)
    (destination := skimSecondBalanceDynamicSelectorMem self o toWord value out1)
    (sourceOffset := 0)
    (destinationOffset := (skimSafeTransferReturnDataPtr out1 + ⟨4⟩).toNat)
    (length := 32)
  have hsel :=
    skimSecondBalanceDynamicSelectorMem_size_le_base_add32 self toWord value
      ho32 hoSize hout1Ne hout1Size
  have h4 :
      (skimSafeTransferReturnDataPtr out1 + (⟨4⟩ : UInt256)).toNat =
        (skimSecondSafeTransferDynamicBasePtr out1).toNat + 4 := by
    simpa [skimSecondSafeTransferDynamicBasePtr] using!
      skimSafeTransferReturnDataPtr_add_ofNat_toNat out1 4 hout1Size (by norm_num)
  simpa [toByteArray_size, h4] using le_trans hwrite (by omega)

theorem skimSecondBalanceDynamicStaticcallMem_size_le_base_add36_of_size_ge
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) {out1 out2 : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    (skimSecondBalanceDynamicStaticcallMem self o toWord value out1 out2).size ≤
      (skimSecondSafeTransferDynamicBasePtr out1).toNat + 36 := by
  unfold skimSecondBalanceDynamicStaticcallMem
  have hlen :
      (min (⟨32⟩ : UInt256) (UInt256.ofNat out2.size)).toNat = 32 := by
    simpa using!
      umin_ofNat_right_toNat_of_ge (c := 32) (n := out2.size) (by decide)
        hout2_32 hout2Size
  have hwrite := byteArray_write_size_le
    (source := out2)
    (destination := skimSecondBalanceDynamicCalldataMem self o toWord value out1)
    (sourceOffset := 0) (destinationOffset := (skimSafeTransferReturnDataPtr out1).toNat)
    (length := (min (⟨32⟩ : UInt256) (UInt256.ofNat out2.size)).toNat)
  have hcalldata :=
    skimSecondBalanceDynamicCalldataMem_size_le_base_add36 self toWord value
      ho32 hoSize hout1Ne hout1Size
  have hptr :
      (skimSafeTransferReturnDataPtr out1).toNat =
        (skimSecondSafeTransferDynamicBasePtr out1).toNat := by
    rfl
  have hmax :
      max (skimSecondBalanceDynamicCalldataMem self o toWord value out1).size
          ((skimSafeTransferReturnDataPtr out1).toNat +
            (min (⟨32⟩ : UInt256) (UInt256.ofNat out2.size)).toNat) ≤
        (skimSecondSafeTransferDynamicBasePtr out1).toNat + 36 := by
    rw [hlen, hptr]
    omega
  exact le_trans hwrite hmax

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferEntryToCallMade_dynamic_offset
    {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {self value toWord prevValue token token0 ret sel : UInt256}
    {o out1 out2 : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6370⟩
      (value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSecondBalanceDynamicStaticcallMem self o toWord prevValue out1 out2)
      (skimSecondBalanceDynamicStaticcallWords out1) out2 σ k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout1Ne : out1.size ≠ 0) (hout1Size : out1.size < 2 ^ 255)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size)
    (hdepth : ee.depth.val < 1024) :
    ∃ (σ' : AccountMap) (z : Bool) (out : ByteArray) (A_in : Substate)
      (callGas gasArg : UInt256)
      (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, out) =
          Ethereum.EVM.Θ fork σ A_in
            (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner))
            (AccountAddress.ofUInt256 (UInt256.land token solcAddrMask))
            (toExecute fork σ (AccountAddress.ofUInt256 (UInt256.land token solcAddrMask)))
            callGas ⟨0⟩ ⟨0⟩
            ((skimSecondSafeTransferDynamicCallMem2 self o toWord prevValue out1 out2 value)
              |>.readWithPadding (skimSecondSafeTransferDynamicCallPtr out1).toNat 68)
            (ee.depth + 1) ee.block ee.tx ee.perm)
      ∧ RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
          ((if z then ⟨1⟩ else ⟨0⟩) :: skimSecondSafeTransferDynamicRetEnd out1 ::
            UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
            value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
            sel :: [])
          (skimSecondSafeTransferDynamicCallMem2 self o toWord prevValue out1 out2 value)
          (skimSecondSafeTransferDynamicWordsCall2 out1) out σ' k' C'
      ∧ out.size < UInt256.size := by
  have hptrGe := skimSecondSafeTransferDynamicBasePtr_toNat_ge out1 hout1Size
  have hptrLe := skimSecondSafeTransferDynamicBasePtr_toNat_le out1 hout1Size
  have hbaseGe := skimSecondBalanceDynamicStaticcallMem_size_ge_ptr_add32_of_size_ge self toWord
    prevValue ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
  have hbaseLe := skimSecondBalanceDynamicStaticcallMem_size_le_base_add36_of_size_ge self toWord
    prevValue ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size
  change 96 ≤ (skimSafeTransferReturnDataPtr out1).toNat at hptrGe
  change (skimSafeTransferReturnDataPtr out1).toNat ≤ 355 + out1.size at hptrLe
  change _ ≤ (skimSafeTransferReturnDataPtr out1).toNat + 36 at hbaseLe
  have hsz : UInt256.size = 2 ^ 256 := rfl
  obtain ⟨σ', z, out, A_in, callGas, k', C', hΘ, rd6595, houtSize⟩ :=
    RD.uniswapSafeTransferDynamicEntryToCallMade
      (base := skimSecondBalanceDynamicStaticcallMem self o toWord prevValue out1 out2)
      (ptr := skimSafeTransferReturnDataPtr out1)
      (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: []) h
      (skimSecondBalanceDynamicStaticcallMem_mload64_of_size_ge self toWord prevValue
        ho32 hoSize hout1Ne hout1Size hout2_32 hout2Size)
      (skimSecondBalanceDynamicStaticcallWords_mload64_same out1 hout1Size)
      (by omega) (by rw [Nat.sub_eq_zero_of_le (by omega)]; exact lt_usize 0 (by decide))
      hptrGe (by omega)
      (skimSecondSafeTransferDynamicWords0_mul32_lt out1 hout1Size) (by omega) hdepth
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hw : safeTransferDynamicCallWords2 (skimSecondBalanceDynamicStaticcallWords out1)
      (skimSafeTransferReturnDataPtr out1) = skimSecondSafeTransferDynamicWordsCall2 out1 := by
    simp only [safeTransferDynamicCallWords2, safeTransferDynamicCallWords1,
      safeTransferDynamicCallWords0, safeTransferDynamicWords4, safeTransferDynamicWords3,
      safeTransferDynamicWords2, memoryWordActiveWords]
    rw [skimSecondBalanceDynamicStaticcallWords_ptr_same out1 hout1Size]
    rfl
  refine ⟨σ', z, out, A_in, callGas, ⟨0⟩, k', C', ?_, ?_, houtSize⟩
  · rw [skimSecondSafeTransferDynamicCallPtr_toNat out1 hout1Size]
    exact hΘ
  · rw [hw] at rd6595
    exact rd6595

end UniswapV2Pair
