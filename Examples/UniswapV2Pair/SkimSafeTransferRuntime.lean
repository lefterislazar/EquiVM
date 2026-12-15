import Examples.UniswapV2Pair.MemorySteps
import Examples.UniswapV2Pair.BalanceCallMemory
import Examples.UniswapV2Pair.SkimRuntime
import Examples.UniswapV2Pair.StringReturn
import Examples.UniswapV2Pair.RuntimeBlocks_024

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

theorem skimSafeTransferReturnDataActiveWords_M_mul32_lt (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    MachineState.M (UInt256.ofNat 13).toNat 324 out.size * 32 < UInt256.size := by
  rw [show (UInt256.ofNat 13).toNat = 13 from by decide]
  unfold MachineState.M
  split
  · norm_num [UInt256.size]
  · by_cases hle : 13 ≤ (324 + out.size + 31) / 32
    · rw [Nat.max_eq_right hle]
      have hdiv : ((324 + out.size + 31) / 32) * 32 ≤ 324 + out.size + 31 :=
        Nat.div_mul_le_self _ _
      have hcap : 2 ^ 255 + 355 < UInt256.size := by norm_num [UInt256.size]
      omega
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]
      norm_num [UInt256.size]

end UniswapV2Pair

end

namespace UniswapV2Pair
open uniswapV2PairBlocks

/-! ## `skim(address)` `_safeTransfer` runtime tail -/

theorem skimSafeTransferMem0_read96_zero
    (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem0 self o).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem0
  rw [write32_read_above _ _ 64 96 (by rw [toByteArray_size])
      (by rw [balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize]; omega) (by omega)
      (by rw [balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize]; omega)]
  exact balanceOfThisStaticcallMem_read96_zero_of_size_ge self ho32 hoSize

theorem skimSafeTransferMem1_read96_zero
    (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem1 self o).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem1
  rw [write32_read_below _ _ 128 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem0_size self ho32 hoSize]; omega) (by omega)]
  exact skimSafeTransferMem0_read96_zero self ho32 hoSize

theorem skimSafeTransferMem2_read96_zero
    (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem2 self o).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem2
  rw [write32_read_below _ _ 160 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem1_size self ho32 hoSize]; omega) (by omega)]
  exact skimSafeTransferMem1_read96_zero self ho32 hoSize

theorem skimSafeTransferMem3_read96_zero
    (self : UInt256) {o : ByteArray} (toWord : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem3 self o toWord).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem3
  rw [toByteArray_write_read_below_of_gap (UInt256.land solcAddrMask toWord)
      (skimSafeTransferMem2 self o) 228 96
      (by rw [skimSafeTransferMem2_size self ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem2_size self ho32 hoSize]; exact lt_usize _ (by norm_num))]
  exact skimSafeTransferMem2_read96_zero self ho32 hoSize

theorem skimSafeTransferMem4_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem4 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem4
  rw [write32_read_below _ _ 260 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem3_size self toWord ho32 hoSize]) (by omega)]
  exact skimSafeTransferMem3_read96_zero self toWord ho32 hoSize

theorem skimSafeTransferMem5_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem5 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem5
  rw [write32_read_below _ _ 192 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize]; omega) (by omega)]
  exact skimSafeTransferMem4_read96_zero self toWord value ho32 hoSize

theorem skimSafeTransferMem6_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem6 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem6
  rw [write32_read_above _ _ 64 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega) (by omega)
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)]
  exact skimSafeTransferMem5_read96_zero self toWord value ho32 hoSize

theorem skimSafeTransferMem7_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem7 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferMem7
  rw [write32_read_below _ _ 224 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega) (by omega)]
  exact skimSafeTransferMem6_read96_zero self toWord value ho32 hoSize

theorem skimSafeTransferMem5_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem5 self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) := by
  rw [skimSafeTransferMem5_eq_writeCascade]
  simpa [skimSafeTransferMem5Writes] using
    writeCascade_read_word_of_head_of_base
      (balanceOfThisStaticcallMem self o) (base := 164) (off := 64) (⟨192⟩ : UInt256)
      (skimSafeTransferMem5WritesAfter64 toWord value)
      (balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize)
      (lt_usize 0 (by norm_num))
      (skimSafeTransferMem5WritesAfter64_disjoint64 toWord value)

theorem skimSafeTransferMem6_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem6 self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  unfold skimSafeTransferMem6
  exact toByteArray_write32_read_back _ _ 64
    (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)

theorem skimSafeTransferMem7_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem7 self o toWord value).size = 292 := by
  unfold skimSafeTransferMem7
  exact toByteArray_write32_size_of_le _ _ 224 292 292
    (skimSafeTransferMem6_size self toWord value ho32 hoSize)
    (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)
    (by norm_num)

theorem skimSafeTransferMem7_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem7 self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  unfold skimSafeTransferMem7
  rw [write32_read_below _ _ 224 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega) (by omega)]
  exact skimSafeTransferMem6_read64 self toWord value ho32 hoSize

theorem skimSafeTransferMem7_mload64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (skimSafeTransferMem7 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferMem7 self o toWord value).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨292⟩ :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]; decide) (skimSafeTransferMem7_read64 self toWord value ho32 hoSize)

theorem skimSafeTransferMem5_read192
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem5 self o toWord value).readWithPadding 192 32 =
      UInt256.toByteArray (⟨68⟩ : UInt256) := by
  unfold skimSafeTransferMem5
  exact toByteArray_write32_read_back _ _ 192
    (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize]; omega)

theorem skimSafeTransferMem6_read192
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem6 self o toWord value).readWithPadding 192 32 =
      UInt256.toByteArray (⟨68⟩ : UInt256) := by
  unfold skimSafeTransferMem6
  rw [write32_read_above _ _ 64 192 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)]
  exact skimSafeTransferMem5_read192 self toWord value ho32 hoSize

theorem skimSafeTransferMem7_read192
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem7 self o toWord value).readWithPadding 192 32 =
      UInt256.toByteArray (⟨68⟩ : UInt256) := by
  unfold skimSafeTransferMem7 skimSafeTransferMem6
  change ByteArray.readWithPadding
      (writeCascade (skimSafeTransferMem5 self o toWord value)
        [(64, (⟨292⟩ : UInt256)), (224, skimSafeTransferPatchedSelectorWord self o toWord value)])
      192 32 = UInt256.toByteArray (⟨68⟩ : UInt256)
  rw [writeCascade_read_preserved_len]
  · exact skimSafeTransferMem5_read192 self toWord value ho32 hoSize
  · rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]
    simp [WindowDisjointFromWrites]
  · norm_num
  · norm_num

theorem skimSafeTransferMem7_mload192
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨192⟩ : UInt256).toNat ≥ (skimSafeTransferMem7 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferMem7 self o toWord value).readWithPadding
          (⟨192⟩ : UInt256).toNat 32)))
      = ⟨68⟩ :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]; decide) (skimSafeTransferMem7_read192 self toWord value ho32 hoSize)

theorem skimSafeTransferMem7_read224
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem7 self o toWord value).readWithPadding 224 32 =
      UInt256.toByteArray (skimSafeTransferPatchedSelectorWord self o toWord value) := by
  unfold skimSafeTransferMem7
  exact toByteArray_write32_read_back _ _ 224
    (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)

theorem skimSafeTransferMem7_mload224
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨224⟩ : UInt256).toNat ≥ (skimSafeTransferMem7 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferMem7 self o toWord value).readWithPadding
          (⟨224⟩ : UInt256).toNat 32)))
      = skimSafeTransferPatchedSelectorWord self o toWord value :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]; decide) (skimSafeTransferMem7_read224 self toWord value ho32 hoSize)

def skimSafeTransferCallMem0
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (skimSafeTransferPatchedSelectorWord self o toWord value)).write 0
    (skimSafeTransferMem7 self o toWord value) 292 32

def skimSafeTransferCopyWord1
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : UInt256 :=
  UInt256.ofNat
    (fromByteArrayBigEndian
      ((skimSafeTransferCallMem0 self o toWord value).readWithPadding 256 32))

def skimSafeTransferCallMem1
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (skimSafeTransferCopyWord1 self o toWord value)).write 0
    (skimSafeTransferCallMem0 self o toWord value) 324 32

def skimSafeTransferTailSourceWord
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : UInt256 :=
  UInt256.ofNat
    (fromByteArrayBigEndian
      ((skimSafeTransferCallMem1 self o toWord value).readWithPadding 288 32))

abbrev skimSafeTransferTailMask : UInt256 :=
  UInt256.sub (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ ⟨4⟩)) ⟨1⟩

def skimSafeTransferTailWord
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : UInt256 :=
  UInt256.lor
    (UInt256.land (skimSafeTransferTailSourceWord self o toWord value)
      (UInt256.lnot skimSafeTransferTailMask))
    (UInt256.land ⟨0⟩ skimSafeTransferTailMask)

def skimSafeTransferCallMem2
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (skimSafeTransferTailWord self o toWord value)).write 0
    (skimSafeTransferCallMem1 self o toWord value) 356 32

theorem skimSafeTransferCallMem0_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem0 self o toWord value).size = 324 := by
  unfold skimSafeTransferCallMem0
  rw [toByteArray_write_eq _ _ 292
      (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize])
      (by
        rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]
        change 0 < USize.size
        exact lt_usize 0 (by norm_num)),
    ByteArray.size_append, ByteArray.size_append,
    skimSafeTransferMem7_size self toWord value ho32 hoSize, ByteArray_zeroes_size,
    toByteArray_size]

theorem skimSafeTransferCallMem1_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem1 self o toWord value).size = 356 := by
  unfold skimSafeTransferCallMem1
  rw [toByteArray_write_eq _ _ 324
      (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize])
      (by
        rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize]
        change 0 < USize.size
        exact lt_usize 0 (by norm_num)),
    ByteArray.size_append, ByteArray.size_append,
    skimSafeTransferCallMem0_size self toWord value ho32 hoSize, ByteArray_zeroes_size,
    toByteArray_size]

theorem skimSafeTransferCallMem2_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).size = 388 := by
  unfold skimSafeTransferCallMem2
  rw [toByteArray_write_eq _ _ 356
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize])
      (by
        rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]
        change 0 < USize.size
        exact lt_usize 0 (by norm_num)),
    ByteArray.size_append, ByteArray.size_append,
    skimSafeTransferCallMem1_size self toWord value ho32 hoSize, ByteArray_zeroes_size,
    toByteArray_size]

theorem skimSafeTransferCallMem0_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem0 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferCallMem0
  rw [write32_read_below _ _ 292 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]) (by omega)]
  exact skimSafeTransferMem7_read96_zero self toWord value ho32 hoSize

theorem skimSafeTransferCallMem1_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem1 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferCallMem1
  rw [write32_read_below _ _ 324 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize]) (by omega)]
  exact skimSafeTransferCallMem0_read96_zero self toWord value ho32 hoSize

theorem skimSafeTransferCallMem2_read96_zero
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).readWithPadding 96 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold skimSafeTransferCallMem2
  rw [write32_read_below _ _ 356 96 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]) (by omega)]
  exact skimSafeTransferCallMem1_read96_zero self toWord value ho32 hoSize

theorem skimSafeTransferCallMem0_mload256
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨256⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem0 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferCallMem0 self o toWord value).readWithPadding
          (⟨256⟩ : UInt256).toNat 32)))
      = skimSafeTransferCopyWord1 self o toWord value := by
  have hguard :
      ¬((⟨256⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem0 self o toWord value).size) := by
      rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize]
      skim_nd
  rw [if_neg hguard]
  rfl

theorem skimSafeTransferCallMem1_mload288
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨288⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem1 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferCallMem1 self o toWord value).readWithPadding
          (⟨288⟩ : UInt256).toNat 32)))
      = skimSafeTransferTailSourceWord self o toWord value := by
  have hguard :
      ¬((⟨288⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem1 self o toWord value).size) := by
      rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]
      skim_nd
  rw [if_neg hguard]
  rfl

theorem skimSafeTransferCallMem1_mload356
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨356⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem1 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferCallMem1 self o toWord value).readWithPadding
          (⟨356⟩ : UInt256).toNat 32)))
      = ⟨0⟩ := by
  have hguard :
      (⟨356⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem1 self o toWord value).size := by
    rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]
    skim_nd
  rw [if_pos hguard]

theorem skimSafeTransferCallMem2_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  unfold skimSafeTransferCallMem2
  rw [write32_read_below _ _ 356 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize])
      (by omega)]
  unfold skimSafeTransferCallMem1
  rw [write32_read_below _ _ 324 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize])
      (by omega)]
  unfold skimSafeTransferCallMem0
  rw [toByteArray_write_read_below_of_gap
      (skimSafeTransferPatchedSelectorWord self o toWord value) _ 292 64
      (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by
        rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]
        change 0 < USize.size
        exact lt_usize 0 (by norm_num))]
  exact skimSafeTransferMem7_read64 self toWord value ho32 hoSize

theorem skimSafeTransferCallMem2_mload64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (skimSafeTransferCallMem2 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferCallMem2 self o toWord value).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨292⟩ :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; decide) (skimSafeTransferCallMem2_read64 self toWord value ho32 hoSize)

theorem skimSafeTransferSelectorPatchMask_toNat :
    skimSafeTransferSelectorPatchMask.toNat = 2 ^ 224 - 1 := by
  skim_nd

theorem transferSelectorShifted_toNat :
    (UInt256.shiftLeft transferSelectorWord ⟨224⟩).toNat =
      transferSelectorWord.toNat * 2 ^ 224 := by
  skim_nd

theorem skimSafeTransferSelectorPatch_low224 (w : UInt256) :
    (UInt256.land skimSafeTransferSelectorPatchMask w).toNat = w.toNat % 2 ^ 224 := by
  rw [u256_land_toNat]
  rw [skimSafeTransferSelectorPatchMask_toNat]
  rw [nat_land_comm]
  rw [nat_land_mask_eq_mod]
  have hlt : w.toNat % 2 ^ 224 < UInt256.size := by
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < (2 : Nat) ^ 224)) (by
      change 2 ^ 224 ≤ UInt256.size
      skim_nd)
  exact Nat.mod_eq_of_lt hlt

theorem skimSafeTransferPatchedSelector_toNat (w : UInt256) :
    (UInt256.lor (UInt256.shiftLeft transferSelectorWord ⟨224⟩)
      (UInt256.land skimSafeTransferSelectorPatchMask w)).toNat =
      transferSelectorWord.toNat * 2 ^ 224 + w.toNat % 2 ^ 224 := by
  rw [u256_lor_toNat]
  rw [transferSelectorShifted_toNat, skimSafeTransferSelectorPatch_low224]
  rw [nat_lor_comm]
  rw [nat_lor_shift_add]
  · have hlow : w.toNat % 2 ^ 224 < 2 ^ 224 :=
      Nat.mod_lt _ (by positivity : 0 < (2 : Nat) ^ 224)
    have hlt : w.toNat % 2 ^ 224 + transferSelectorWord.toNat * 2 ^ 224 < UInt256.size := by
      change w.toNat % 2 ^ 224 + 2835717307 * 2 ^ 224 < 2 ^ 256
      omega
    rw [Nat.mod_eq_of_lt hlt]
    rw [Nat.add_comm]
  · exact Nat.mod_lt _ (by positivity : 0 < (2 : Nat) ^ 224)

theorem transferSelector_fromByteArrayBigEndian :
    fromByteArrayBigEndian transferSelector = transferSelectorWord.toNat := by
  skim_nd

theorem skimSafeTransferPatchedSelector_toByteArray (w : UInt256) :
    UInt256.toByteArray (UInt256.lor (UInt256.shiftLeft transferSelectorWord ⟨224⟩)
      (UInt256.land skimSafeTransferSelectorPatchMask w)) =
      transferSelector ++ (UInt256.toByteArray w).extract 4 32 := by
  have hselSize : transferSelector.size = 4 := by skim_nd
  have hsize : (transferSelector ++ (UInt256.toByteArray w).extract 4 32).size = 32 := by
    rw [ByteArray.size_append, ByteArray.size_extract, hselSize, toByteArray_size]
    omega
  rw [← toByteArray_ofNat_fromByteArrayBigEndian_of_size hsize]
  congr 1
  apply u256_inj
  rw [skimSafeTransferPatchedSelector_toNat]
  rw [UInt256.toNat_ofNat_of_lt]
  · rw [fromByteArrayBigEndian_append]
    rw [transferSelector_fromByteArrayBigEndian, fromByteArrayBigEndian_toByteArray_extract4_32]
    rw [ByteArray.size_extract, toByteArray_size]
    rw [show 8 * (min 32 32 - 4) = 224 by norm_num]
  · rw [fromByteArrayBigEndian_append]
    rw [transferSelector_fromByteArrayBigEndian, fromByteArrayBigEndian_toByteArray_extract4_32]
    rw [ByteArray.size_extract, toByteArray_size]
    rw [show 8 * (min 32 32 - 4) = 224 by norm_num]
    have hlow : w.toNat % 2 ^ 224 < 2 ^ 224 := Nat.mod_lt _ (by positivity)
    have hsel : transferSelectorWord.toNat = 2835717307 := rfl
    rw [hsel]
    calc
      2835717307 * 2 ^ 224 + w.toNat % 2 ^ 224
          < 2835717307 * 2 ^ 224 + 2 ^ 224 := by omega
      _ = 2835717308 * 2 ^ 224 := by ring
      _ < 2 ^ 32 * 2 ^ 224 := by
        exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = UInt256.size := by norm_num [UInt256.size, Nat.pow_add]

theorem skimSafeTransferMem6_read228_28
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem6 self o toWord value).readWithPadding 228 28 =
      (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 0 28 := by
  unfold skimSafeTransferMem6 skimSafeTransferMem5 skimSafeTransferMem4 skimSafeTransferMem3
  change ByteArray.readWithPadding (writeCascade (skimSafeTransferMem2 self o)
      [(228, UInt256.land solcAddrMask toWord), (260, value), (192, (⟨68⟩ : UInt256)),
        (64, (⟨292⟩ : UInt256))]) 228 28 =
    (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 0 28
  simpa using
    writeCascade_read_window_of_head (skimSafeTransferMem2 self o) 228 0 28
      (UInt256.land solcAddrMask toWord)
      [(260, value), (192, (⟨68⟩ : UInt256)), (64, (⟨292⟩ : UInt256))]
      (by rw [skimSafeTransferMem2_size self ho32 hoSize]; exact lt_usize 36 (by norm_num))
      (by rw [skimSafeTransferMem2_size self ho32 hoSize]; simp [WindowDisjointFromWrites])
      (by norm_num) (by norm_num) (by norm_num)

theorem skimSafeTransferWord224_extract4_32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (UInt256.toByteArray (skimSafeTransferWord224 self o toWord value)).extract 4 32 =
      (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 0 28 := by
  unfold skimSafeTransferWord224
  have hreadSize :
      ((skimSafeTransferMem6 self o toWord value).readWithPadding 224 32).size = 32 := by
    rw [readWithPadding_eq_extract' _ 224 32 (by norm_num) (by norm_num)
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)]
    rw [ByteArray.size_extract]
    rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]
    omega
  rw [toByteArray_ofNat_fromByteArrayBigEndian_of_size hreadSize]
  rw [readWithPadding_eq_extract' _ 224 32 (by norm_num) (by norm_num)
    (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)]
  rw [extract_extract_BA]
  rw [show 224 + 4 = 228 by omega, show min (224 + 32) (224 + 32) = 256 by omega]
  rw [← readWithPadding_eq_extract' _ 228 28 (by norm_num) (by norm_num)
    (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)]
  exact skimSafeTransferMem6_read228_28 self toWord value ho32 hoSize

theorem skimSafeTransferMem3_read256_4
    (self : UInt256) {o : ByteArray} (toWord : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem3 self o toWord).readWithPadding 256 4 =
      (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 28 32 := by
  unfold skimSafeTransferMem3
  exact toByteArray_write_read_window_of_gap (UInt256.land solcAddrMask toWord) _ 228 28 4
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [skimSafeTransferMem2_size self ho32 hoSize]; exact lt_usize _ (by norm_num))

theorem skimSafeTransferMem4_read256_32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem4 self o toWord value).readWithPadding 256 32 =
      (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 28 32 ++
        (UInt256.toByteArray value).extract 0 28 := by
  unfold skimSafeTransferMem4
  exact wordWrite_read_boundary4 _ _ _ 260 (by norm_num)
    (skimSafeTransferMem3_size self toWord ho32 hoSize)
    (skimSafeTransferMem3_read256_4 self toWord ho32 hoSize)

theorem skimSafeTransferCallMem0_read256_32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem0 self o toWord value).readWithPadding 256 32 =
      (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 28 32 ++
        (UInt256.toByteArray value).extract 0 28 := by
  unfold skimSafeTransferCallMem0
  rw [write32_read_below _ _ 292 256 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]) (by omega)]
  unfold skimSafeTransferMem7
  rw [write32_read_above _ _ 224 256 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)]
  unfold skimSafeTransferMem6
  rw [write32_read_above _ _ 64 256 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)]
  unfold skimSafeTransferMem5
  rw [write32_read_above _ _ 192 256 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize]; omega)]
  exact skimSafeTransferMem4_read256_32 self toWord value ho32 hoSize

theorem skimSafeTransferCopyWord1_toByteArray
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    UInt256.toByteArray (skimSafeTransferCopyWord1 self o toWord value) =
      (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 28 32 ++
        (UInt256.toByteArray value).extract 0 28 := by
  unfold skimSafeTransferCopyWord1
  rw [skimSafeTransferCallMem0_read256_32 self toWord value ho32 hoSize]
  apply toByteArray_ofNat_fromByteArrayBigEndian_of_size
  rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract, toByteArray_size,
    toByteArray_size]
  norm_num

theorem skimSafeTransferMem4_read288_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem4 self o toWord value).readWithPadding 288 4 =
      (UInt256.toByteArray value).extract 28 32 := by
  unfold skimSafeTransferMem4
  exact toByteArray_write_read_window_of_gap value _ 260 28 4
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [skimSafeTransferMem3_size self toWord ho32 hoSize]; exact lt_usize _ (by norm_num))

theorem skimSafeTransferCallMem1_read288_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem1 self o toWord value).readWithPadding 288 4 =
      (UInt256.toByteArray value).extract 28 32 := by
  unfold skimSafeTransferCallMem1
  rw [write32_read_below_len _ _ 324 288 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize])
      (by omega)
      (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize]; omega)
      (by norm_num) (by norm_num)]
  unfold skimSafeTransferCallMem0
  rw [write32_read_below_len _ _ 292 288 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize])
      (by omega)
      (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize])
      (by norm_num) (by norm_num)]
  unfold skimSafeTransferMem7
  rw [write32_read_above_len _ _ 224 288 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem6_size self toWord value ho32 hoSize])
      (by norm_num) (by norm_num)]
  unfold skimSafeTransferMem6
  rw [write32_read_above_len _ _ 64 288 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize])
      (by norm_num) (by norm_num)]
  unfold skimSafeTransferMem5
  rw [write32_read_above_len _ _ 192 288 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize])
      (by norm_num) (by norm_num)]
  exact skimSafeTransferMem4_read288_4 self toWord value ho32 hoSize

theorem skimSafeTransferTailSourceWord_extract0_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (UInt256.toByteArray (skimSafeTransferTailSourceWord self o toWord value)).extract 0 4 =
      (UInt256.toByteArray value).extract 28 32 := by
  unfold skimSafeTransferTailSourceWord
  have hreadSize :
      ((skimSafeTransferCallMem1 self o toWord value).readWithPadding 288 32).size = 32 := by
    rw [readWithPadding_eq_extract' _ 288 32 (by norm_num) (by norm_num)
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]; omega)]
    rw [ByteArray.size_extract]
    rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]
    omega
  rw [toByteArray_ofNat_fromByteArrayBigEndian_of_size hreadSize]
  rw [readWithPadding_eq_extract' _ 288 32 (by norm_num) (by norm_num)
    (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]; omega)]
  rw [extract_extract_BA]
  rw [show 288 + 0 = 288 by omega, show min (288 + 4) (288 + 32) = 292 by omega]
  rw [← readWithPadding_eq_extract' _ 288 4 (by norm_num) (by norm_num)
    (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]; omega)]
  exact skimSafeTransferCallMem1_read288_4 self toWord value ho32 hoSize

theorem skimSafeTransferTailMask_toNat :
    skimSafeTransferTailMask.toNat = 2 ^ 224 - 1 := by
  skim_nd

theorem skimSafeTransferTailClear_toNat (w : UInt256) :
    (UInt256.land w (UInt256.lnot skimSafeTransferTailMask)).toNat =
      (w.toNat / 2 ^ 224) * 2 ^ 224 := by
  rw [u256_land_toNat]
  have hlnot : (UInt256.lnot skimSafeTransferTailMask).toNat = 2 ^ 256 - 2 ^ 224 := by
    skim_nd
  rw [hlnot]
  have hwlt : w.toNat < 2 ^ 256 := by
    change w.val.val < 2 ^ 256
    exact w.val.isLt
  rw [natLandClearLow w.toNat 224 (by norm_num) hwlt]
  have hlt : w.toNat / 2 ^ 224 * 2 ^ 224 < UInt256.size :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.val.isLt
  rw [Nat.mod_eq_of_lt hlt]

theorem skimSafeTransferTailWord_toNat_of_source (w : UInt256) :
    (UInt256.lor (UInt256.land w (UInt256.lnot skimSafeTransferTailMask))
      (UInt256.land ⟨0⟩ skimSafeTransferTailMask)).toNat =
      (w.toNat / 2 ^ 224) * 2 ^ 224 := by
  have hzero : UInt256.land (⟨0⟩ : UInt256) skimSafeTransferTailMask = ⟨0⟩ := by
    apply u256_inj
    rw [u256_land_toNat]
    skim_nd
  rw [hzero, u256_lor_zero, skimSafeTransferTailClear_toNat]

theorem skimSafeTransferTailWord_extract0_4_of_source (w : UInt256) :
    (UInt256.toByteArray
      (UInt256.lor (UInt256.land w (UInt256.lnot skimSafeTransferTailMask))
        (UInt256.land ⟨0⟩ skimSafeTransferTailMask))).extract 0 4 =
      (UInt256.toByteArray w).extract 0 4 := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [← byteArray_toList_eq, ← byteArray_toList_eq]
  apply fromBytesBigEndian_inj_of_length
  · rw [byteArray_toList_eq, byteArray_toList_eq]
    rw [show ((UInt256.toByteArray
        (UInt256.lor (UInt256.land w (UInt256.lnot skimSafeTransferTailMask))
          (UInt256.land ⟨0⟩ skimSafeTransferTailMask))).extract 0 4).data.toList.length =
        ((UInt256.toByteArray
          (UInt256.lor (UInt256.land w (UInt256.lnot skimSafeTransferTailMask))
            (UInt256.land ⟨0⟩ skimSafeTransferTailMask))).extract 0 4).size by rfl]
    rw [show ((UInt256.toByteArray w).extract 0 4).data.toList.length =
        ((UInt256.toByteArray w).extract 0 4).size by rfl]
    rw [ByteArray.size_extract, ByteArray.size_extract, toByteArray_size, toByteArray_size]
  · rw [← fromByteArrayBigEndian, ← fromByteArrayBigEndian]
    rw [fromByteArrayBigEndian_toByteArray_extract0_4,
      fromByteArrayBigEndian_toByteArray_extract0_4]
    rw [skimSafeTransferTailWord_toNat_of_source]
    rw [Nat.mul_comm (w.toNat / 2 ^ 224) (2 ^ 224)]
    rw [Nat.mul_div_right _ (by positivity : 0 < (2 : Nat) ^ 224)]

theorem skimSafeTransferTailWord_extract0_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (UInt256.toByteArray (skimSafeTransferTailWord self o toWord value)).extract 0 4 =
      (UInt256.toByteArray value).extract 28 32 := by
  rw [skimSafeTransferTailWord]
  rw [skimSafeTransferTailWord_extract0_4_of_source]
  exact skimSafeTransferTailSourceWord_extract0_4 self toWord value ho32 hoSize

theorem skimSafeTransferCallMem2_read292_32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).readWithPadding 292 32 =
      UInt256.toByteArray (skimSafeTransferPatchedSelectorWord self o toWord value) := by
  unfold skimSafeTransferCallMem2
  rw [write32_read_below _ _ 356 292 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]) (by omega)]
  unfold skimSafeTransferCallMem1
  rw [write32_read_below _ _ 324 292 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize]) (by omega)]
  unfold skimSafeTransferCallMem0
  exact toByteArray_write_read_back_of_gap
    (skimSafeTransferPatchedSelectorWord self o toWord value) _ 292
    (by rw [skimSafeTransferMem7_size self toWord value ho32 hoSize]; norm_num)

theorem skimSafeTransferCallMem2_read324_32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).readWithPadding 324 32 =
      UInt256.toByteArray (skimSafeTransferCopyWord1 self o toWord value) := by
  unfold skimSafeTransferCallMem2
  rw [write32_read_below _ _ 356 324 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize]) (by omega)]
  unfold skimSafeTransferCallMem1
  exact toByteArray_write_read_back_of_gap
    (skimSafeTransferCopyWord1 self o toWord value) _ 324
    (by rw [skimSafeTransferCallMem0_size self toWord value ho32 hoSize]; norm_num)

theorem skimSafeTransferCallMem2_read356_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).readWithPadding 356 4 =
      (UInt256.toByteArray (skimSafeTransferTailWord self o toWord value)).extract 0 4 := by
  unfold skimSafeTransferCallMem2
  rw [write32_read_prefix_len _ _ 356 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem1_size self toWord value ho32 hoSize])
      (by norm_num) (by norm_num) (by norm_num)]

theorem skimSafeTransferCallMem2_read292_68
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (_ho32 : 32 ≤ o.size) (_hoSize : o.size < UInt256.size) :
    (skimSafeTransferCallMem2 self o toWord value).readWithPadding 292 68 =
      (transferCalldataMem (UInt256.land solcAddrMask toWord) value).readWithPadding 128 68 := by
  rw [transferCalldataMem_read128_68]
  rw [byteArray_readWithPadding_split _ 292 32 36 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [skimSafeTransferCallMem2_size self toWord value _ho32 _hoSize]; norm_num)]
  rw [byteArray_readWithPadding_split _ 324 32 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [skimSafeTransferCallMem2_size self toWord value _ho32 _hoSize]; norm_num)]
  rw [skimSafeTransferCallMem2_read292_32 self toWord value _ho32 _hoSize,
    skimSafeTransferCallMem2_read324_32 self toWord value _ho32 _hoSize]
  change UInt256.toByteArray (skimSafeTransferPatchedSelectorWord self o toWord value) ++
      (UInt256.toByteArray (skimSafeTransferCopyWord1 self o toWord value) ++
        (skimSafeTransferCallMem2 self o toWord value).readWithPadding 356 4) =
    transferSelector ++ (UInt256.land solcAddrMask toWord).toByteArray ++ value.toByteArray
  rw [skimSafeTransferCallMem2_read356_4 self toWord value _ho32 _hoSize]
  rw [skimSafeTransferPatchedSelectorWord, skimSafeTransferPatchedSelector_toByteArray]
  rw [skimSafeTransferWord224_extract4_32 self toWord value _ho32 _hoSize,
    skimSafeTransferCopyWord1_toByteArray self toWord value _ho32 _hoSize,
    skimSafeTransferTailWord_extract0_4 self toWord value _ho32 _hoSize]
  let addrBytes := UInt256.toByteArray (UInt256.land solcAddrMask toWord)
  let valueBytes := UInt256.toByteArray value
  have haddr : addrBytes.extract 0 28 ++ addrBytes.extract 28 32 = addrBytes := by
    dsimp [addrBytes]
    rw [ByteArray.extract_append_extract]
    rw [show min 0 28 = 0 by norm_num, show max 28 32 = 32 by norm_num]
    rw [show (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).extract 0 32 =
        UInt256.toByteArray (UInt256.land solcAddrMask toWord) by
      rw [show 32 = (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).size by
        rw [toByteArray_size]]
      exact byteArray_extract_self _]
  have hvalue : valueBytes.extract 0 28 ++ valueBytes.extract 28 32 = valueBytes := by
    dsimp [valueBytes]
    rw [ByteArray.extract_append_extract]
    rw [show min 0 28 = 0 by norm_num, show max 28 32 = 32 by norm_num]
    rw [show (UInt256.toByteArray value).extract 0 32 = UInt256.toByteArray value by
      rw [show 32 = (UInt256.toByteArray value).size by rw [toByteArray_size]]
      exact byteArray_extract_self _]
  change transferSelector ++ addrBytes.extract 0 28 ++
      ((addrBytes.extract 28 32 ++ valueBytes.extract 0 28) ++ valueBytes.extract 28 32) =
    transferSelector ++ addrBytes ++ valueBytes
  simp only [ByteArray.append_assoc]
  have htail :
      addrBytes.extract 0 28 ++
          (addrBytes.extract 28 32 ++
            (valueBytes.extract 0 28 ++ valueBytes.extract 28 32)) =
        addrBytes ++ valueBytes := by
    rw [← ByteArray.append_assoc]
    rw [haddr, hvalue]
  rw [htail]

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferCopySetupToSelectorPatch {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6466⟩
      (solcAddrMask :: ⟨192⟩ :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord ::
        token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem6 self o toWord value) (UInt256.ofNat 10) o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6491⟩
      (⟨224⟩ :: ⟨192⟩ :: solcAddrMask :: ⟨64⟩ :: value :: toWord ::
        token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem7 self o toWord value) (UInt256.ofNat 10) o acc k' C' := by
  have r1 := uniswapV2Pair_seg_6466_6478 (by rd_stack) h
  simp only [rd_block] at r1
  rw [show (⟨192⟩ : UInt256) + ⟨32⟩ = ⟨224⟩ from by decide,
    show memLoad ⟨224⟩ (skimSafeTransferMem6 self o toWord value) =
      skimSafeTransferWord224 self o toWord value from
      skimSafeTransferMem6_mload224 self toWord value ho32 hoSize] at r1
  have r2 := uniswapV2Pair_seg_6478_6491 (by rd_stack) r1
  simp only [rd_block] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferSelectorPatchToCopyLoop {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6491⟩
      (⟨224⟩ :: ⟨192⟩ :: solcAddrMask :: ⟨64⟩ :: value :: toWord ::
        token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem7 self o toWord value) (UInt256.ofNat 10) o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6512⟩
      (⟨224⟩ :: ⟨292⟩ :: ⟨68⟩ :: ⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ ::
        ⟨192⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem7 self o toWord value) (UInt256.ofNat 10) o acc k' C' := by
  have r := uniswapV2Pair_seg_6491_6512 (by rd_stack) h
  simp only [rd_block] at r
  rw [show memLoad ⟨64⟩ (skimSafeTransferMem7 self o toWord value) = ⟨292⟩ from
      skimSafeTransferMem7_mload64 self toWord value ho32 hoSize,
    show memLoad ⟨192⟩ (skimSafeTransferMem7 self o toWord value) = ⟨68⟩ from
      skimSafeTransferMem7_mload192 self toWord value ho32 hoSize] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferCopyLoopFirst {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6512⟩
      (⟨224⟩ :: ⟨292⟩ :: ⟨68⟩ :: ⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ ::
        ⟨192⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem7 self o toWord value) (UInt256.ofNat 10) o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6512⟩
      (⟨256⟩ :: ⟨324⟩ :: ⟨36⟩ :: ⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ ::
        ⟨192⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem0 self o toWord value) (UInt256.ofNat 11) o acc k' C' := by
  have r1 := uniswapV2Pair_block_6512_fallthrough (by rd_stack) (by decide) h
  have r2 := uniswapV2Pair_block_6521 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad ⟨224⟩ (skimSafeTransferMem7 self o toWord value) =
      skimSafeTransferPatchedSelectorWord self o toWord value from
      skimSafeTransferMem7_mload224 self toWord value ho32 hoSize] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferCopyLoopSecond {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6512⟩
      (⟨256⟩ :: ⟨324⟩ :: ⟨36⟩ :: ⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ ::
        ⟨192⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem0 self o toWord value) (UInt256.ofNat 11) o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6512⟩
      (⟨288⟩ :: ⟨356⟩ :: ⟨4⟩ :: ⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ ::
        ⟨192⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem1 self o toWord value) (UInt256.ofNat 12) o acc k' C' := by
  have r1 := uniswapV2Pair_block_6512_fallthrough (by rd_stack) (by decide) h
  have r2 := uniswapV2Pair_block_6521 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad ⟨256⟩ (skimSafeTransferCallMem0 self o toWord value) =
      skimSafeTransferCopyWord1 self o toWord value from
      skimSafeTransferCallMem0_mload256 self toWord value ho32 hoSize] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferCopyTail {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6512⟩
      (⟨288⟩ :: ⟨356⟩ :: ⟨4⟩ :: ⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ ::
        ⟨192⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem1 self o toWord value) (UInt256.ofNat 12) o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6575⟩
      (⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ :: ⟨192⟩ ::
        UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) o acc k' C' := by
  have r1 := uniswapV2Pair_block_6512_taken (by rd_stack) (by decide) h
  have r2 := uniswapV2Pair_seg_6543_6575 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad ⟨288⟩ (skimSafeTransferCallMem1 self o toWord value) =
      skimSafeTransferTailSourceWord self o toWord value from
      skimSafeTransferCallMem1_mload288 self toWord value ho32 hoSize,
    show memLoad ⟨356⟩ (skimSafeTransferCallMem1 self o toWord value) = ⟨0⟩ from
      skimSafeTransferCallMem1_mload356 self toWord value ho32 hoSize] at r2
  exact ⟨_, _, r2⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferBuiltToCall {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6575⟩
      (⟨68⟩ :: ⟨224⟩ :: ⟨292⟩ :: ⟨292⟩ :: ⟨192⟩ ::
        UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ gasArg k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6594⟩
      (gasArg :: UInt256.land token solcAddrMask :: ⟨0⟩ :: ⟨292⟩ :: ⟨68⟩ ::
        ⟨292⟩ :: ⟨0⟩ :: ⟨360⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ ::
        ⟨0⟩ :: value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) o acc k' C' := by
  have r := uniswapV2Pair_seg_6575_6594 (by rd_stack) h
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) (skimSafeTransferCallMem2 self o toWord value) = ⟨292⟩ from
      skimSafeTransferCallMem2_mload64 self toWord value ho32 hoSize] at r
  exact ⟨_, _, _, r⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferCallMade {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel gasArg : UInt256}
    {o : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6594⟩
      (gasArg :: UInt256.land token solcAddrMask :: ⟨0⟩ :: ⟨292⟩ :: ⟨68⟩ ::
        ⟨292⟩ :: ⟨0⟩ :: ⟨360⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ ::
        ⟨0⟩ :: value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) o σ k C)
    (hdepth : ee.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (out : ByteArray) (A_in : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, out) =
          Ethereum.EVM.Θ fork σ A_in
            (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner))
            (AccountAddress.ofUInt256 (UInt256.land token solcAddrMask))
            (toExecute fork σ (AccountAddress.ofUInt256 (UInt256.land token solcAddrMask)))
            callGas ⟨0⟩ ⟨0⟩
            ((skimSafeTransferCallMem2 self o toWord value).readWithPadding 292 68)
            (ee.depth + 1) ee.block ee.tx ee.perm)
      ∧ RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
          ((if z then ⟨1⟩ else ⟨0⟩) :: ⟨360⟩ ::
            UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
            value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
            sel :: [])
          (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out σ' k' C'
      ∧ out.size < UInt256.size := by
  obtain ⟨σ', z, out, A_in, callGas, k', C', hΘ, rd6595, houtSize⟩ :=
    h.call (by skim_nd) hdepth (by evm_ov)
  refine ⟨σ', z, out, A_in, callGas, k', C', ?_, ?_, houtSize⟩
  · simpa using! hΘ
  · have hlen :
        (min (⟨0⟩ : UInt256) (UInt256.ofNat out.size)).toNat = 0 := by
      have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat out.size := by
        show (0 : Nat) ≤ (UInt256.ofNat out.size).val.val
        exact Nat.zero_le _
      simp [min, hle]
    have haw :
        UInt256.ofNat
          (MachineState.M
            (MachineState.M (UInt256.ofNat 13).toNat (⟨292⟩ : UInt256).toNat
              (⟨68⟩ : UInt256).toNat)
            (⟨292⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
          UInt256.ofNat 13 := by
      skim_nd
    rw [hlen, byteArray_write_len_zero, haw] at rd6595
    exact rd6595

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferEntryToCallMade {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6370⟩
      (value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (balanceOfThisStaticcallMem self o) balanceOfThisStaticcallActiveWords o σ k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hdepth : ee.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (out : ByteArray) (A_in : Substate) (callGas gasArg : UInt256)
      (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, out) =
          Ethereum.EVM.Θ fork σ A_in
            (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner))
            (AccountAddress.ofUInt256 (UInt256.land token solcAddrMask))
            (toExecute fork σ (AccountAddress.ofUInt256 (UInt256.land token solcAddrMask)))
            callGas ⟨0⟩ ⟨0⟩
            ((skimSafeTransferCallMem2 self o toWord value).readWithPadding 292 68)
            (ee.depth + 1) ee.block ee.tx ee.perm)
      ∧ RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
          ((if z then ⟨1⟩ else ⟨0⟩) :: ⟨360⟩ ::
            UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
            value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
            sel :: [])
          (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out
          σ' k' C'
      ∧ out.size < UInt256.size := by
  obtain ⟨_, _, rd6466⟩ :=
    RD.uniswapSkimSafeTransferEntryToCopySetup h ho32 hoSize
  obtain ⟨_, _, rd6491⟩ :=
    RD.uniswapSkimSafeTransferCopySetupToSelectorPatch rd6466 ho32 hoSize
  obtain ⟨_, _, rd6512⟩ :=
    RD.uniswapSkimSafeTransferSelectorPatchToCopyLoop rd6491 ho32 hoSize
  obtain ⟨_, _, rd6512a⟩ :=
    RD.uniswapSkimSafeTransferCopyLoopFirst rd6512 ho32 hoSize
  obtain ⟨_, _, rd6512b⟩ :=
    RD.uniswapSkimSafeTransferCopyLoopSecond rd6512a ho32 hoSize
  obtain ⟨_, _, rd6575⟩ :=
    RD.uniswapSkimSafeTransferCopyTail rd6512b ho32 hoSize
  obtain ⟨gasArg, _, _, rd6594⟩ :=
    RD.uniswapSkimSafeTransferBuiltToCall rd6575 ho32 hoSize
  obtain ⟨σ', z, out, A_in, callGas, k', C', hΘ, rd6595, houtSize⟩ :=
    RD.uniswapSkimSafeTransferCallMade rd6594 hdepth
  exact ⟨σ', z, out, A_in, callGas, gasArg, k', C', hΘ, rd6595, houtSize⟩

def skimSafeTransferReturnDataRounded (out : ByteArray) : UInt256 :=
  UInt256.land (UInt256.add (UInt256.ofNat out.size) ⟨63⟩) (UInt256.lnot ⟨31⟩)

def skimSafeTransferReturnDataPtr (out : ByteArray) : UInt256 :=
  (⟨292⟩ : UInt256) + skimSafeTransferReturnDataRounded out

def skimSafeTransferReturnDataPtrMem
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) (out : ByteArray) :
    ByteArray :=
  (UInt256.toByteArray (skimSafeTransferReturnDataPtr out)).write 0
    (skimSafeTransferCallMem2 self o toWord value) 64 32

def skimSafeTransferReturnDataSizeMem
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) (out : ByteArray) :
    ByteArray :=
  (UInt256.toByteArray (UInt256.ofNat out.size)).write 0
    (skimSafeTransferReturnDataPtrMem self o toWord value out) 292 32

def skimSafeTransferReturnDataMem
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) (out : ByteArray) :
    ByteArray :=
  out.write 0 (skimSafeTransferReturnDataSizeMem self o toWord value out) 324 out.size

def skimSafeTransferReturnDataActiveWords (out : ByteArray) : UInt256 :=
  UInt256.ofNat (MachineState.M (UInt256.ofNat 13).toNat 324 out.size)

theorem skimSafeTransferReturnDataRounded_le (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    (skimSafeTransferReturnDataRounded out).toNat ≤ out.size + 63 := by
  unfold skimSafeTransferReturnDataRounded UInt256.land UInt256.toNat
  refine le_trans (show
      (Fin.land ((UInt256.ofNat out.size + ⟨63⟩ : UInt256).val)
        (UInt256.lnot ⟨31⟩).val).val ≤
        ((UInt256.ofNat out.size + ⟨63⟩ : UInt256).val).val from by
      simp [Fin.land]
      exact le_trans (Nat.mod_le _ _) (by
        refine Nat.le_of_testBit fun i hi => ?_
        change (((UInt256.ofNat out.size + ⟨63⟩ : UInt256).val.val &&&
            (UInt256.lnot ⟨31⟩).val.val).testBit i = true) at hi
        rw [Nat.testBit_and] at hi
        simp only [Bool.and_eq_true] at hi
        exact hi.1)) ?_
  change ((UInt256.ofNat out.size + ⟨63⟩ : UInt256).toNat) ≤ out.size + 63
  rw [uadd_toNat]
  have hof : (UInt256.ofNat out.size).toNat = out.size := by
    exact UInt256.toNat_ofNat_of_lt (by
      have hpow : 2 ^ 255 < UInt256.size := by norm_num [UInt256.size]
      omega)
  rw [hof]
  exact Nat.mod_le _ _

theorem skimSafeTransferReturnDataPtr_toNat_le (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    (skimSafeTransferReturnDataPtr out).toNat ≤ 355 + out.size := by
  have hround := skimSafeTransferReturnDataRounded_le out houtSize
  unfold skimSafeTransferReturnDataPtr
  rw [uadd_toNat]
  have hlt :
      (⟨292⟩ : UInt256).toNat + (skimSafeTransferReturnDataRounded out).toNat <
        UInt256.size := by
    have hpow : 2 ^ 255 + 355 < UInt256.size := by norm_num [UInt256.size]
    rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide]
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide]
  omega

theorem skimSafeTransferReturnDataPtr_toNat_ge (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    96 ≤ (skimSafeTransferReturnDataPtr out).toNat := by
  unfold skimSafeTransferReturnDataPtr
  rw [uadd_toNat]
  have hroundLe :=
    skimSafeTransferReturnDataRounded_le out houtSize
  have hlt :
      (⟨292⟩ : UInt256).toNat + (skimSafeTransferReturnDataRounded out).toNat <
        UInt256.size := by
    have hpow : 2 ^ 255 + 355 < UInt256.size := by norm_num [UInt256.size]
    rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide]
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide]
  omega

theorem skimSafeTransferReturnDataPtrMem_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferReturnDataPtrMem self o toWord value out).size = 388 := by
  unfold skimSafeTransferReturnDataPtrMem
  rw [write32_eq _ _ 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; omega)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract,
    skimSafeTransferCallMem2_size self toWord value ho32 hoSize, toByteArray_size]
  omega

theorem skimSafeTransferReturnDataSizeMem_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferReturnDataSizeMem self o toWord value out).size = 388 := by
  unfold skimSafeTransferReturnDataSizeMem
  rw [write32_eq _ _ 292 (by rw [toByteArray_size])
      (by rw [skimSafeTransferReturnDataPtrMem_size self toWord value out ho32 hoSize]; omega)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract,
    skimSafeTransferReturnDataPtrMem_size self toWord value out ho32 hoSize, toByteArray_size]
  omega

theorem skimSafeTransferReturnDataPtrMem_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferReturnDataPtrMem self o toWord value out).readWithPadding 64 32 =
      UInt256.toByteArray (skimSafeTransferReturnDataPtr out) := by
  unfold skimSafeTransferReturnDataPtrMem
  rw [write32_read_back _ _ 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; omega)]
  rw [show (UInt256.toByteArray (skimSafeTransferReturnDataPtr out)).extract 0 32 =
      UInt256.toByteArray (skimSafeTransferReturnDataPtr out) by
    rw [show 32 = (UInt256.toByteArray (skimSafeTransferReturnDataPtr out)).size by
      rw [toByteArray_size]]
    exact byteArray_extract_self _]

theorem skimSafeTransferReturnDataSizeMem_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferReturnDataSizeMem self o toWord value out).readWithPadding 64 32 =
      UInt256.toByteArray (skimSafeTransferReturnDataPtr out) := by
  unfold skimSafeTransferReturnDataSizeMem
  rw [write32_read_below _ _ 292 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferReturnDataPtrMem_size self toWord value out ho32 hoSize]; omega)
      (by omega)]
  exact skimSafeTransferReturnDataPtrMem_read64 self toWord value out ho32 hoSize

theorem skimSafeTransferReturnDataSizeMem_read292
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (houtSize : out.size < UInt256.size) :
    (skimSafeTransferReturnDataSizeMem self o toWord value out).readWithPadding 292 32 =
      UInt256.toByteArray (UInt256.ofNat out.size) := by
  unfold skimSafeTransferReturnDataSizeMem
  rw [write32_read_back _ _ 292 (by rw [toByteArray_size])
      (by rw [skimSafeTransferReturnDataPtrMem_size self toWord value out ho32 hoSize]; omega)]
  rw [show (UInt256.toByteArray (UInt256.ofNat out.size)).extract 0 32 =
      UInt256.toByteArray (UInt256.ofNat out.size) by
    rw [show 32 = (UInt256.toByteArray (UInt256.ofNat out.size)).size by
      rw [toByteArray_size]]
    exact byteArray_extract_self _]

theorem skimSafeTransferReturnDataMem_read292
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (houtNe : out.size ≠ 0) (houtSize : out.size < UInt256.size) :
    (skimSafeTransferReturnDataMem self o toWord value out).readWithPadding 292 32 =
      UInt256.toByteArray (UInt256.ofNat out.size) := by
  unfold skimSafeTransferReturnDataMem
  by_cases hin :
      324 + out.size ≤
        (skimSafeTransferReturnDataSizeMem self o toWord value out).size
  · rw [write_read_below_gen out
      (skimSafeTransferReturnDataSizeMem self o toWord value out)
      324 out.size 292 houtNe le_rfl hin (by omega)]
    exact skimSafeTransferReturnDataSizeMem_read292 self toWord value out ho32 hoSize houtSize
  · have hbase :
        (skimSafeTransferReturnDataSizeMem self o toWord value out).size = 388 :=
      skimSafeTransferReturnDataSizeMem_size self toWord value out ho32 hoSize
    have hext :
        (skimSafeTransferReturnDataSizeMem self o toWord value out).size <
          324 + out.size := by omega
    rw [write_eq_gen_extend out
      (skimSafeTransferReturnDataSizeMem self o toWord value out)
      324 out.size houtNe le_rfl (by rw [hbase]; omega) hext]
    rw [readWithPadding_eq_extract _ 292 (by
      rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
      omega)]
    rw [extract_append_left _ _ 292 324 (by
      rw [ByteArray.size_extract]
      omega)]
    rw [extract_prefix _ 324 292 324 (by omega)]
    rw [← readWithPadding_eq_extract
      (skimSafeTransferReturnDataSizeMem self o toWord value out) 292 (by rw [hbase]; omega)]
    exact skimSafeTransferReturnDataSizeMem_read292 self toWord value out ho32 hoSize houtSize

theorem skimSafeTransferReturnDataMem_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (houtNe : out.size ≠ 0) :
    (skimSafeTransferReturnDataMem self o toWord value out).readWithPadding 64 32 =
      UInt256.toByteArray (skimSafeTransferReturnDataPtr out) := by
  unfold skimSafeTransferReturnDataMem
  by_cases hin :
      324 + out.size ≤
        (skimSafeTransferReturnDataSizeMem self o toWord value out).size
  · rw [write_read_below_gen out
      (skimSafeTransferReturnDataSizeMem self o toWord value out)
      324 out.size 64 houtNe le_rfl hin (by omega)]
    exact skimSafeTransferReturnDataSizeMem_read64 self toWord value out ho32 hoSize
  · have hbase :
        (skimSafeTransferReturnDataSizeMem self o toWord value out).size = 388 :=
      skimSafeTransferReturnDataSizeMem_size self toWord value out ho32 hoSize
    have hext :
        (skimSafeTransferReturnDataSizeMem self o toWord value out).size <
          324 + out.size := by
      omega
    rw [write_eq_gen_extend out
      (skimSafeTransferReturnDataSizeMem self o toWord value out)
      324 out.size houtNe le_rfl (by rw [hbase]; omega) hext]
    rw [readWithPadding_eq_extract _ 64 (by
      rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
      omega)]
    rw [extract_append_left _ _ 64 96 (by
      rw [ByteArray.size_extract]
      omega)]
    rw [extract_prefix _ 324 64 96 (by omega)]
    rw [← readWithPadding_eq_extract
      (skimSafeTransferReturnDataSizeMem self o toWord value out) 64 (by rw [hbase]; omega)]
    exact skimSafeTransferReturnDataSizeMem_read64 self toWord value out ho32 hoSize

theorem skimSafeTransferReturnDataActiveWords_toNat_ge (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    13 ≤ (skimSafeTransferReturnDataActiveWords out).toNat := by
  unfold skimSafeTransferReturnDataActiveWords
  have hmul := skimSafeTransferReturnDataActiveWords_M_mul32_lt out houtSize
  have hMlt : MachineState.M (UInt256.ofNat 13).toNat 324 out.size < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  rw [show (UInt256.ofNat 13).toNat = 13 from by decide]
  unfold MachineState.M
  split
  · norm_num
  · exact Nat.le_max_left _ _

theorem skimSafeTransferReturnDataActiveWords_mul32_lt (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    (skimSafeTransferReturnDataActiveWords out).toNat * 32 < UInt256.size := by
  unfold skimSafeTransferReturnDataActiveWords
  have hmul := skimSafeTransferReturnDataActiveWords_M_mul32_lt out houtSize
  have hMlt : MachineState.M (UInt256.ofNat 13).toNat 324 out.size < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  exact hmul

theorem skimSafeTransferReturnDataActiveWords_mload64_haw (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    ¬ (⟨64⟩ : UInt256) ≥ skimSafeTransferReturnDataActiveWords out * ⟨32⟩ := by
  intro h
  have hle :
      (skimSafeTransferReturnDataActiveWords out * ⟨32⟩).toNat ≤
        (⟨64⟩ : UInt256).toNat := h
  rw [u256_mul_op_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
    Nat.mod_eq_of_lt (skimSafeTransferReturnDataActiveWords_mul32_lt out houtSize),
    show (⟨64⟩ : UInt256).toNat = 64 from by decide] at hle
  have hge := skimSafeTransferReturnDataActiveWords_toNat_ge out houtSize
  omega

theorem skimSafeTransferReturnDataMem_mload64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (skimSafeTransferReturnDataMem self o toWord value out).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferReturnDataMem self o toWord value out).readWithPadding
          (⟨64⟩ : UInt256).toNat 32))) =
      skimSafeTransferReturnDataPtr out := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := skimSafeTransferReturnDataPtr out)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      unfold skimSafeTransferReturnDataMem
      by_cases hin :
          324 + out.size ≤
            (skimSafeTransferReturnDataSizeMem self o toWord value out).size
      · rw [write_eq_gen out
          (skimSafeTransferReturnDataSizeMem self o toWord value out)
          324 out.size houtNe le_rfl hin]
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract]
        omega
      · have hbase :
            (skimSafeTransferReturnDataSizeMem self o toWord value out).size = 388 :=
          skimSafeTransferReturnDataSizeMem_size self toWord value out ho32 hoSize
        have hext :
            (skimSafeTransferReturnDataSizeMem self o toWord value out).size <
              324 + out.size := by omega
        rw [write_eq_gen_extend out
          (skimSafeTransferReturnDataSizeMem self o toWord value out)
          324 out.size houtNe le_rfl (by rw [hbase]; omega) hext]
        rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
        omega)
    (by
      simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
        skimSafeTransferReturnDataMem_read64 self toWord value out ho32 hoSize houtNe)

theorem skimSafeTransferReturnDataActiveWords_mload292_haw (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    ¬ (⟨292⟩ : UInt256) ≥ skimSafeTransferReturnDataActiveWords out * ⟨32⟩ := by
  intro h
  have hle :
      (skimSafeTransferReturnDataActiveWords out * ⟨32⟩).toNat ≤
        (⟨292⟩ : UInt256).toNat := h
  rw [u256_mul_op_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
    Nat.mod_eq_of_lt (skimSafeTransferReturnDataActiveWords_mul32_lt out houtSize),
    show (⟨292⟩ : UInt256).toNat = 292 from by decide] at hle
  have hge := skimSafeTransferReturnDataActiveWords_toNat_ge out houtSize
  omega

theorem skimSafeTransferReturnDataActiveWords_mload292_same (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    UInt256.ofNat
        (MachineState.M (skimSafeTransferReturnDataActiveWords out).toNat
          (⟨292⟩ : UInt256).toNat 32) =
      skimSafeTransferReturnDataActiveWords out := by
  have hM :
      MachineState.M (skimSafeTransferReturnDataActiveWords out).toNat
          (⟨292⟩ : UInt256).toNat 32 =
        (skimSafeTransferReturnDataActiveWords out).toNat := by
    rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide]
    simp [MachineState.M]
    have hge := skimSafeTransferReturnDataActiveWords_toNat_ge out houtSize
    omega
  rw [hM]
  exact u256_ofNat_toNat _

theorem skimSafeTransferReturnDataMem_mload292
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255) :
    (if (⟨292⟩ : UInt256).toNat ≥
          (skimSafeTransferReturnDataMem self o toWord value out).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferReturnDataMem self o toWord value out).readWithPadding
          (⟨292⟩ : UInt256).toNat 32))) =
      UInt256.ofNat out.size := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨292⟩ : UInt256))
    (v := UInt256.ofNat out.size)
    (by
      rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide]
      unfold skimSafeTransferReturnDataMem
      by_cases hin :
          324 + out.size ≤
            (skimSafeTransferReturnDataSizeMem self o toWord value out).size
      · rw [write_eq_gen out
          (skimSafeTransferReturnDataSizeMem self o toWord value out)
          324 out.size houtNe le_rfl hin]
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract]
        omega
      · have hbase :
            (skimSafeTransferReturnDataSizeMem self o toWord value out).size = 388 :=
          skimSafeTransferReturnDataSizeMem_size self toWord value out ho32 hoSize
        have hext :
            (skimSafeTransferReturnDataSizeMem self o toWord value out).size <
              324 + out.size := by omega
        rw [write_eq_gen_extend out
          (skimSafeTransferReturnDataSizeMem self o toWord value out)
          324 out.size houtNe le_rfl (by rw [hbase]; omega) hext]
        rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
        omega)
    (by
      simpa [show (⟨292⟩ : UInt256).toNat = 292 from by decide] using
        skimSafeTransferReturnDataMem_read292 self toWord value out ho32 hoSize houtNe
          (lt_size_of_lt_sign houtSize))

theorem skimSafeTransferReturnDataMem_mload324
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < 2 ^ 255) :
    (if (⟨324⟩ : UInt256).toNat ≥
          (skimSafeTransferReturnDataMem self o toWord value out).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferReturnDataMem self o toWord value out).readWithPadding
          (⟨324⟩ : UInt256).toNat 32))) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) := by
  rw [if_neg]
  · rw [show (⟨324⟩ : UInt256).toNat = 324 from by decide]
    let base := skimSafeTransferReturnDataSizeMem self o toWord value out
    have hbase : base.size = 388 :=
      skimSafeTransferReturnDataSizeMem_size self toWord value out ho32 hoSize
    unfold skimSafeTransferReturnDataMem
    change UInt256.ofNat
        (fromByteArrayBigEndian ((out.write 0 base 324 out.size).readWithPadding 324 32)) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32))
    by_cases hin : 324 + out.size ≤ base.size
    · rw [write_eq_gen out base 324 out.size (by omega) le_rfl hin]
      rw [ByteArray.append_assoc]
      rw [readWithPadding_eq_extract _ 324 (by
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract]
        omega)]
      rw [extract_append_right_window _ _ 324 356 (by
        rw [ByteArray.size_extract]
        omega)]
      rw [show (base.extract 0 324).size = 324 by
        rw [ByteArray.size_extract, hbase]
        omega]
      rw [Nat.sub_self, show 356 - 324 = 32 by omega]
      rw [extract_append_left _ _ 0 32 (by
        rw [ByteArray.size_extract]
        omega)]
      rw [extract_prefix _ out.size 0 32 (by omega)]
    · have hext : base.size < 324 + out.size := by omega
      rw [write_eq_gen_extend out base 324 out.size (by omega) le_rfl (by rw [hbase]; omega)
          hext]
      rw [readWithPadding_eq_extract _ 324 (by
        rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
        omega)]
      rw [extract_append_right_window _ _ 324 356 (by
        rw [ByteArray.size_extract, hbase]
        omega)]
      rw [show (base.extract 0 324).size = 324 by
        rw [ByteArray.size_extract, hbase]
        omega]
      rw [Nat.sub_self, show 356 - 324 = 32 by omega]
      rw [extract_prefix _ out.size 0 32 (by omega)]
  · rw [show (⟨324⟩ : UInt256).toNat = 324 from by decide]
    unfold skimSafeTransferReturnDataMem
    by_cases hin :
        324 + out.size ≤
          (skimSafeTransferReturnDataSizeMem self o toWord value out).size
    · rw [write_eq_gen out (skimSafeTransferReturnDataSizeMem self o toWord value out)
        324 out.size (by omega) le_rfl hin]
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
        ByteArray.size_extract, ByteArray.size_extract]
      omega
    · have hbase :
          (skimSafeTransferReturnDataSizeMem self o toWord value out).size = 388 :=
        skimSafeTransferReturnDataSizeMem_size self toWord value out ho32 hoSize
      have hext :
          (skimSafeTransferReturnDataSizeMem self o toWord value out).size <
            324 + out.size := by omega
      rw [write_eq_gen_extend out
        (skimSafeTransferReturnDataSizeMem self o toWord value out)
        324 out.size (by omega) le_rfl (by rw [hbase]; omega) hext]
      rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
      omega

theorem skimSafeTransferReturnDataActiveWords_mload324_same (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    UInt256.ofNat
        (MachineState.M (skimSafeTransferReturnDataActiveWords out).toNat
          (⟨324⟩ : UInt256).toNat 32) =
      skimSafeTransferReturnDataActiveWords out := by
  have hM :
      MachineState.M (skimSafeTransferReturnDataActiveWords out).toNat
          (⟨324⟩ : UInt256).toNat 32 =
        (skimSafeTransferReturnDataActiveWords out).toNat := by
    rw [show (⟨324⟩ : UInt256).toNat = 324 from by decide]
    simp [MachineState.M]
    have hge := skimSafeTransferReturnDataActiveWords_toNat_ge out houtSize
    omega
  rw [hM]
  exact u256_ofNat_toNat _

end UniswapV2Pair
