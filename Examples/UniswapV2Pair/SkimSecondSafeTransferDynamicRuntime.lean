import Examples.UniswapV2Pair.SkimSecondSafeTransferRuntime
import Examples.UniswapV2Pair.SkimSafeTransferReturn
import Examples.UniswapV2Pair.RuntimeBlocks_005
import Examples.UniswapV2Pair.RuntimeBlocks_022

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

theorem skimSecondSafeTransferReturnDataActiveWords_M_mul32_lt (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    MachineState.M (UInt256.ofNat 18).toNat 488 out.size * 32 < UInt256.size := by
  rw [show (UInt256.ofNat 18).toNat = 18 from by decide]
  unfold MachineState.M
  split
  · norm_num [UInt256.size]
  · by_cases hle : 18 ≤ (488 + out.size + 31) / 32
    · rw [Nat.max_eq_right hle]
      have hdiv : ((488 + out.size + 31) / 32) * 32 ≤ 488 + out.size + 31 :=
        Nat.div_mul_le_self _ _
      have hcap : 2 ^ 255 + 519 < UInt256.size := by norm_num [UInt256.size]
      omega
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]
      norm_num [UInt256.size]

theorem skimSecondSafeTransferReturnDataHugeCopyMemCost_gt_g (g : Sat256) (out : ByteArray)
    (hhi : 2 ^ 255 ≤ out.size) (hlo : out.size < UInt256.size) :
    g.toNat <
      Cₘ (UInt256.ofNat (MachineState.M (UInt256.ofNat 18).toNat 488 out.size)) -
        Cₘ (UInt256.ofNat 18) := by
  let M := MachineState.M (UInt256.ofNat 18).toNat 488 out.size
  have hMge : 2 ^ 250 ≤ M := by
    simp only [M]
    rw [show (UInt256.ofNat 18).toNat = 18 from by decide]
    unfold MachineState.M
    split
    · omega
    · apply le_trans ?_ (Nat.le_max_right _ _)
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      norm_num
      omega
  have hMlt : M < UInt256.size := by
    simp only [M]
    rw [show (UInt256.ofNat 18).toNat = 18 from by decide]
    unfold MachineState.M
    split
    · norm_num [UInt256.size]
    · apply max_lt
      · norm_num [UInt256.size]
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        norm_num [UInt256.size] at hlo ⊢
        omega
  have hdivLower : 2 ^ 491 ≤ M * M / 512 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hMM : (2 ^ 250) * (2 ^ 250) ≤ M * M := Nat.mul_le_mul hMge hMge
    have hpow : (2 ^ 491) * 512 = (2 ^ 250) * (2 ^ 250) := by decide
    rwa [hpow]
  have hbig :
      UInt256.size + Cₘ (UInt256.ofNat 18) <
        Cₘ (UInt256.ofNat M) := by
    rw [show Cₘ (UInt256.ofNat 18) = 54 from by decide]
    rw [Cₘ, UInt256.toNat_ofNat_of_lt hMlt]
    simp only [GasConstants.Gmemory, Cₘ.QuadraticCeofficient]
    have hpow : UInt256.size + 54 < 2 ^ 491 := by decide
    omega
  have hg : g.toNat < UInt256.size := g.isLt
  have hcost :
      UInt256.size <
        Cₘ (UInt256.ofNat M) - Cₘ (UInt256.ofNat 18) := by
    omega
  simpa [M] using lt_trans hg hcost

end UniswapV2Pair

end

namespace UniswapV2Pair

/-! ## Dynamic second `_safeTransfer` return-data tails -/


theorem skimSecondSafeTransferReturnDataActiveWords_toNat_ge (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    18 ≤ (skimSecondSafeTransferReturnDataActiveWords out).toNat := by
  unfold skimSecondSafeTransferReturnDataActiveWords
  have hmul := skimSecondSafeTransferReturnDataActiveWords_M_mul32_lt out houtSize
  have hMlt : MachineState.M (UInt256.ofNat 18).toNat 488 out.size < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  rw [show (UInt256.ofNat 18).toNat = 18 from by decide]
  unfold MachineState.M
  split
  · norm_num
  · exact Nat.le_max_left _ _

theorem skimSecondSafeTransferReturnDataActiveWords_mul32_lt (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    (skimSecondSafeTransferReturnDataActiveWords out).toNat * 32 < UInt256.size := by
  unfold skimSecondSafeTransferReturnDataActiveWords
  have hmul := skimSecondSafeTransferReturnDataActiveWords_M_mul32_lt out houtSize
  have hMlt : MachineState.M (UInt256.ofNat 18).toNat 488 out.size < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  exact hmul

theorem skimSecondSafeTransferReturnDataActiveWords_mload64_haw (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    ¬ (⟨64⟩ : UInt256) ≥ skimSecondSafeTransferReturnDataActiveWords out * ⟨32⟩ := by
  intro h
  have hle :
      (skimSecondSafeTransferReturnDataActiveWords out * ⟨32⟩).toNat ≤
        (⟨64⟩ : UInt256).toNat := h
  rw [u256_mul_op_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
    Nat.mod_eq_of_lt (skimSecondSafeTransferReturnDataActiveWords_mul32_lt out houtSize),
    show (⟨64⟩ : UInt256).toNat = 64 from by decide] at hle
  have hge := skimSecondSafeTransferReturnDataActiveWords_toNat_ge out houtSize
  omega

theorem skimSecondSafeTransferReturnDataMem_mload64
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out2 : ByteArray}
    (value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out).readWithPadding
          (⟨64⟩ : UInt256).toNat 32))) =
      skimSecondSafeTransferReturnDataPtr out := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := skimSecondSafeTransferReturnDataPtr out)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      unfold skimSecondSafeTransferReturnDataMem
      by_cases hin :
          488 + out.size ≤
            (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size
      · rw [write_eq_gen out
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out)
          488 out.size houtNe le_rfl hin]
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract]
        omega
      · have hbase :
            (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size = 552 :=
          skimSecondSafeTransferReturnDataSizeMem_size self toWord prevValue value out ho32 hoSize hout2_32 hout2Size
        have hext :
            (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size <
              488 + out.size := by omega
        rw [write_eq_gen_extend out
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out)
          488 out.size houtNe le_rfl (by rw [hbase]; omega) hext]
        rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
        omega)
    (by
      simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
        skimSecondSafeTransferReturnDataMem_read64 self toWord prevValue value out ho32 hoSize hout2_32 hout2Size houtNe)

theorem skimSecondSafeTransferReturnDataActiveWords_mload456_haw (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    ¬ (⟨456⟩ : UInt256) ≥ skimSecondSafeTransferReturnDataActiveWords out * ⟨32⟩ := by
  intro h
  have hle :
      (skimSecondSafeTransferReturnDataActiveWords out * ⟨32⟩).toNat ≤
        (⟨456⟩ : UInt256).toNat := h
  rw [u256_mul_op_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
    Nat.mod_eq_of_lt (skimSecondSafeTransferReturnDataActiveWords_mul32_lt out houtSize),
    show (⟨456⟩ : UInt256).toNat = 456 from by decide] at hle
  have hge := skimSecondSafeTransferReturnDataActiveWords_toNat_ge out houtSize
  omega

theorem skimSecondSafeTransferReturnDataActiveWords_mload456_same (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    UInt256.ofNat
        (MachineState.M (skimSecondSafeTransferReturnDataActiveWords out).toNat
          (⟨456⟩ : UInt256).toNat 32) =
      skimSecondSafeTransferReturnDataActiveWords out := by
  have hM :
      MachineState.M (skimSecondSafeTransferReturnDataActiveWords out).toNat
          (⟨456⟩ : UInt256).toNat 32 =
        (skimSecondSafeTransferReturnDataActiveWords out).toNat := by
    rw [show (⟨456⟩ : UInt256).toNat = 456 from by decide]
    simp [MachineState.M]
    have hge := skimSecondSafeTransferReturnDataActiveWords_toNat_ge out houtSize
    omega
  rw [hM]
  exact u256_ofNat_toNat _

theorem skimSecondSafeTransferReturnDataMem_mload456
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out2 : ByteArray}
    (value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size)
    (houtNe : out.size ≠ 0) :
    (if (⟨456⟩ : UInt256).toNat ≥
          (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out).readWithPadding
          (⟨456⟩ : UInt256).toNat 32))) =
      UInt256.ofNat out.size := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨456⟩ : UInt256))
    (v := UInt256.ofNat out.size)
    (by
      rw [show (⟨456⟩ : UInt256).toNat = 456 from by decide]
      unfold skimSecondSafeTransferReturnDataMem
      by_cases hin :
          488 + out.size ≤
            (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size
      · rw [write_eq_gen out
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out)
          488 out.size houtNe le_rfl hin]
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract]
        omega
      · have hbase :
            (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size = 552 :=
          skimSecondSafeTransferReturnDataSizeMem_size self toWord prevValue value out ho32 hoSize hout2_32 hout2Size
        have hext :
            (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size <
              488 + out.size := by omega
        rw [write_eq_gen_extend out
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out)
          488 out.size houtNe le_rfl (by rw [hbase]; omega) hext]
        rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
        omega)
    (by
      simpa [show (⟨456⟩ : UInt256).toNat = 456 from by decide] using
        skimSecondSafeTransferReturnDataMem_read456 self toWord prevValue value out ho32 hoSize hout2_32 hout2Size houtNe)

theorem skimSecondSafeTransferReturnDataMem_mload488
    (self : UInt256) {o : ByteArray} (toWord prevValue : UInt256) {out2 : ByteArray}
    (value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < 2 ^ 255) :
    (if (⟨488⟩ : UInt256).toNat ≥
          (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out).size
 then
      ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out).readWithPadding
          (⟨488⟩ : UInt256).toNat 32))) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) := by
  rw [if_neg]
  · rw [show (⟨488⟩ : UInt256).toNat = 488 from by decide]
    let base := skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out
    have hbase : base.size = 552 :=
      skimSecondSafeTransferReturnDataSizeMem_size self toWord prevValue value out ho32 hoSize hout2_32 hout2Size
    unfold skimSecondSafeTransferReturnDataMem
    change UInt256.ofNat
        (fromByteArrayBigEndian ((out.write 0 base 488 out.size).readWithPadding 488 32)) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32))
    by_cases hin : 488 + out.size ≤ base.size
    · rw [write_eq_gen out base 488 out.size (by omega) le_rfl hin]
      rw [ByteArray.append_assoc]
      rw [readWithPadding_eq_extract _ 488 (by
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract]
        omega)]
      rw [extract_append_right_window _ _ 488 520 (by
        rw [ByteArray.size_extract]
        omega)]
      rw [show (base.extract 0 488).size = 488 by
        rw [ByteArray.size_extract, hbase]
        omega]
      rw [Nat.sub_self, show 520 - 488 = 32 by omega]
      rw [extract_append_left _ _ 0 32 (by
        rw [ByteArray.size_extract]
        omega)]
      rw [extract_prefix _ out.size 0 32 (by omega)]
    · have hext : base.size < 488 + out.size := by omega
      rw [write_eq_gen_extend out base 488 out.size (by omega) le_rfl (by rw [hbase]; omega)
          hext]
      rw [readWithPadding_eq_extract _ 488 (by
        rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
        omega)]
      rw [extract_append_right_window _ _ 488 520 (by
        rw [ByteArray.size_extract, hbase]
        omega)]
      rw [show (base.extract 0 488).size = 488 by
        rw [ByteArray.size_extract, hbase]
        omega]
      rw [Nat.sub_self, show 520 - 488 = 32 by omega]
      rw [extract_prefix _ out.size 0 32 (by omega)]
  · rw [show (⟨488⟩ : UInt256).toNat = 488 from by decide]
    unfold skimSecondSafeTransferReturnDataMem
    by_cases hin :
        488 + out.size ≤
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size
    · rw [write_eq_gen out (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out)
        488 out.size (by omega) le_rfl hin]
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
        ByteArray.size_extract, ByteArray.size_extract]
      omega
    · have hbase :
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size = 552 :=
        skimSecondSafeTransferReturnDataSizeMem_size self toWord prevValue value out ho32 hoSize hout2_32 hout2Size
      have hext :
          (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out).size <
            488 + out.size := by omega
      rw [write_eq_gen_extend out
        (skimSecondSafeTransferReturnDataSizeMem self o toWord prevValue out2 value out)
        488 out.size (by omega) le_rfl (by rw [hbase]; omega) hext]
      rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract]
      omega

theorem skimSecondSafeTransferReturnDataActiveWords_mload488_same (out : ByteArray)
    (houtSize : out.size < 2 ^ 255) :
    UInt256.ofNat
        (MachineState.M (skimSecondSafeTransferReturnDataActiveWords out).toNat
          (⟨488⟩ : UInt256).toNat 32) =
      skimSecondSafeTransferReturnDataActiveWords out := by
  have hM :
      MachineState.M (skimSecondSafeTransferReturnDataActiveWords out).toNat
          (⟨488⟩ : UInt256).toNat 32 =
        (skimSecondSafeTransferReturnDataActiveWords out).toNat := by
    rw [show (⟨488⟩ : UInt256).toNat = 488 from by decide]
    simp [MachineState.M]
    have hge := skimSecondSafeTransferReturnDataActiveWords_toNat_ge out houtSize
    omega
  rw [hM]
  exact u256_ofNat_toNat _

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyReturnToCheck {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel status : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (status :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6652⟩
      (⟨456⟩ :: status :: value :: toWord :: token :: ret :: token :: token0 :: toWord ::
        ⟨570⟩ :: sel :: [])
      (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out)
      (skimSecondSafeTransferReturnDataActiveWords out) out σ k' C' := by
  exact RD.uniswapSafeTransferReturnNonemptyReturnToCheck
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
    h houtNe houtSize
    (skimSecondSafeTransferCallMem2_mload64 self toWord prevValue value ho32 hoSize
      hout2_32 hout2Size)
    (by skim_nd)
    (by skim_nd)
    (by
      rw [
        show (UInt256.ofNat out.size + ⟨63⟩) =
          UInt256.add (UInt256.ofNat out.size) ⟨63⟩ from rfl,
        show (⟨456⟩ : UInt256).toNat = 456 from by decide,
        show ((⟨456⟩ : UInt256) + ⟨32⟩).toNat = 488 from by decide]
      rfl)
    (by
      rw [show ((⟨456⟩ : UInt256) + ⟨32⟩).toNat = 488 from by decide]
      rfl)
    (by simp only [List.length_cons, List.length_nil]; omega)


/-! ## Dynamic `_safeTransfer` return-data tails -/


set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyHugeReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel status : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (status :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (hhi : 2 ^ 255 ≤ out.size)
    (houtSize : out.size < UInt256.size)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact RD.uniswapSafeTransferReturnNonemptyHugeReverts
    (base := (⟨456⟩ : UInt256)) (gasMarker := UInt256.ofNat 18)
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
    h houtNe houtSize
    (skimSecondSafeTransferCallMem2_mload64 self toWord prevValue value ho32 hoSize
      hout2_32 hout2Size)
    (by decide)
    (by decide)
    (by
      rw [show (((⟨456⟩ : UInt256) + ⟨32⟩).toNat) = 488 from by decide]
      simpa [skimSecondSafeTransferReturnDataActiveWords] using
        skimSecondSafeTransferReturnDataHugeCopyMemCost_gt_g g out hhi houtSize)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyFailureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨0⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  obtain ⟨_, _, rd6652⟩ :=
    RD.uniswapSkimSecondSafeTransferNonemptyReturnToCheck
      (self := self) (value := value) (toWord := toWord) (token := token)
      (token0 := token0) (ret := ret) (sel := sel) (status := (⟨0⟩ : UInt256))
      h houtNe houtSize ho32 hoSize hout2_32 hout2Size
  exact RD.uniswapSafeTransferReturnNonemptyFailureReverts
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: []) rd6652
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferFailureMessageFrom6697Reverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel status : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6697⟩
      (⟨456⟩ :: status :: value :: toWord :: token :: ret :: token :: token0 :: toWord ::
        ⟨570⟩ :: sel :: [])
      (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out)
      (skimSecondSafeTransferReturnDataActiveWords out) out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact RD.uniswapSafeTransferReturnFailureMessageFrom6697Reverts
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: []) h (by simp)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyTrueStatusToLengthLoaded {g : Sat256}
    {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6676⟩
      (UInt256.ofNat out.size :: ⟨488⟩ :: ⟨456⟩ :: ⟨1⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out)
      (skimSecondSafeTransferReturnDataActiveWords out) out σ k' C' := by
  obtain ⟨_, _, rd6652⟩ :=
    RD.uniswapSkimSecondSafeTransferNonemptyReturnToCheck
      (self := self) (value := value) (toWord := toWord) (token := token)
      (token0 := token0) (ret := ret) (sel := sel) (status := (⟨1⟩ : UInt256))
      h houtNe houtSize ho32 hoSize hout2_32 hout2Size
  exact RD.uniswapSafeTransferReturnNonemptyTrueStatusToLengthLoaded
    (retPtr := (⟨488⟩ : UInt256)) (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
    rd6652 houtNe houtSize
    (skimSecondSafeTransferReturnDataMem_mload456 self toWord prevValue value out
      ho32 hoSize hout2_32 hout2Size houtNe)
    (skimSecondSafeTransferReturnDataActiveWords_mload456_same out houtSize)
    (by skim_nd)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyShortReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (hshort : out.size < 32) (houtSize : out.size < 2 ^ 255)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  obtain ⟨_, _, rd6676⟩ :=
    RD.uniswapSkimSecondSafeTransferNonemptyTrueStatusToLengthLoaded
      h houtNe houtSize ho32 hoSize hout2_32 hout2Size
  exact RD.uniswapSafeTransferReturnNonemptyShortReverts rd6676 hshort houtSize
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyFalseReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (hout32 : 32 ≤ out.size) (houtSize : out.size < 2 ^ 255)
    (hword :
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) = ⟨0⟩)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  obtain ⟨_, _, rd6676⟩ :=
    RD.uniswapSkimSecondSafeTransferNonemptyTrueStatusToLengthLoaded
      h houtNe houtSize ho32 hoSize hout2_32 hout2Size
  exact RD.uniswapSafeTransferReturnNonemptyFalseReverts
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
    rd6676 hout32 houtSize hword
    (skimSecondSafeTransferReturnDataMem_mload488 self toWord prevValue value out
      ho32 hoSize hout2_32 hout2Size hout32 houtSize)
    (skimSecondSafeTransferReturnDataActiveWords_mload488_same out houtSize)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferNonemptyTrueToRet {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (houtNe : out.size ≠ 0) (hout32 : 32 ≤ out.size) (houtSize : out.size < 2 ^ 255)
    (hword :
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) ≠ ⟨0⟩)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret
      (token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSecondSafeTransferReturnDataMem self o toWord prevValue out2 value out)
      (skimSecondSafeTransferReturnDataActiveWords out) out σ k' C' := by
  obtain ⟨_, _, rd6676⟩ :=
    RD.uniswapSkimSecondSafeTransferNonemptyTrueStatusToLengthLoaded
      h houtNe houtSize ho32 hoSize hout2_32 hout2Size
  exact RD.uniswapSafeTransferReturnNonemptyTrueToRet
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
    rd6676 hout32 houtSize hword
    (skimSecondSafeTransferReturnDataMem_mload488 self toWord prevValue value out
      ho32 hoSize hout2_32 hout2Size hout32 houtSize)
    (skimSecondSafeTransferReturnDataActiveWords_mload488_same out houtSize)
    hret
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferEmptyFailureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨0⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value)
      (UInt256.ofNat 18) out σ k C)
    (hout : out.size = 0)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact RD.uniswapSafeTransferEmptyFailureReverts
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: []) h hout
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferEmptyReturnToRet {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 ret sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (hout : out.size = 0)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret
      (token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k' C' := by
  exact RD.uniswapSafeTransferEmptyReturnToRet
    (R := token :: token0 :: toWord :: ⟨570⟩ :: sel :: []) h hout
    (mloadWordValue_of_readWithPadding
      (by rw [skimSecondSafeTransferCallMem2_size self toWord prevValue value ho32 hoSize
        hout2_32 hout2Size]; skim_nd)
      (skimSecondSafeTransferCallMem2_read96_zero self toWord prevValue value ho32 hoSize
        hout2_32 hout2Size))
    (by skim_nd) hret
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondSafeTransferEmptyReturnTo5433 {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord prevValue token token0 sel : UInt256}
    {o out2 out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨524⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ⟨5433⟩ :: token :: token0 :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k C)
    (hout : out.size = 0) (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout2_32 : 32 ≤ out2.size) (hout2Size : out2.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5433⟩
      (token :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSecondSafeTransferCallMem2 self o toWord prevValue out2 value) (UInt256.ofNat 18) out σ k' C' := by
  exact RD.uniswapSkimSecondSafeTransferEmptyReturnToRet h hout ho32 hoSize hout2_32 hout2Size (by jump_dest)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimAfterSecondSafeTransferToReturn {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {token token0 toWord sel : UInt256}
    {mem out : ByteArray} {aw : UInt256}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5433⟩
      (token :: token0 :: toWord :: ⟨570⟩ :: sel :: []) mem aw out σ k C)
    (hperm : ee.perm = true) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0
      (sstoreAccountMap ee.codeOwner σ ⟨12⟩ ⟨1⟩) ByteArray.empty := by
  obtain ⟨_, _, r⟩ := uniswapV2PairBlocks.uniswapV2Pair_block_5433 (by rd_stack) hperm
    (by jump_dest) h
  exact uniswapV2PairBlocks.uniswapV2Pair_block_570 (by rd_stack) r

end UniswapV2Pair
