import Examples.UniswapV2Pair.SkimSafeTransferRuntime
import Examples.UniswapV2Pair.RuntimeSegments
import Examples.UniswapV2Pair.RuntimeBlocks_025

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

theorem skimSecondBalanceStaticcallWriteLen_of_size_ge (out : ByteArray)
    (hlo : 32 ≤ out.size) (hhi : out.size < UInt256.size) :
    (min (⟨32⟩ : UInt256) (UInt256.ofNat out.size)).toNat = 32 := by
  simpa using!
    umin_ofNat_right_toNat_of_ge (c := 32) (n := out.size) (by decide) hlo hhi

theorem skimSecondBalanceStaticcallWriteLen_of_size_lt (out : ByteArray)
    (hshort : out.size < 32) (hhi : out.size < UInt256.size) :
    (min (⟨32⟩ : UInt256) (UInt256.ofNat out.size)).toNat = out.size := by
  simpa using!
    umin_ofNat_right_toNat_of_lt (c := 32) (n := out.size) (by decide) hshort hhi

end UniswapV2Pair

end

namespace UniswapV2Pair
open uniswapV2PairBlocks

/-! ## `skim(address)` second `balanceOf` runtime tail -/

def skimSecondBalanceSelectorMem
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray balanceOfSelectorShifted).write 0
    (skimSafeTransferCallMem2 self o toWord value) 292 32

def skimSecondBalanceCalldataMem
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray self).write 0
    (skimSecondBalanceSelectorMem self o toWord value) 296 32

def skimSecondBalanceCalldataMemWrites (self : UInt256) : List (Nat × UInt256) :=
  [(292, balanceOfSelectorShifted), (296, self)]

theorem skimSecondBalanceCalldataMem_eq_writeCascade
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) :
    skimSecondBalanceCalldataMem self o toWord value =
      writeCascade (skimSafeTransferCallMem2 self o toWord value)
        (skimSecondBalanceCalldataMemWrites self) := by
  rfl

theorem skimSecondBalanceCalldataMemWrites_size (self : UInt256) :
    writeCascadeSize 388 (skimSecondBalanceCalldataMemWrites self) = 388 := by
  rfl

theorem skimSecondBalanceCalldataMemWrites_gaps (self : UInt256) :
    WriteGapsOk 388 (skimSecondBalanceCalldataMemWrites self) := by
  simp [WriteGapsOk, skimSecondBalanceCalldataMemWrites]

theorem skimSecondBalanceCalldataMemWrites_disjoint64 (self : UInt256) :
    WindowDisjointFromWrites 388 64 32 (skimSecondBalanceCalldataMemWrites self) := by
  simp [WindowDisjointFromWrites, skimSecondBalanceCalldataMemWrites]

def skimSecondBalanceStaticcallMem
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) (out : ByteArray) :
    ByteArray :=
  out.write 0 (skimSecondBalanceCalldataMem self o toWord value) 292
    (min (⟨32⟩ : UInt256) (UInt256.ofNat out.size)).toNat

theorem skimSecondBalanceSelectorMem_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceSelectorMem self o toWord value).size = 388 := by
  unfold skimSecondBalanceSelectorMem
  rw [write32_eq _ _ 292 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; omega)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract]
  rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize, toByteArray_size]
  norm_num

theorem skimSecondBalanceCalldataMem_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceCalldataMem self o toWord value).size = 388 := by
  have hbase : (skimSafeTransferCallMem2 self o toWord value).size = 388 :=
    skimSafeTransferCallMem2_size self toWord value ho32 hoSize
  have hgaps :
      WriteGapsOk (skimSafeTransferCallMem2 self o toWord value).size
        (skimSecondBalanceCalldataMemWrites self) := by
    rw [hbase]
    exact skimSecondBalanceCalldataMemWrites_gaps self
  have hcascade :=
    writeCascade_size (skimSafeTransferCallMem2 self o toWord value)
      (skimSecondBalanceCalldataMemWrites self) hgaps
  rw [skimSecondBalanceCalldataMem_eq_writeCascade, hcascade, hbase]
  exact skimSecondBalanceCalldataMemWrites_size self

theorem skimSecondBalanceSelectorMem_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceSelectorMem self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  unfold skimSecondBalanceSelectorMem
  rw [write32_read_below _ _ 292 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; skim_nd)
      (by omega)]
  exact skimSafeTransferCallMem2_read64 self toWord value ho32 hoSize

theorem skimSecondBalanceCalldataMem_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceCalldataMem self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  rw [skimSecondBalanceCalldataMem_eq_writeCascade]
  rw [writeCascade_read_preserved]
  · exact skimSafeTransferCallMem2_read64 self toWord value ho32 hoSize
  · rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]
    exact skimSecondBalanceCalldataMemWrites_disjoint64 self

theorem skimSecondBalanceCalldataMem_mload64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (skimSecondBalanceCalldataMem self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondBalanceCalldataMem self o toWord value).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨292⟩ :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; skim_nd) (skimSecondBalanceCalldataMem_read64 self toWord value ho32 hoSize)

theorem skimSecondBalanceSelectorMem_read292_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceSelectorMem self o toWord value).readWithPadding 292 4 =
      balanceOfSelector := by
  unfold skimSecondBalanceSelectorMem
  rw [write32_read_prefix_len _ _ 292 4 (by rw [toByteArray_size])
      (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; omega)
      (by norm_num) (by norm_num) (by norm_num)]
  skim_nd

theorem skimSecondBalanceCalldataMem_read292_4
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceCalldataMem self o toWord value).readWithPadding 292 4 =
      balanceOfSelector := by
  unfold skimSecondBalanceCalldataMem
  rw [write32_read_below_len _ _ 296 292 4 (by rw [toByteArray_size])
      (by rw [skimSecondBalanceSelectorMem_size self toWord value ho32 hoSize]; omega)
      (by omega)
      (by rw [skimSecondBalanceSelectorMem_size self toWord value ho32 hoSize]; omega)
      (by norm_num) (by norm_num)]
  exact skimSecondBalanceSelectorMem_read292_4 self toWord value ho32 hoSize

theorem skimSecondBalanceCalldataMem_read296_32
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceCalldataMem self o toWord value).readWithPadding 296 32 =
      UInt256.toByteArray self := by
  unfold skimSecondBalanceCalldataMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (by rw [skimSecondBalanceSelectorMem_size self toWord value ho32 hoSize]; omega)]
  rw [show (UInt256.toByteArray self).extract 0 32 = UInt256.toByteArray self by
    rw [show 32 = (UInt256.toByteArray self).size by rw [toByteArray_size]]
    exact byteArray_extract_self _]

theorem skimSecondBalanceCalldataMem_read292_36
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSecondBalanceCalldataMem self o toWord value).readWithPadding 292 36 =
      balanceOfSelector ++ UInt256.toByteArray self := by
  rw [byteArray_readWithPadding_split _ 292 4 32 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; norm_num)]
  rw [skimSecondBalanceCalldataMem_read292_4 self toWord value ho32 hoSize,
    skimSecondBalanceCalldataMem_read296_32 self toWord value ho32 hoSize]

theorem skimSecondBalanceCalldataMem_encode
    (self : AccountAddress) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    config.externalABI.encode? "balanceOf" [.address self] =
      some ((skimSecondBalanceCalldataMem (UInt256.ofNat self.val) o toWord value)
        |>.readWithPadding 292 36) := by
  rw [skimSecondBalanceCalldataMem_read292_36 _ _ _ ho32 hoSize]
  have h := balanceOfThisCalldataMem_encode self
  rw [balanceOfThisCalldataMem_read128_36] at h
  exact h


theorem skimSecondBalanceStaticcallMem_size_of_size_ge
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size) :
    (skimSecondBalanceStaticcallMem self o toWord value out).size = 388 := by
  unfold skimSecondBalanceStaticcallMem
  rw [skimSecondBalanceStaticcallWriteLen_of_size_ge out hout32 houtSize]
  rw [write32_eq _ _ 292 hout32
      (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; omega)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract,
    skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]
  omega

theorem skimSecondBalanceStaticcallMem_read64_of_size_ge
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size) :
    (skimSecondBalanceStaticcallMem self o toWord value out).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  unfold skimSecondBalanceStaticcallMem
  rw [skimSecondBalanceStaticcallWriteLen_of_size_ge out hout32 houtSize]
  rw [write32_read_below _ _ 292 64 hout32
      (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; omega)
      (by omega)]
  exact skimSecondBalanceCalldataMem_read64 self toWord value ho32 hoSize

theorem skimSecondBalanceStaticcallMem_mload64_of_size_ge
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (skimSecondBalanceStaticcallMem self o toWord value out).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondBalanceStaticcallMem self o toWord value out).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨292⟩ :=
  mloadWordValue_of_readWithPadding
    (by
      rw [skimSecondBalanceStaticcallMem_size_of_size_ge self toWord value out
        ho32 hoSize hout32 houtSize]
      skim_nd)
    (skimSecondBalanceStaticcallMem_read64_of_size_ge self toWord value out
      ho32 hoSize hout32 houtSize)


theorem skimSecondBalanceStaticcallMem_size_of_size_lt
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hshort : out.size < 32) (houtSize : out.size < UInt256.size) :
    (skimSecondBalanceStaticcallMem self o toWord value out).size = 388 := by
  unfold skimSecondBalanceStaticcallMem
  rw [skimSecondBalanceStaticcallWriteLen_of_size_lt out hshort houtSize]
  by_cases hzero : out.size = 0
  · rw [hzero, byteArray_write_len_zero,
      skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]
  · rw [write_eq_gen _ _ 292 out.size hzero le_rfl
      (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract,
      skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]
    omega

theorem skimSecondBalanceStaticcallMem_read64_of_size_lt
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hshort : out.size < 32) (houtSize : out.size < UInt256.size) :
    (skimSecondBalanceStaticcallMem self o toWord value out).readWithPadding 64 32 =
      UInt256.toByteArray (⟨292⟩ : UInt256) := by
  unfold skimSecondBalanceStaticcallMem
  rw [skimSecondBalanceStaticcallWriteLen_of_size_lt out hshort houtSize]
  by_cases hzero : out.size = 0
  · rw [hzero, byteArray_write_len_zero]
    exact skimSecondBalanceCalldataMem_read64 self toWord value ho32 hoSize
  · rw [write_read_below_gen _ _ 292 out.size 64 hzero le_rfl
      (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; omega)
      (by omega)]
    exact skimSecondBalanceCalldataMem_read64 self toWord value ho32 hoSize

theorem skimSecondBalanceStaticcallMem_mload64_of_size_lt
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hshort : out.size < 32) (houtSize : out.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (skimSecondBalanceStaticcallMem self o toWord value out).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondBalanceStaticcallMem self o toWord value out).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨292⟩ :=
  mloadWordValue_of_readWithPadding
    (by
      rw [skimSecondBalanceStaticcallMem_size_of_size_lt self toWord value out
        ho32 hoSize hshort houtSize]
      skim_nd)
    (skimSecondBalanceStaticcallMem_read64_of_size_lt self toWord value out
      ho32 hoSize hshort houtSize)

theorem skimSecondBalanceStaticcallMem_read292_of_size_ge
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size) :
    (skimSecondBalanceStaticcallMem self o toWord value out).readWithPadding 292 32 =
      out.extract 0 32 := by
  unfold skimSecondBalanceStaticcallMem
  rw [skimSecondBalanceStaticcallWriteLen_of_size_ge out hout32 houtSize]
  exact write32_read_back _ _ 292 hout32
    (by rw [skimSecondBalanceCalldataMem_size self toWord value ho32 hoSize]; omega)

theorem skimSecondBalanceStaticcallMem_mload292_of_size_ge
    (self : UInt256) {o : ByteArray} (toWord value : UInt256) (out : ByteArray)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size) :
    (if (⟨292⟩ : UInt256).toNat ≥
          (skimSecondBalanceStaticcallMem self o toWord value out).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSecondBalanceStaticcallMem self o toWord value out).readWithPadding
          (⟨292⟩ : UInt256).toNat 32)))
      = UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) := by
  rw [if_neg]
  · rw [show (⟨292⟩ : UInt256).toNat = 292 from by decide,
      skimSecondBalanceStaticcallMem_read292_of_size_ge self toWord value out
        ho32 hoSize hout32 houtSize]
  · rw [skimSecondBalanceStaticcallMem_size_of_size_ge self toWord value out
      ho32 hoSize hout32 houtSize]
    skim_nd

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondBalanceReturnWordDecodeOk {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord : UInt256}
    {o out : ByteArray} {σ : AccountMap}
    {d0 d1 d2 : UInt256} {R : List UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5291⟩ (d0 :: d1 :: d2 :: R)
      (skimSecondBalanceStaticcallMem self o toWord value out) (UInt256.ofNat 13) out
      σ k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size)
    (hov : R.length + 4 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5314⟩
      (UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) :: R)
      (skimSecondBalanceStaticcallMem self o toWord value out) (UInt256.ofNat 13) out
      σ k' C' := by
  have rdPop0 := RD.pop h (by skim_nd) (by simp only [List.length_cons]; omega)
  have rdPop1 := RD.pop rdPop0 (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPop2 := RD.pop rdPop1 (by skim_nd) (by omega)
  have rdPush64 := RD.push1 rdPop2 ⟨64⟩ (by skim_nd) (by omega)
  have rdMload64 := RD.mload 0 ⟨292⟩ (UInt256.ofNat 13)
    rdPush64 (by skim_nd)
    (by
      simp [M, Cₘ]
      skim_nd)
    (skimSecondBalanceStaticcallMem_mload64_of_size_ge self toWord value out
      ho32 hoSize hout32 houtSize)
    (by skim_nd)
    (by omega)
  have rdReturndatasize := RD.returndatasize rdMload64 (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPush32 := RD.push1 rdReturndatasize ⟨32⟩ (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdDup2 := RD.dup2 rdPush32 (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdLt := RD.lt rdDup2 (by skim_nd) (by simp only [List.length_cons]; omega)
  have hlt : UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256) = ⟨0⟩ := by
    apply Reasoning.Theory.ult_zero
    rw [show (⟨32⟩ : UInt256).toNat = 32 from by decide, ulit_toNat' out.size houtSize]
    exact hout32
  have rdIszero := RD.iszero rdLt (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPushOk := RD.push2 rdIszero ⟨5311⟩ (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have hcond :
      UInt256.isZero (UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256)) ≠ ⟨0⟩ := by
    rw [hlt]
    decide
  have rdJumpi := RD.jumpiT rdPushOk (by skim_nd) hcond (by jump_dest)
    (by simp only [List.length_cons]; omega)
  have rdJumpdest := RD.jumpdest rdJumpi (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPopLen := RD.pop rdJumpdest (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdMload292 := RD.mload 0
    (UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32))) (UInt256.ofNat 13)
    rdPopLen (by skim_nd)
    (by
      simp [M, Cₘ]
      skim_nd)
    (skimSecondBalanceStaticcallMem_mload292_of_size_ge self toWord value out
      ho32 hoSize hout32 houtSize)
    (by skim_nd)
    (by omega)
  exact ⟨_, _, by simpa using! rdMload292⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondBalanceReturnWordDecodeShortReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord : UInt256}
    {o out : ByteArray} {σ : AccountMap}
    {d0 d1 d2 : UInt256} {R : List UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5291⟩ (d0 :: d1 :: d2 :: R)
      (skimSecondBalanceStaticcallMem self o toWord value out) (UInt256.ofNat 13) out
      σ k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hshort : out.size < 32) (houtSize : out.size < UInt256.size)
    (hov : R.length + 4 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have rdPop0 := RD.pop h (by skim_nd) (by simp only [List.length_cons]; omega)
  have rdPop1 := RD.pop rdPop0 (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPop2 := RD.pop rdPop1 (by skim_nd) (by omega)
  have rdPush64 := RD.push1 rdPop2 ⟨64⟩ (by skim_nd) (by omega)
  have rdMload64 := RD.mload 0 ⟨292⟩ (UInt256.ofNat 13)
    rdPush64 (by skim_nd)
    (by
      simp [M, Cₘ]
      skim_nd)
    (skimSecondBalanceStaticcallMem_mload64_of_size_lt self toWord value out
      ho32 hoSize hshort houtSize)
    (by skim_nd)
    (by omega)
  have rdReturndatasize := RD.returndatasize rdMload64 (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPush32 := RD.push1 rdReturndatasize ⟨32⟩ (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdDup2 := RD.dup2 rdPush32 (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdLt := RD.lt rdDup2 (by skim_nd) (by simp only [List.length_cons]; omega)
  have hlt : UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256) = ⟨1⟩ := by
    apply Reasoning.Theory.ult_one
    rw [show (⟨32⟩ : UInt256).toNat = 32 from by decide, ulit_toNat' out.size houtSize]
    exact hshort
  have rdIszero := RD.iszero rdLt (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have rdPushOk := RD.push2 rdIszero ⟨5311⟩ (by skim_nd)
    (by simp only [List.length_cons]; omega)
  have hcond :
      UInt256.isZero (UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256)) = ⟨0⟩ := by
    rw [hlt]
    decide
  have rdFallthrough := RD.jumpiNT rdPushOk (by skim_nd) hcond
    (by simp only [List.length_cons]; omega)
  exact RD.solcPush1Dup1Revert0 rdFallthrough (by skim_nd)
    (by skim_nd) (by skim_nd)
    (by simp only [List.length_cons]; omega)

theorem RD.uniswapSkimSecondBalanceCallFailureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {mem out : ByteArray}
    {σ : AccountMap}
    {status : UInt256} {R : List UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5273⟩
      (status :: R) mem (UInt256.ofNat 13) out σ k C)
    (hstatus : status = ⟨0⟩) (houtSize : out.size < UInt256.size)
    (hov : R.length + 5 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact RD.solcCallSuccessGuardMissing (okPc := ⟨5289⟩) h hstatus
    (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
    (by skim_nd) (by skim_nd) (by skim_nd)
    (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
    (by skim_nd) houtSize hov

theorem RD.uniswapSkimSecondBalanceCallSuccessToDecode {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {mem out : ByteArray}
    {σ : AccountMap}
    {status : UInt256} {R : List UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5273⟩
      (status :: R) mem (UInt256.ofNat 13) out σ k C)
    (hstatus : status ≠ ⟨0⟩) (hov : R.length + 3 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5291⟩
      R mem (UInt256.ofNat 13) out σ k' C' := by
  exact RD.solcCallSuccessGuardOk (okPc := ⟨5289⟩) h hstatus
    (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
    (by skim_nd) (by jump_dest) (by skim_nd) (by skim_nd) hov

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeMathSubUnderflow_aw13_free292 {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {a b ret : UInt256} {R : List UInt256}
    {mem : ByteArray} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6879⟩ (b :: a :: ret :: R)
      mem (UInt256.ofNat 13) rdata σ k C)
    (hlt : a.toNat < b.toNat)
    (_hmem : mem.size = 388)
    (_hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨292⟩)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hsubNat : (UInt256.sub a b).toNat = UInt256.size + a.toNat - b.toNat :=
    usub_toNat_underflow hlt
  have hgt : UInt256.gt (UInt256.sub a b) a = ⟨1⟩ := by
    show UInt256.fromBool (decide (UInt256.sub a b > a)) = ⟨1⟩
    rw [decide_eq_true]
    · rfl
    · show (UInt256.sub a b).toNat > a.toNat
      rw [hsubNat]
      have hb : b.toNat < UInt256.size := b.val.isLt
      omega
  have r1 := uniswapV2PairBlocks.uniswapV2Pair_block_6879_fallthrough (x0 := b) (x1 := a)
    (by rd_stack) (by rw [hgt]; decide) h
  exact uniswapV2PairBlocks.uniswapV2Pair_block_6891 (by simp [rd_block]; omega) r1

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondBalanceOfStaticcallMade {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {value toWord token0 token1 sel : UInt256}
    {o out0 : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5330⟩
      (token1 :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem2 (UInt256.ofNat ee.codeOwner.val) o toWord value)
      (UInt256.ofNat 13) out0 σ k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hdepth : ee.depth.val < 1024)
    (htoken1Code : extCodeSizeWord σ (UInt256.land token1 solcAddrMask) ≠ ⟨0⟩) :
    ∃ (σ' : AccountMap) (z : Bool) (out : ByteArray) (A_in : Substate)
      (callGas : UInt256) (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, out) = Ethereum.EVM.Θ
          fork σ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner))
          (AccountAddress.ofUInt256 (UInt256.land token1 solcAddrMask))
          (toExecute fork σ (AccountAddress.ofUInt256 (UInt256.land token1 solcAddrMask)))
          callGas ⟨0⟩ ⟨0⟩
          ((skimSecondBalanceCalldataMem (UInt256.ofNat ee.codeOwner.val) o toWord value)
            |>.readWithPadding 292 36)
          (ee.depth + 1) ee.block ee.tx false)
      ∧ RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5273⟩
          ((if z then (⟨1⟩ : UInt256) else ⟨0⟩) :: ⟨328⟩ ::
            balanceOfSelectorWord :: UInt256.land token1 solcAddrMask ::
            UInt256.land reserve112Mask (UInt256.div (solcSlotWordAt ⟨8⟩ σ ee) reserve112Shift) ::
            ⟨5325⟩ :: toWord :: token1 :: ⟨5433⟩ ::
            token1 :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
          (skimSecondBalanceStaticcallMem (UInt256.ofNat ee.codeOwner.val) o toWord value out)
          (UInt256.ofNat 13) out σ' k' C'
      ∧ out.size < UInt256.size := by
  let packedWord := solcSlotWordAt ⟨8⟩ σ ee
  let token1Clean := UInt256.land token1 solcAddrMask
  let reserve1Word := UInt256.land reserve112Mask (UInt256.div packedWord reserve112Shift)
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_5330_5421 (by rd_stack) h
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64)
      (skimSafeTransferCallMem2 (UInt256.ofNat ee.codeOwner.val) o toWord value) = ⟨292⟩ from
      skimSafeTransferCallMem2_mload64 _ toWord value ho32 hoSize] at r
  rw [show ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        (skimSafeTransferCallMem2 (UInt256.ofNat ee.codeOwner.val) o toWord value)
        (⟨292⟩ : UInt256).toNat 32)
      ((⟨292⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        skimSecondBalanceCalldataMem (UInt256.ofNat ee.codeOwner.val) o toWord value from rfl,
    show memLoad (UInt256.ofNat 64)
      (skimSecondBalanceCalldataMem (UInt256.ofNat ee.codeOwner.val) o toWord value) = ⟨292⟩ from
      skimSecondBalanceCalldataMem_mload64 _ toWord value ho32 hoSize,
    show M (M (M (M (UInt256.ofNat 13) (UInt256.ofNat 64) ⟨32⟩) ⟨292⟩ ⟨32⟩)
      ((⟨292⟩ : UInt256) + UInt256.ofNat 4) ⟨32⟩) (UInt256.ofNat 64) ⟨32⟩ =
        UInt256.ofNat 13 from by decide] at r
  have rd5421 := r
  obtain ⟨gasWord, _, _, rd5272⟩ :=
    RD.solcExtcodesizeGuardOkGas (okPc := ⟨5269⟩) rd5421 htoken1Code
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by jump_dest)
      (by skim_nd) (by skim_nd) (by skim_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ', z, out, A_in, callGas, k', C', hΘ, rd5273, houtSize⟩ :=
    RD.solcStaticcall rd5272 (by skim_nd) hdepth
      (by simp only [List.length_cons, List.length_nil]; omega)
  refine ⟨σ', z, out, A_in, callGas, k', C', ?_, ?_, houtSize⟩
  · simpa [token1Clean, skimSecondBalanceStaticcallMem] using! hΘ
  · have haw :
        UInt256.ofNat
          (MachineState.M (MachineState.M (UInt256.ofNat 13).toNat 292 36) 292 32) =
          UInt256.ofNat 13 := by
      skim_nd
    simpa [packedWord, token1Clean, reserve1Word, reserve112Shift, reserve112Mask,
      skimSecondBalanceStaticcallMem, haw] using! rd5273

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSecondBalanceOfNoCodeReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {value toWord token0 token1 sel : UInt256}
    {o out0 : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5330⟩
      (token1 :: token0 :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem2 (UInt256.ofNat ee.codeOwner.val) o toWord value)
      (UInt256.ofNat 13) out0 σ k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (htoken1NoCode : extCodeSizeWord σ (UInt256.land token1 solcAddrMask) = ⟨0⟩) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  let packedWord := solcSlotWordAt ⟨8⟩ σ ee
  let token1Clean := UInt256.land token1 solcAddrMask
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_5330_5421 (by rd_stack) h
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64)
      (skimSafeTransferCallMem2 (UInt256.ofNat ee.codeOwner.val) o toWord value) = ⟨292⟩ from
      skimSafeTransferCallMem2_mload64 _ toWord value ho32 hoSize] at r
  rw [show ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        (skimSafeTransferCallMem2 (UInt256.ofNat ee.codeOwner.val) o toWord value)
        (⟨292⟩ : UInt256).toNat 32)
      ((⟨292⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        skimSecondBalanceCalldataMem (UInt256.ofNat ee.codeOwner.val) o toWord value from rfl,
    show memLoad (UInt256.ofNat 64)
      (skimSecondBalanceCalldataMem (UInt256.ofNat ee.codeOwner.val) o toWord value) = ⟨292⟩ from
      skimSecondBalanceCalldataMem_mload64 _ toWord value ho32 hoSize,
    show M (M (M (M (UInt256.ofNat 13) (UInt256.ofNat 64) ⟨32⟩) ⟨292⟩ ⟨32⟩)
      ((⟨292⟩ : UInt256) + UInt256.ofNat 4) ⟨32⟩) (UInt256.ofNat 64) ⟨32⟩ =
        UInt256.ofNat 13 from by decide] at r
  have rd5421 := r
  exact RD.solcExtcodesizeGuardMissing (okPc := ⟨5269⟩) rd5421 htoken1NoCode
    (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
    (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
    (by skim_nd)
    (by simp only [List.length_cons, List.length_nil]; omega)

end UniswapV2Pair
