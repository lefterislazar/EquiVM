import Examples.UniswapV2Pair.SkimCommon
import Examples.UniswapV2Pair.SkimSafeTransferCalldata
import Examples.UniswapV2Pair.ExternalCalls
import Examples.UniswapV2Pair.TransferRoutines
import Reasoning.MemCascade
import Examples.UniswapV2Pair.RuntimeBlocks_021
import Examples.UniswapV2Pair.RuntimeBlocks_024
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair
open uniswapV2PairBlocks

/-! ## EVM trace prefix -/

abbrev skimSafeTransferSignatureWord : UInt256 :=
  ⟨52670383448186445861553817759887498218675746408080920759387454194053457903616⟩

def skimSafeTransferMem0 (self : UInt256) (o : ByteArray) : ByteArray :=
  (UInt256.toByteArray (⟨192⟩ : UInt256)).write 0 (balanceOfThisStaticcallMem self o) 64 32

def skimSafeTransferMem1 (self : UInt256) (o : ByteArray) : ByteArray :=
  (UInt256.toByteArray (⟨25⟩ : UInt256)).write 0 (skimSafeTransferMem0 self o) 128 32

def skimSafeTransferMem2 (self : UInt256) (o : ByteArray) : ByteArray :=
  (UInt256.toByteArray skimSafeTransferSignatureWord).write 0
    (skimSafeTransferMem1 self o) 160 32

def skimSafeTransferMem3
    (self : UInt256) (o : ByteArray) (toWord : UInt256) : ByteArray :=
  (UInt256.toByteArray (UInt256.land solcAddrMask toWord)).write 0
    (skimSafeTransferMem2 self o) 228 32

def skimSafeTransferMem4
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray value).write 0 (skimSafeTransferMem3 self o toWord) 260 32

def skimSafeTransferMem5
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨68⟩ : UInt256)).write 0
    (skimSafeTransferMem4 self o toWord value) 192 32

def skimSafeTransferMem5WritesAfter64
    (toWord value : UInt256) : List (Nat × UInt256) :=
  [(128, (⟨25⟩ : UInt256)),
   (160, skimSafeTransferSignatureWord),
   (228, UInt256.land solcAddrMask toWord),
   (260, value),
   (192, (⟨68⟩ : UInt256))]

def skimSafeTransferMem5Writes
    (toWord value : UInt256) : List (Nat × UInt256) :=
  (64, (⟨192⟩ : UInt256)) :: skimSafeTransferMem5WritesAfter64 toWord value

theorem skimSafeTransferMem5_eq_writeCascade
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) :
    skimSafeTransferMem5 self o toWord value =
      writeCascade (balanceOfThisStaticcallMem self o)
        (skimSafeTransferMem5Writes toWord value) := by
  rfl

theorem skimSafeTransferMem5Writes_size (toWord value : UInt256) :
    writeCascadeSize 164 (skimSafeTransferMem5Writes toWord value) = 292 := by
  rfl

theorem skimSafeTransferMem5Writes_gaps (toWord value : UInt256) :
    WriteGapsOk 164 (skimSafeTransferMem5Writes toWord value) := by
  simp [WriteGapsOk, skimSafeTransferMem5Writes, skimSafeTransferMem5WritesAfter64]
  exact lt_usize 36 (by norm_num)

theorem skimSafeTransferMem5WritesAfter64_disjoint64 (toWord value : UInt256) :
    WindowDisjointFromWrites 164 64 32 (skimSafeTransferMem5WritesAfter64 toWord value) := by
  simp [WindowDisjointFromWrites, skimSafeTransferMem5WritesAfter64]
  exact lt_usize 36 (by norm_num)

def skimSafeTransferMem6
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨292⟩ : UInt256)).write 0
    (skimSafeTransferMem5 self o toWord value) 64 32

abbrev skimSafeTransferSelectorPatchMask : UInt256 :=
  UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨224⟩) ⟨1⟩

def skimSafeTransferWord224
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : UInt256 :=
  UInt256.ofNat
    (fromByteArrayBigEndian ((skimSafeTransferMem6 self o toWord value).readWithPadding 224 32))

def skimSafeTransferPatchedSelectorWord
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : UInt256 :=
  UInt256.lor (UInt256.shiftLeft transferSelectorWord ⟨224⟩)
    (UInt256.land skimSafeTransferSelectorPatchMask
      (skimSafeTransferWord224 self o toWord value))

def skimSafeTransferMem7
    (self : UInt256) (o : ByteArray) (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (skimSafeTransferPatchedSelectorWord self o toWord value)).write 0
    (skimSafeTransferMem6 self o toWord value) 224 32

theorem skimSafeTransferMem0_size (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem0 self o).size = 164 := by
  unfold skimSafeTransferMem0
  exact toByteArray_write32_size_of_le _ _ 64 164 164
    (balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize)
    (by rw [balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize]; omega)
    (by norm_num)

theorem skimSafeTransferMem1_size (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem1 self o).size = 164 := by
  unfold skimSafeTransferMem1
  exact toByteArray_write32_size_of_le _ _ 128 164 164
    (skimSafeTransferMem0_size self ho32 hoSize)
    (by rw [skimSafeTransferMem0_size self ho32 hoSize]; omega)
    (by norm_num)

theorem skimSafeTransferMem2_size (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem2 self o).size = 192 := by
  unfold skimSafeTransferMem2
  exact toByteArray_write32_size_of_le _ _ 160 164 192
    (skimSafeTransferMem1_size self ho32 hoSize)
    (by rw [skimSafeTransferMem1_size self ho32 hoSize]; omega)
    (by norm_num)

theorem skimSafeTransferMem0_read64 (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem0 self o).readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) := by
  unfold skimSafeTransferMem0
  rw [write32_read_back _ _ 64 (by rw [toByteArray_size])
      (by rw [balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize]; omega)]
  rw [show (UInt256.toByteArray (⟨192⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) by
    rw [show 32 = (UInt256.toByteArray (⟨192⟩ : UInt256)).size by rw [toByteArray_size]]
    exact byteArray_extract_self _]

theorem skimSafeTransferMem1_read64 (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem1 self o).readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) := by
  unfold skimSafeTransferMem1
  rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size])
      (by rw [skimSafeTransferMem0_size self ho32 hoSize]; omega) (by omega)]
  exact skimSafeTransferMem0_read64 self ho32 hoSize

theorem skimSafeTransferMem2_read64 (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem2 self o).readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) := by
  unfold skimSafeTransferMem2 skimSafeTransferMem1 skimSafeTransferMem0
  simpa [writeCascade, Reasoning.Theory.writeWord] using
    writeCascade_read_word_of_head_of_base
      (balanceOfThisStaticcallMem self o) (base := 164) (off := 64) (⟨192⟩ : UInt256)
      [(128, (⟨25⟩ : UInt256)), (160, skimSafeTransferSignatureWord)]
      (balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize)
      (lt_usize 0 (by norm_num))
      (by simp [WindowDisjointFromWrites])

theorem skimSafeTransferMem2_mload64 (self : UInt256) {o : ByteArray}
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (skimSafeTransferMem2 self o).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferMem2 self o).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨192⟩ :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSafeTransferMem2_size self ho32 hoSize]; decide) (skimSafeTransferMem2_read64 self ho32 hoSize)

theorem skimSafeTransferMem3_size (self : UInt256) {o : ByteArray} (toWord : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem3 self o toWord).size = 260 := by
  unfold skimSafeTransferMem3
  exact toByteArray_write32_size_of_ge _ _ 228 192 260
    (skimSafeTransferMem2_size self ho32 hoSize)
    (by norm_num) (lt_usize 36 (by norm_num)) (by norm_num)

theorem skimSafeTransferMem3_read64 (self : UInt256) {o : ByteArray} (toWord : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem3 self o toWord).readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) := by
  unfold skimSafeTransferMem3
  rw [toByteArray_write_read_below_of_gap (UInt256.land solcAddrMask toWord) _ 228 64
      (by rw [skimSafeTransferMem2_size self ho32 hoSize]; omega) (by omega)
      (by rw [skimSafeTransferMem2_size self ho32 hoSize]; exact lt_usize _ (by norm_num))]
  exact skimSafeTransferMem2_read64 self ho32 hoSize

theorem skimSafeTransferMem4_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem4 self o toWord value).size = 292 := by
  unfold skimSafeTransferMem4
  exact toByteArray_write32_size_of_ge _ _ 260 260 292
    (skimSafeTransferMem3_size self toWord ho32 hoSize)
    (by norm_num) (lt_usize 0 (by norm_num)) (by norm_num)

theorem skimSafeTransferMem4_read64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem4 self o toWord value).readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256) := by
  unfold skimSafeTransferMem4 skimSafeTransferMem3
  change (writeCascade (skimSafeTransferMem2 self o)
      [(228, UInt256.land solcAddrMask toWord), (260, value)]).readWithPadding 64 32 =
    UInt256.toByteArray (⟨192⟩ : UInt256)
  rw [writeCascade_read_preserved_len]
  · exact skimSafeTransferMem2_read64 self ho32 hoSize
  · rw [skimSafeTransferMem2_size self ho32 hoSize]
    simp [WindowDisjointFromWrites]
    exact lt_usize 36 (by norm_num)
  · norm_num
  · norm_num

theorem skimSafeTransferMem4_mload64
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (skimSafeTransferMem4 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferMem4 self o toWord value).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨192⟩ :=
  mloadWordValue_of_readWithPadding
    (by rw [skimSafeTransferMem4_size self toWord value ho32 hoSize]; decide) (skimSafeTransferMem4_read64 self toWord value ho32 hoSize)

theorem skimSafeTransferMem5_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem5 self o toWord value).size = 292 := by
  rw [skimSafeTransferMem5_eq_writeCascade]
  exact writeCascade_size_of_eq _ _ 164 292
    (balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize)
    (by
      rw [balanceOfThisStaticcallMem_size_of_size_ge self o ho32 hoSize]
      exact skimSafeTransferMem5Writes_gaps toWord value)
    (skimSafeTransferMem5Writes_size toWord value)

theorem skimSafeTransferMem6_size
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (skimSafeTransferMem6 self o toWord value).size = 292 := by
  unfold skimSafeTransferMem6
  exact toByteArray_write32_size_of_le _ _ 64 292 292
    (skimSafeTransferMem5_size self toWord value ho32 hoSize)
    (by rw [skimSafeTransferMem5_size self toWord value ho32 hoSize]; omega)
    (by norm_num)

theorem skimSafeTransferMem6_mload224
    (self : UInt256) {o : ByteArray} (toWord value : UInt256)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    (if (⟨224⟩ : UInt256).toNat ≥ (skimSafeTransferMem6 self o toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((skimSafeTransferMem6 self o toWord value).readWithPadding
          (⟨224⟩ : UInt256).toNat 32)))
      = skimSafeTransferWord224 self o toWord value := by
  unfold skimSafeTransferWord224
  exact mloadValue_eq_readWithPadding_of_lt_size _ ⟨224⟩ 292
    (skimSafeTransferMem6_size self toWord value ho32 hoSize)
    (by skim_nd)

/-- The optimized external wrapper for `skim(address)` accepts canonical calldata and jumps to the
    external skim routine at pc 5080. -/
theorem uniswapSkimX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (skimToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨1286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨5080⟩
      [skimToWord I, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1308⟩ := RD.uniswapOneAddressExternalLenOk
    (entry := ⟨1286⟩) (ret := ⟨570⟩) (routine := ⟨5080⟩) hreach
    uniswap_one_address_external_entry_wf (by jump_dest) hsz36 hsize
  obtain ⟨_, _, rd5080⟩ := RD.uniswapOneAddressExternalMaskAndJump
    (entry := ⟨1286⟩) (ret := ⟨570⟩) (routine := ⟨5080⟩) (R := [sel]) rd1308
    uniswap_one_address_external_entry_wf
    (by simpa [skimToWord] using hcanonTo)
    (by jump_dest) (by simp only [List.length_singleton]; omega)
  exact ⟨_, _, by simpa [skimToWord] using rd5080⟩

/-- The optimized external wrapper for `skim(address)` masks legacy-address calldata and jumps to
the external skim routine at pc 5080. -/
theorem uniswapSkimX_decoded_masked {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨1286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨5080⟩
      [skimToMaskedWord I, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1308⟩ := RD.uniswapOneAddressExternalLenOk
    (entry := ⟨1286⟩) (ret := ⟨570⟩) (routine := ⟨5080⟩) hreach
    uniswap_one_address_external_entry_wf (by jump_dest) hsz36 hsize
  obtain ⟨_, _, rd5080⟩ := RD.uniswapOneAddressExternalMaskAndJumpMasked
    (entry := ⟨1286⟩) (ret := ⟨570⟩) (routine := ⟨5080⟩) (R := [sel])
    rd1308 uniswap_one_address_external_entry_wf (by jump_dest)
    (by simp only [List.length_singleton]; omega)
  exact ⟨_, _, by simpa [skimToWord, skimToMaskedWord] using rd5080⟩

/-- After the external wrapper has decoded `toWord`, `skim(address)` successfully enters the
Uniswap lock. -/
theorem uniswapSkimX_lockEntered {σ A I} {g : Sat256} {sel toWord : UInt256}
    (hperm : I.perm = true)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨5080⟩ [toWord, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨5161⟩
      [toWord, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  obtain ⟨_, _, rd5080⟩ := hdecoded
  obtain ⟨_, _, rd5161⟩ := RD.uniswapLockEnterOk
    (pc := ⟨5080⟩) (okPc := ⟨5155⟩) (R := [toWord, ⟨570⟩, sel])
    rd5080 uniswap_lock_enter_ok_wf hperm hunlocked (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, by simpa using! rd5161⟩

/-- In a static call, `skim(address)` halts at the lock-entry `SSTORE`. -/
theorem uniswapSkimX_lockEnteredStatic {σ A I} {g : Sat256} {sel toWord : UInt256}
    (hperm : I.perm = false)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨5080⟩ [toWord, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork uniswapV2PairBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd5080⟩ := hdecoded
  exact RD.uniswapLockEnterOkStatic
    (pc := ⟨5080⟩) (okPc := ⟨5155⟩) (R := [toWord, ⟨570⟩, sel])
    rd5080 uniswap_lock_enter_ok_wf hperm hunlocked (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)

/-- Runtime-only `skim(address)` slice from decoded external-wrapper entry through successful lock
entry. -/
theorem uniswapSkimRuntimeLockEntered
    {σ A I} {g : UInt256} {toWord : UInt256}
    (hperm : I.perm = true)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5080⟩
      [toWord, ⟨570⟩, uniswapSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5161⟩
      [toWord, ⟨570⟩, uniswapSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  exact uniswapSkimX_lockEntered
    (g := Sat256.ofUInt256 g) hperm hunlocked hdecoded

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice from successful lock entry to the first
`token0.balanceOf(address(this))` code-existence guard. -/
theorem uniswapSkimRuntimeFirstBalanceOfExtcodesize
    {σ A I} {g : UInt256} {toWord : UInt256}
    (hLock : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5161⟩
      [toWord, ⟨570⟩, uniswapSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5257⟩
      [UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
          (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5325⟩, toWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5330⟩,
        UInt256.land
          (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          solcAddrMask,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        toWord, ⟨570⟩, uniswapSelWord I]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  obtain ⟨_, _, rd5161⟩ := hLock
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_5161_5257 (by rd_stack) rd5161
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ from solcFreePtrMem_mload64] at r
  rw [show ((UInt256.ofNat I.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        solcFreePtrMem (⟨128⟩ : UInt256).toNat 32)
      ((⟨128⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val) from rfl,
    show memLoad (UInt256.ofNat 64) (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) =
      ⟨128⟩ from balanceOfThisCalldataMem_mload64 _] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice through the first `balanceOf` code-existence guard when
`token0` has deployed code, stopping immediately before `GAS; STATICCALL`. -/
theorem uniswapSkimRuntimeFirstBalanceOfStaticcallReady
    {σ A I} {g : UInt256} {k C : ℕ} {toWord : UInt256}
    (rd5257 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5257⟩
      [UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
          (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5325⟩, toWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5330⟩,
        UInt256.land
          (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          solcAddrMask,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        toWord, ⟨570⟩, uniswapSelWord I]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5271⟩
      [UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
          (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5325⟩, toWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5330⟩,
        UInt256.land
          (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          solcAddrMask,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        toWord, ⟨570⟩, uniswapSelWord I]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token1Word := solcSlotWordAt ⟨7⟩ σLock I
  let packedWord := solcSlotWordAt ⟨8⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  let token1Clean := UInt256.land token1Word solcAddrMask
  let reserve0Word :=
    UInt256.land (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
      packedWord
  obtain ⟨_, _, rd5271⟩ :=
    RD.solcExtcodesizeGuardOk (okPc := ⟨5269⟩) rd5257
      (by simpa [σLock, token0Word, token0Clean] using htoken0Code)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by jump_dest)
      (by skim_nd) (by skim_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, by
    simpa [σLock, token0Word, token1Word, packedWord, token0Clean, token1Clean,
      reserve0Word] using! rd5271⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice through `GAS`, stopping at the first
`token0.balanceOf(address(this))` `STATICCALL`. -/
theorem uniswapSkimRuntimeFirstBalanceOfStaticcallEntry
    {σ A I} {g : UInt256} {k C : ℕ} {toWord : UInt256}
    (rd5257 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5257⟩
      [UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
          (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5325⟩, toWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5330⟩,
        UInt256.land
          (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          solcAddrMask,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        toWord, ⟨570⟩, uniswapSelWord I]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ gasWord k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5272⟩
      [gasWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
          (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5325⟩, toWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5330⟩,
        UInt256.land
          (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          solcAddrMask,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        toWord, ⟨570⟩, uniswapSelWord I]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token1Word := solcSlotWordAt ⟨7⟩ σLock I
  let packedWord := solcSlotWordAt ⟨8⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  let token1Clean := UInt256.land token1Word solcAddrMask
  let reserve0Word :=
    UInt256.land (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
      packedWord
  obtain ⟨gasWord, _, _, rd5272⟩ :=
    RD.solcExtcodesizeGuardOkGas (okPc := ⟨5269⟩) rd5257
      (by simpa [σLock, token0Word, token0Clean] using htoken0Code)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by jump_dest)
      (by skim_nd) (by skim_nd) (by skim_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨gasWord, _, _, by
    simpa [σLock, token0Word, token1Word, packedWord, token0Clean, token1Clean,
      reserve0Word] using! rd5272⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice through the first opaque
`token0.balanceOf(address(this))` `STATICCALL`, exposing the shared `Θ` result. -/
theorem uniswapSkimRuntimeFirstBalanceOfStaticcallMade
    {σ A I} {g : UInt256} {k C : ℕ} {gasWord toWord : UInt256}
    (rd5272 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5272⟩
      [gasWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
          (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5325⟩, toWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨5330⟩,
        UInt256.land
          (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
          solcAddrMask,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        toWord, ⟨570⟩, uniswapSelWord I]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨5273⟩
          [(if z then (⟨1⟩ : UInt256) else ⟨0⟩), ⟨164⟩, balanceOfSelectorWord,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            UInt256.land
              (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
              (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5325⟩, toWord,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5330⟩,
            UInt256.land
              (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
              solcAddrMask,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            toWord, ⟨570⟩, uniswapSelWord I]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k C
      ∧ o.size < UInt256.size := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token1Word := solcSlotWordAt ⟨7⟩ σLock I
  let packedWord := solcSlotWordAt ⟨8⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  let token1Clean := UInt256.land token1Word solcAddrMask
  let reserve0Word :=
    UInt256.land (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
      packedWord
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd5273, hoSize⟩ :=
    RD.solcStaticcall rd5272 (by skim_nd) hdepth
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨σ', z, o, A_in, callGas, k', C',
    by simpa [σLock, token0Word, token0Clean, initState] using! hΘ,
    by
      simpa [σLock, token0Word, token1Word, packedWord, token0Clean, token1Clean,
        reserve0Word, balanceOfThisStaticcallMem, balanceOfThisStaticcallActiveWords] using!
        rd5273,
    hoSize⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only first `balanceOf` post-call status guard from the shared `STATICCALL` result.
The continuation stack tail is arbitrary, so canonical and masked `to` words use the same proof. -/
theorem uniswapSkimRuntimeFirstBalanceOfStaticcallFailureGuard
    {σ A I} {g : UInt256}
    {σ' : AccountMap}
    {z : Bool} {o : ByteArray} {A_in : Substate} {callGas : UInt256}
    {k C : ℕ} {R : List UInt256}
    (hΘ :
      ∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
    (rd5273 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5273⟩
      ((if z then (⟨1⟩ : UInt256) else ⟨0⟩) :: ⟨164⟩ :: balanceOfSelectorWord ::
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I) :: R)
      (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
      balanceOfThisStaticcallActiveWords o σ' k C)
    (hoSize : o.size < UInt256.size)
    (hov : R.length + 8 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ (z = false →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ (z = true → o.size < 32 →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ (z = true → 32 ≤ o.size →
        ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨5314⟩
          (UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32)) :: R)
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k' C')
      ∧ o.size < UInt256.size := by
  refine ⟨σ', z, o, A_in, callGas, hΘ, ?_, ?_, ?_, hoSize⟩
  · intro hz
    have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) = ⟨0⟩ := by
      simp [hz]
    have rdRev :=
      RD.solcCallSuccessGuardMissing (okPc := ⟨5289⟩) rd5273 hstatus
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) hoSize
        (by simp only [List.length_cons]; omega)
    exact rdRev
  · intro hz hshort
    have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz]
      decide
    obtain ⟨_, _, rd5291⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨5289⟩) rd5273 hstatus
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by jump_dest) (by skim_nd) (by skim_nd)
        (by simp only [List.length_cons]; omega)
    have rdRev :=
      RD.uniswapBalanceOfReturnWordDecodeShortReverts
        (pc := ⟨5291⟩) (okPc := ⟨5311⟩) (self := UInt256.ofNat I.codeOwner.val)
        rd5291 hshort hoSize
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd)
        (by omega)
    exact rdRev
  · intro hz ho32
    have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz]
      decide
    obtain ⟨_, _, rd5291⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨5289⟩) rd5273 hstatus
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by jump_dest) (by skim_nd) (by skim_nd)
        (by simp only [List.length_cons]; omega)
    obtain ⟨k', C', rd5314⟩ :=
      RD.uniswapBalanceOfReturnWordDecodeOk
        (pc := ⟨5291⟩) (okPc := ⟨5311⟩) (self := UInt256.ofNat I.codeOwner.val)
        rd5291 ho32 hoSize
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
        (by jump_dest) (by skim_nd) (by skim_nd) (by skim_nd)
        (by omega)
    exact ⟨k', C', rd5314⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only bridge from the decoded first `balanceOf` word into checked-sub. -/
theorem RD.uniswapSkimFirstExcessToSub {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {balance0 reserve0 ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {aw : UInt256} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5314⟩
      (balance0 :: reserve0 :: ret :: R) mem aw rdata acc k C)
    (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6879⟩
      (reserve0 :: balance0 :: ret :: R) mem aw rdata acc k' C' := by
  have r := uniswapV2Pair_seg_5314_5325 (by rd_stack) (by jump_dest) h
  simp only [rd_block] at r
  rw [show UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ from by decide]
    at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only bridge from the first successful checked subtraction into the `_safeTransfer`
helper entry. -/
theorem RD.uniswapSkimFirstExcessSuccessToSafeTransferEntry {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {balance0 reserve0 toWord token0 token1 ret sel : UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6879⟩
      (reserve0 :: balance0 :: ⟨5325⟩ :: toWord :: token0 :: ⟨5330⟩ ::
        token1 :: token0 :: toWord :: ret :: sel :: [])
      mem aw rdata acc k C)
    (hle : reserve0.toNat ≤ balance0.toNat) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6370⟩
      (UInt256.sub balance0 reserve0 :: toWord :: token0 :: ⟨5330⟩ ::
        token1 :: token0 :: toWord :: ret :: sel :: [])
      mem aw rdata acc k' C' := by
  obtain ⟨_, _, rd5325⟩ :=
    RD.uniswapSafeMathSubSuccess h hle (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_block_5325 (by rd_stack) rd5325⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `_safeTransfer` prefix from helper entry through the calldata length store
(pcs 6370–6466). -/
theorem RD.uniswapSkimSafeTransferEntryToCopySetup {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6370⟩
      (value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (balanceOfThisStaticcallMem self o) balanceOfThisStaticcallActiveWords o acc k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6466⟩
      (solcAddrMask :: ⟨192⟩ :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord ::
        token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem6 self o toWord value) (UInt256.ofNat 10) o acc k' C' := by
  have r1 := uniswapV2Pair_seg_6370_6423 (by rd_stack) h
  simp only [rd_block] at r1
  rw [show memLoad (UInt256.ofNat 64) (balanceOfThisStaticcallMem self o) = ⟨128⟩ from
    balanceOfThisStaticcallMem_mload64_of_size_ge self o ho32 hoSize] at r1
  have r1' : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6423⟩
      (⟨32⟩ :: ⟨64⟩ :: value :: toWord :: token :: ret ::
        token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem2 self o) balanceOfThisStaticcallActiveWords o acc _ _ := r1
  have r2 := uniswapV2Pair_seg_6423_6449 (by rd_stack) r1'
  simp only [rd_block] at r2
  rw [show memLoad ⟨64⟩ (skimSafeTransferMem2 self o) = ⟨192⟩ from
    skimSafeTransferMem2_mload64 self ho32 hoSize] at r2
  have r2' : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6449⟩
      (⟨68⟩ :: solcAddrMask :: ⟨192⟩ :: ⟨32⟩ :: ⟨64⟩ :: value :: toWord ::
        token :: ret :: token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferMem4 self o toWord value) (UInt256.ofNat 10) o acc _ _ := r2
  have r3 := uniswapV2Pair_seg_6449_6466 (by rd_stack) r2'
  simp only [rd_block] at r3
  rw [show memLoad ⟨64⟩ (skimSafeTransferMem4 self o toWord value) = ⟨192⟩ from
    skimSafeTransferMem4_mload64 self toWord value ho32 hoSize] at r3
  exact ⟨_, _, r3⟩
set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` first `balanceOf` slice for the call-depth limit.

At depth 1024 the `STATICCALL` is not made, pushes status `0`, and the high-level call-success
guard reverts. This theorem is insensitive to the canonical/masked contents of the stack tail. -/
theorem uniswapSkimRuntimeFirstBalanceOfStaticcallDepthReverts
    {σ A I} {g : UInt256} {k C : ℕ}
    {gasArg target inOffset inSize outOffset outSize : UInt256}
    {t : List UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (rd5272 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5272⟩
      (gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: t)
      mem aw rdata (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (hdepth : I.depth = 1024)
    (hovStatic : t.length + 1 ≤ 1024)
    (hovGuard : t.length + 5 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  obtain ⟨_, _, rd5273⟩ :=
    RD.solcStaticcallDepthLimit rd5272 (by skim_nd) hdepth
      hovStatic
  have rdRev :=
    RD.solcCallSuccessGuardMissing (okPc := ⟨5289⟩) rd5273 rfl
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by decide)
      hovGuard
  simpa using rdRev

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice through the first `balanceOf` post-call status guard.
When the opaque `STATICCALL` succeeds, control reaches the success path at pc 5291. -/
theorem uniswapSkimRuntimeFirstBalanceOfStaticcallSuccessGuard
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hcanonTo : (skimToWord I).toNat < EVM.addressModulus)
    (hperm : I.perm = true)
    (hdepth : I.depth.val < 1024)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨5273⟩
          [(if z then (⟨1⟩ : UInt256) else ⟨0⟩), ⟨164⟩, balanceOfSelectorWord,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            UInt256.land
              (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
              (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5325⟩, skimToWord I,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5330⟩,
            UInt256.land
              (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
              solcAddrMask,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            skimToWord I, ⟨570⟩, uniswapSelWord I]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k C
      ∧ (z = true →
        ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨5291⟩
          [⟨164⟩, balanceOfSelectorWord,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            UInt256.land
              (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
              (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5325⟩, skimToWord I,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5330⟩,
            UInt256.land
              (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
              solcAddrMask,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            skimToWord I, ⟨570⟩, uniswapSelWord I]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k' C')
      ∧ o.size < UInt256.size := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token1Word := solcSlotWordAt ⟨7⟩ σLock I
  let packedWord := solcSlotWordAt ⟨8⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  let token1Clean := UInt256.land token1Word solcAddrMask
  let reserve0Word :=
    UInt256.land (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
      packedWord
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩ rfl hsel
  have hdecoded :=
    uniswapSkimX_decoded (fork := fork)
      (σ := σ) (A := A)
      (I := I) (g := Sat256.ofUInt256 g) hsz36 hsize hcanonTo
      (uniswapReachSkimBody (fork := fork)
        (σ := σ) (A := A)
        (I := I) (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)
  have hLock :=
    uniswapSkimRuntimeLockEntered
      (g := g) (toWord := skimToWord I) hperm hunlocked hdecoded
  obtain ⟨_, _, rd5257⟩ :=
    uniswapSkimRuntimeFirstBalanceOfExtcodesize
      (g := g) (toWord := skimToWord I) hLock
  obtain ⟨_, _, _, rd5272⟩ :=
    uniswapSkimRuntimeFirstBalanceOfStaticcallEntry
      (g := g) (toWord := skimToWord I) rd5257 htoken0Code
  obtain ⟨σ', z, o, A_in, callGas, k, C, hΘ, rd5273, hoSize⟩ :=
    uniswapSkimRuntimeFirstBalanceOfStaticcallMade
      (g := g) (toWord := skimToWord I) rd5272 hdepth
  refine ⟨σ', z, o, A_in, callGas, k, C, hΘ, rd5273, ?_, hoSize⟩
  intro hz
  have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
    rw [hz]
    decide
  obtain ⟨k', C', rd5291⟩ :=
    RD.solcCallSuccessGuardOk (okPc := ⟨5289⟩) rd5273 hstatus
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by jump_dest) (by skim_nd) (by skim_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨k', C', by
    simpa [σLock, token0Word, token1Word, packedWord, token0Clean, token1Clean,
      reserve0Word] using! rd5291⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice decoding the first successful `balanceOf` return word. -/
theorem uniswapSkimRuntimeFirstBalanceOfReturnWordDecoded
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hcanonTo : (skimToWord I).toNat < EVM.addressModulus)
    (hperm : I.perm = true)
    (hdepth : I.depth.val < 1024)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨5273⟩
          [(if z then (⟨1⟩ : UInt256) else ⟨0⟩), ⟨164⟩, balanceOfSelectorWord,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            UInt256.land
              (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
              (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5325⟩, skimToWord I,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5330⟩,
            UInt256.land
              (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
              solcAddrMask,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            skimToWord I, ⟨570⟩, uniswapSelWord I]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k C
      ∧ (z = true → 32 ≤ o.size →
        ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨5314⟩
          [UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32)),
            UInt256.land
              (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
              (solcSlotWordAt ⟨8⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5325⟩, skimToWord I,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨5330⟩,
            UInt256.land
              (solcSlotWordAt ⟨7⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
              solcAddrMask,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            skimToWord I, ⟨570⟩, uniswapSelWord I]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k' C')
      ∧ o.size < UInt256.size := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token1Word := solcSlotWordAt ⟨7⟩ σLock I
  let packedWord := solcSlotWordAt ⟨8⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  let token1Clean := UInt256.land token1Word solcAddrMask
  let reserve0Word :=
    UInt256.land (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
      packedWord
  obtain ⟨σ', z, o, A_in, callGas, k, C, hΘ, rd5273, hsucc, hoSize⟩ :=
    uniswapSkimRuntimeFirstBalanceOfStaticcallSuccessGuard
      (g := g) hcode hsize hwv hsel hsz36 hcanonTo hperm hdepth hunlocked htoken0Code
  refine ⟨σ', z, o, A_in, callGas, k, C, hΘ, rd5273, ?_, hoSize⟩
  intro hz ho32
  obtain ⟨_, _, rd5291⟩ := hsucc hz
  obtain ⟨k', C', rd5314⟩ :=
    RD.uniswapBalanceOfReturnWordDecodeOk
      (pc := ⟨5291⟩) (okPc := ⟨5311⟩) (self := UInt256.ofNat I.codeOwner.val)
      rd5291 ho32 hoSize
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by jump_dest) (by skim_nd) (by skim_nd) (by skim_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨k', C', by
    simpa [σLock, token0Word, token1Word, packedWord, token0Clean, token1Clean,
      reserve0Word] using! rd5314⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `skim(address)` slice showing that a successful first `balanceOf` call with
short ABI returndata reverts while decoding the return word. -/
theorem uniswapSkimRuntimeFirstBalanceOfReturnWordDecodeShortReverts
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hcanonTo : (skimToWord I).toNat < EVM.addressModulus)
    (hperm : I.perm = true)
    (hdepth : I.depth.val < 1024)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ (z = true → o.size < 32 →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ o.size < UInt256.size := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token1Word := solcSlotWordAt ⟨7⟩ σLock I
  let packedWord := solcSlotWordAt ⟨8⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  let token1Clean := UInt256.land token1Word solcAddrMask
  let reserve0Word :=
    UInt256.land (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨112⟩) ⟨1⟩)
      packedWord
  obtain ⟨σ', z, o, A_in, callGas, _k, _C, hΘ, _rd5273, hsucc, hoSize⟩ :=
    uniswapSkimRuntimeFirstBalanceOfStaticcallSuccessGuard
      (g := g) hcode hsize hwv hsel hsz36 hcanonTo hperm hdepth hunlocked htoken0Code
  refine ⟨σ', z, o, A_in, callGas, hΘ, ?_, hoSize⟩
  intro hz hshort
  obtain ⟨_, _, rd5291⟩ := hsucc hz
  have rdRev :=
    RD.uniswapBalanceOfReturnWordDecodeShortReverts
      (pc := ⟨5291⟩) (okPc := ⟨5311⟩) (self := UInt256.ofNat I.codeOwner.val)
      rd5291 hshort hoSize
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  simpa [σLock, token0Word, token1Word, packedWord, token0Clean, token1Clean,
    reserve0Word] using rdRev

set_option maxHeartbeats 1000000 in
/-- Runtime-only first `balanceOf` guard revert once control has reached the `EXTCODESIZE`
guard. This theorem is insensitive to whether the decoded `to` word in the stack tail is canonical
or masked. -/
theorem uniswapSkimRuntimeFirstBalanceOfMissingCodeReverts
    {σ A I} {g : UInt256} {k C : ℕ}
    {R : List UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (rd5257 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨5257⟩
      (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I) ::
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I) :: R)
      mem aw rdata (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0NoCode :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) =
        ⟨0⟩)
    (hov : R.length + 4 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  have rdRev :=
    RD.solcExtcodesizeGuardMissing (okPc := ⟨5269⟩) rd5257
      (by simpa [σLock, token0Word, token0Clean] using htoken0NoCode)
      (by skim_nd) (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd) (by skim_nd)
      (by skim_nd) (by skim_nd)
      hov
  simpa [σLock, token0Word, token0Clean] using rdRev

/-- After the external wrapper has decoded `toWord`, `skim(address)` reverts when the Uniswap
lock is already held. -/
theorem uniswapSkimX_locked {σ A I} {g : Sat256} {sel toWord : UInt256}
    (hlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) ≠
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨5080⟩ [toWord, ⟨570⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd5080⟩ := hdecoded
  exact RD.uniswapLockEnterLocked
    (pc := ⟨5080⟩) (okPc := ⟨5155⟩) (R := [toWord, ⟨570⟩, sel])
    rd5080 uniswap_lock_enter_guard_wf uniswap_lock_revert_tail_wf hlocked
    (by simp only [List.length_cons, List.length_nil]; omega)

/-- Short-calldata path for `skim(address)` from the dispatcher body entry.

This covers calldata with a selector present but fewer than one ABI word. The dispatcher-level
`calldatasize < 4` branch remains in `Correct.lean`.
-/
theorem uniswapSkimX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨1286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  exact RD.uniswapOneAddressExternalShort
    (entry := ⟨1286⟩) (ret := ⟨570⟩) (routine := ⟨5080⟩)
    hreach uniswap_one_address_external_entry_wf hsz4 hsize hshort

end UniswapV2Pair
