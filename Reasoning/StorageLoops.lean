import Reasoning.WordArithmetic

/-!
# Storage word loops

Index, memory, and transaction-state facts for the sequential storage clearing and copying loops
of Solidity `bytes`/`string` writes.  A loop's `SSTORE`s are `sstoreState` writes (the state
`RD.sstore` reaches, without its read records); the words the copy loop stores are what MLOAD
reads, `loadWord` of the memory with zeros past its end.
-/

open ABI EthLib.Base EthLib.Execution.Evm Stele
open EthLib.Execution.State (TransactionState)

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace Reasoning.Theory

/-! ## Loop counters -/

def clearDataWordsLoopIndex (idx : U256) : Nat → U256
  | 0 => idx
  | n + 1 => 1 + clearDataWordsLoopIndex idx n

theorem clearDataWordsLoopIndex_zero_ofNat :
    ∀ i, clearDataWordsLoopIndex 0 i = BitVec.ofNat 256 i
  | 0 => rfl
  | i + 1 => by
      rw [clearDataWordsLoopIndex, clearDataWordsLoopIndex_zero_ofNat i, u256_one_add_ofNat]

theorem clearDataWordsLoopIndex_succ_base (idx : U256) :
    ∀ i, clearDataWordsLoopIndex (1 + idx) i = 1 + clearDataWordsLoopIndex idx i
  | 0 => rfl
  | i + 1 => by
      rw [clearDataWordsLoopIndex, clearDataWordsLoopIndex_succ_base idx i, clearDataWordsLoopIndex]

theorem clearDataWordsLoopIndex_ofNat (i : Nat) :
    ∀ j, clearDataWordsLoopIndex (BitVec.ofNat 256 i) j = BitVec.ofNat 256 (i + j)
  | 0 => rfl
  | j + 1 => by
      rw [clearDataWordsLoopIndex, clearDataWordsLoopIndex_ofNat i j, u256_one_add_ofNat]
      exact congrArg (BitVec.ofNat 256) (by omega)

def longDataWordsLoopIndex (idx : U256) : Nat → U256
  | 0 => idx
  | n + 1 => 32 + longDataWordsLoopIndex idx n

def longDataWordsLoopSlot (slot : U256) : Nat → U256
  | 0 => slot
  | n + 1 => 1 + longDataWordsLoopSlot slot n

def longDataWordsLoopStride (stride : U256) : Nat → U256
  | 0 => stride
  | n + 1 => 32 + longDataWordsLoopStride stride n

theorem longDataWordsLoopIndex_zero_ofNat :
    ∀ i, longDataWordsLoopIndex 0 i = BitVec.ofNat 256 (32 * i)
  | 0 => rfl
  | i + 1 => by
      rw [longDataWordsLoopIndex, longDataWordsLoopIndex_zero_ofNat i, u256_32_add_ofNat]
      exact congrArg (BitVec.ofNat 256) (by omega)

theorem longDataWordsLoopStride_32_ofNat :
    ∀ i, longDataWordsLoopStride 32 i = BitVec.ofNat 256 (32 * (i + 1))
  | 0 => rfl
  | i + 1 => by
      rw [longDataWordsLoopStride, longDataWordsLoopStride_32_ofNat i, u256_32_add_ofNat]
      exact congrArg (BitVec.ofNat 256) (by omega)

theorem longDataWordsLoopIndex_succ_base (idx : U256) :
    ∀ i, longDataWordsLoopIndex (32 + idx) i = 32 + longDataWordsLoopIndex idx i
  | 0 => rfl
  | i + 1 => by
      rw [longDataWordsLoopIndex, longDataWordsLoopIndex_succ_base idx i, longDataWordsLoopIndex]

theorem longDataWordsLoopSlot_succ_base (slot : U256) :
    ∀ i, longDataWordsLoopSlot (1 + slot) i = 1 + longDataWordsLoopSlot slot i
  | 0 => rfl
  | i + 1 => by
      rw [longDataWordsLoopSlot, longDataWordsLoopSlot_succ_base slot i, longDataWordsLoopSlot]

theorem longDataWordsLoopStride_succ_base (stride : U256) :
    ∀ i, longDataWordsLoopStride (32 + stride) i = 32 + longDataWordsLoopStride stride i
  | 0 => rfl
  | i + 1 => by
      rw [longDataWordsLoopStride, longDataWordsLoopStride_succ_base stride i,
        longDataWordsLoopStride]

theorem longDataWordsLoopSlot_ofNat {slot : U256} :
    ∀ i, longDataWordsLoopSlot slot i = slot + BitVec.ofNat 256 i
  | 0 => by simp [longDataWordsLoopSlot]
  | i + 1 => by
      rw [longDataWordsLoopSlot, longDataWordsLoopSlot_ofNat i, clearCursor_succ]

/-! ## The words the copy loop stores -/

/-- The word the copy loop's MLOAD reads at iteration `n`: memory at `ptr + stride_n`, with zeros
    past its end (MLOAD grows memory with zeros first, so this is the word it pushes). -/
def longDataWordsLoopWord (mem : ByteArray) (ptr stride : U256) (n : Nat) : U256 :=
  loadWord mem (ptr + longDataWordsLoopStride stride n).toNat 32

theorem longDataWordsLoopWord_succ_base (mem : ByteArray) (ptr stride : U256) :
    ∀ i, longDataWordsLoopWord mem ptr (32 + stride) i =
      longDataWordsLoopWord mem ptr stride (i + 1)
  | i => by
      simp only [longDataWordsLoopWord, longDataWordsLoopStride_succ_base, longDataWordsLoopStride]

/-- The `SSTORE`s of the copy loop: `fuel` words read from memory at `ptr + stride`, `ptr + stride
    + 32`, …, stored at `slot`, `slot + 1`, …. -/
def longDataWordsForwardFrom (owner : Address) (τ : TransactionState)
    (slot stride ptr : U256) (mem : ByteArray) : Nat → TransactionState
  | 0 => τ
  | n + 1 =>
      longDataWordsForwardFrom owner
        (sstoreState τ owner (U256.toBeBytes slot) (longDataWordsLoopWord mem ptr stride 0))
        (1 + slot) (32 + stride) ptr mem n

theorem longDataWordsLoopReadAddr_toNat {len : U256} {i : Nat}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) (hi : i < len.toNat / 32) :
    ((128 : U256) + longDataWordsLoopStride 32 i).toNat = 160 + 32 * i := by
  unfold ABI.solcMaxU64 at hlenMax
  have hdiv : 32 * (len.toNat / 32) ≤ len.toNat := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
  rw [longDataWordsLoopStride_32_ofNat, BitVec.toNat_add, ulit_toNat' _ (by omega),
    u256_128_toNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The masked tail word -/

def longDataTailMaskedWord (word len : U256) : U256 :=
  bitwiseAnd word (bitwiseNot (bitwiseShr (8 * bitwiseAnd len 31) (bitwiseNot 0)))

/-- A tail word read from `len % 32` bytes padded with zeros is unchanged by the tail mask. -/
theorem longDataTailMaskedWord_padded {len word : U256} {bytes : List UInt8}
    (hbytesLen : bytes.length = len.toNat % 32)
    (hword : word = BitVec.ofNat 256
      (ByteOrder.ofBE (bytes ++ List.replicate (32 - bytes.length) 0))) :
    longDataTailMaskedWord word len = word := by
  have hremNat : (bitwiseAnd len 31).toNat = bytes.length := by
    rw [u256_land_31_toNat, hbytesLen]
  have hlen32 : bytes.length < 32 := by rw [hbytesLen]; exact Nat.mod_lt _ (by decide)
  have hmask := shortPackedHeader_mask_of_short (len := bitwiseAnd len 31) (by omega)
  have hzeros : ByteOrder.ofBE (List.replicate (32 - bytes.length) (0 : UInt8)) = 0 := by
    rw [← ByteOrder.toList_toBE_zero_right, ByteOrder.ofBE_toBE_of_lt (by positivity)]
  have hbe : ByteOrder.ofBE (bytes ++ List.replicate (32 - bytes.length) 0) =
      ByteOrder.ofBE bytes * 2 ^ (8 * (32 - bytes.length)) := by
    rw [ByteOrder.ofBE_append, hzeros, List.length_replicate, Nat.add_zero, Nat.pow_mul]
  have hlt : ByteOrder.ofBE (bytes ++ List.replicate (32 - bytes.length) 0) < 2 ^ 256 := by
    have := ByteOrder.ofBE_lt (bytes ++ List.replicate (32 - bytes.length) (0 : UInt8))
    rwa [List.length_append, List.length_replicate,
      show bytes.length + (32 - bytes.length) = 32 by omega,
      show (256 : Nat) ^ 32 = 2 ^ 256 by norm_num] at this
  have hwordZero : word.toNat % 2 ^ (256 - 8 * bytes.length) = 0 := by
    rw [hword, ulit_toNat' _ hlt, hbe, show 8 * (32 - bytes.length) = 256 - 8 * bytes.length by
      omega]
    exact Nat.mul_mod_left _ _
  unfold longDataTailMaskedWord
  rw [hmask, hremNat]
  exact u256_land_high_mask_eq_self word (by omega) hwordZero

/-! ## Loop guards -/

theorem longDataLoopContinue (len : U256) {i : Nat} (hi : i < len.toNat / 32) :
    isZero (lessThan (longDataWordsLoopIndex 0 i) (bitwiseAnd len (bitwiseNot 31))) = 0 := by
  have hle : 32 * (len.toNat / 32) ≤ len.toNat := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
  have := len.isLt
  rw [ult_one (by
    rw [longDataWordsLoopIndex_zero_ofNat, ulit_toNat' _ (by omega), longDataCutoff_toNat]
    omega)]
  decide

theorem longDataLoopDone (len : U256) :
    lessThan (longDataWordsLoopIndex 0 (len.toNat / 32)) (bitwiseAnd len (bitwiseNot 31)) = 0 := by
  have hle : 32 * (len.toNat / 32) ≤ len.toNat := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
  have := len.isLt
  apply ult_zero
  rw [longDataWordsLoopIndex_zero_ofNat, ulit_toNat' _ (by omega), longDataCutoff_toNat]
  omega

/-! ## The clearing loop's `SSTORE`s -/

theorem sstoreZero_clearDataWordsForwardFrom_comm
    (owner : Address) (σ : TransactionState) (base idx slot : U256) :
    ∀ fuel,
      sstoreState (clearDataWordsForwardFrom owner σ base idx fuel) owner (U256.toBeBytes slot) 0 =
        clearDataWordsForwardFrom owner (sstoreState σ owner (U256.toBeBytes slot) 0) base idx fuel
  | 0 => rfl
  | n + 1 => by
      simp only [clearDataWordsForwardFrom]
      rw [sstoreZero_clearDataWordsForwardFrom_comm owner _ base (1 + idx) slot n]
      by_cases hne : slot = base + idx
      · subst hne; rfl
      · rw [sstoreState_comm σ owner (base + idx) 0 slot 0 (Ne.symm hne)]

theorem clearDataWordsForwardFrom_split
    {owner : Address} {τ : TransactionState} {base idx : U256} :
    ∀ (pref tail : Nat),
      clearDataWordsForwardFrom owner τ base idx (pref + tail) =
        clearDataWordsForwardFrom owner
          (clearDataWordsForwardFrom owner τ base (clearDataWordsLoopIndex idx pref) tail)
          base idx pref
  | 0, tail => by simp [clearDataWordsForwardFrom, clearDataWordsLoopIndex]
  | pref + 1, tail => by
      rw [show pref + 1 + tail = pref + tail + 1 by omega]
      simp only [clearDataWordsForwardFrom]
      rw [clearDataWordsForwardFrom_split (τ := sstoreState τ owner (U256.toBeBytes (base + idx)) 0)
        (idx := 1 + idx) pref tail,
        ← sstoreZero_clearDataWordsForwardFrom_comm, clearDataWordsLoopIndex_succ_base]
      rfl

theorem clearDataWordsForwardFrom_succ_last {base : U256}
    {owner : Address} {τ : TransactionState} :
    ∀ (i fuel : Nat),
      clearDataWordsForwardFrom owner τ base (BitVec.ofNat 256 i) (fuel + 1) =
        sstoreState (clearDataWordsForwardFrom owner τ base (BitVec.ofNat 256 i) fuel) owner
          (U256.toBeBytes (base + BitVec.ofNat 256 (i + fuel))) 0
  | i, 0 => by simp [clearDataWordsForwardFrom]
  | i, fuel + 1 => by
      have ih := clearDataWordsForwardFrom_succ_last (base := base) (owner := owner)
        (τ := sstoreState τ owner (U256.toBeBytes (base + BitVec.ofNat 256 i)) 0)
        (i + 1) fuel
      rw [clearDataWordsForwardFrom, u256_one_add_ofNat, ih, clearDataWordsForwardFrom,
        u256_one_add_ofNat, show i + 1 + fuel = i + (fuel + 1) by omega]

theorem clearDataWordsForwardFrom_shift_ofNat {base : U256}
    {owner : Address} {σ : TransactionState} :
    ∀ (offset : Nat) (idx : U256) (fuel : Nat),
      offset + fuel < 2 ^ 251 →
      clearDataWordsForwardFrom owner σ (base + BitVec.ofNat 256 offset) idx fuel =
        clearDataWordsForwardFrom owner σ base (BitVec.ofNat 256 offset + idx) fuel
  | offset, idx, 0, _hbound => rfl
  | offset, idx, fuel + 1, hbound => by
      simp only [clearDataWordsForwardFrom]
      rw [clearDataWordsForwardFrom_shift_ofNat offset (1 + idx) fuel (by omega),
        BitVec.add_assoc base]
      congr 1
      rw [BitVec.add_comm (BitVec.ofNat 256 offset), BitVec.add_assoc, BitVec.add_comm idx]

/-- General append/split for the forward zeroing fold: running `fuel + tail` clears is running
    `tail` more clears from the advanced cursor after the first `fuel`. -/
theorem clearDataWordsForwardFrom_append_gen (owner : Address) (base : U256) :
    ∀ (fuel : Nat) (τ : TransactionState) (idx : U256) (tail : Nat),
      clearDataWordsForwardFrom owner τ base idx (fuel + tail) =
        clearDataWordsForwardFrom owner
          (clearDataWordsForwardFrom owner τ base idx fuel) base
          (BitVec.ofNat 256 fuel + idx) tail
  | 0, τ, idx, tail => by
      simp only [Nat.zero_add, clearDataWordsForwardFrom]
      rw [show BitVec.ofNat 256 0 + idx = idx by simp]
  | fuel + 1, τ, idx, tail => by
      rw [show fuel + 1 + tail = (fuel + tail) + 1 by omega, clearDataWordsForwardFrom,
        clearDataWordsForwardFrom_append_gen owner base fuel _ (1 + idx) tail]
      conv_rhs => rw [clearDataWordsForwardFrom]
      rw [← u256_one_add_ofNat, BitVec.add_comm 1 (BitVec.ofNat 256 fuel), BitVec.add_assoc]

/-- Peel the final store off a `0`-based clear run: `n+1` clears equal `n` clears followed by a
    single `SSTORE` of `0` at `base + n`. -/
theorem clearDataWordsForwardFrom_append (owner : Address) (τ : TransactionState)
    (base : U256) (n : Nat) :
    clearDataWordsForwardFrom owner τ base 0 (n + 1) =
      sstoreState (clearDataWordsForwardFrom owner τ base 0 n) owner
        (U256.toBeBytes (base + BitVec.ofNat 256 n)) 0 := by
  rw [clearDataWordsForwardFrom_append_gen owner base n τ 0 1,
    show BitVec.ofNat 256 n + (0 : U256) = BitVec.ofNat 256 n by simp]
  rfl

/-- The EVM stores the short word at `slot` **then** clears the keccak-data words; the Stele write
    clears **then** stores. Since the slots are disjoint, the resulting states are equal. -/
theorem clearDataWordsForwardFrom_sstore_comm (cO : Address) (K slot sw : U256) :
    ∀ (n : Nat) (σ : TransactionState), (∀ i, i < n → slot ≠ K + BitVec.ofNat 256 i) →
      clearDataWordsForwardFrom cO (sstoreState σ cO (U256.toBeBytes slot) sw) K 0 n =
        sstoreState (clearDataWordsForwardFrom cO σ K 0 n) cO (U256.toBeBytes slot) sw
  | 0, σ, _ => rfl
  | n + 1, σ, hdisj => by
      rw [clearDataWordsForwardFrom_append, clearDataWordsForwardFrom_append,
        clearDataWordsForwardFrom_sstore_comm cO K slot sw n σ (fun i hi => hdisj i (by omega))]
      exact sstoreState_comm _ cO slot sw (K + BitVec.ofNat 256 n) 0 (hdisj n (by omega))

theorem clearDataWordsForwardFrom_double_prefix
    {owner : Address} {τ : TransactionState} {base idx : U256} :
    ∀ oldFuel newFuel : Nat, oldFuel ≤ newFuel →
      clearDataWordsForwardFrom owner
          (clearDataWordsForwardFrom owner τ base idx oldFuel) base idx newFuel =
        clearDataWordsForwardFrom owner τ base idx newFuel
  | 0, newFuel, _hle => rfl
  | oldFuel + 1, 0, hle => by omega
  | oldFuel + 1, newFuel + 1, hle => by
      simp only [clearDataWordsForwardFrom]
      rw [sstoreZero_clearDataWordsForwardFrom_comm, ← sstoreState_self_update]
      exact clearDataWordsForwardFrom_double_prefix oldFuel newFuel (by omega)

end Reasoning.Theory
