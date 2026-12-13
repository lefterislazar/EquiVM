import Reasoning.EVMWord
import Reasoning.Solc
import Reasoning.SteleEffects
import Stele.SolidityLayout
import Stele.SolidityStorage

/-!
# Storage — slot maps, Solidity storage layout, and the storage of a transaction state

Contract-agnostic layers, bottom up:

- **`SlotMap` facts**: a store at one slot leaves the others (`SlotMap.load_store_ne`), the last
  store wins (`SlotMap.store_store_self`), and a map has the words of its loads.
- **`StorageLoc` load/store facts** for the Solidity value encodings: full-slot uint256/bytes32,
  packed unsigned integers, addresses at byte offsets 0/1, packed bools.  Stele reads and writes a
  location numerically (`slot / 2^(8·offset) % 2^(8·size)`, `replaceBytes`), so these facts are
  word arithmetic; `storageLocLoad_none`/`storageLocStore_none` and `replaceBytes_toNat` are the
  general forms.
- **The Solidity bytes/string storage layout**: writing, reading, deleting, and clearing the
  length slot and the keccak-addressed data words.
- **The storage of a `TransactionState`**: EthLib's `SSTORE` (`sstoreState`), Stele's write-back
  (`OwnStorage.setOwnStorage`), and `EVM.StateEquiv` between them.  A write-back records only the
  keys whose word changes, so Stele states and EVM states agree up to `EVM.StateEquiv`, not as
  equal states.
- **`EVMStateEquiv`**: two frames with the same message and states that no read tells apart.
- **Slot-map threading** on Stele frames: proofs carry the executing account's storage map
  through `setOwnStorage evm₀ s` and meet the EVM state once, at the boundary.
-/

open ABI EthLib.Base EthLib.Execution.Evm Stele
open EthLib.Execution.State (TransactionState)
open Reasoning.Reach (solcSlotWord solcSlotWordAt)

/-! ## Slot maps -/

namespace Stele.SlotMap

theorem load_eq_getD (s : SlotMap) (k : U256) : s.load k = s.getD (U256.toBeBytes k) 0 := rfl

/-- The word at a key after a store: the stored word at its key (zero erases, and reads 0). -/
theorem getD_store (s : SlotMap) (k v : U256) (key : Bytes32) :
    (s.store k v).getD key 0 = if key = U256.toBeBytes k then v else s.getD key 0 := by
  unfold store
  split_ifs with hv hk hk
  · subst hk; rw [Std.ExtTreeMap.getD_erase_self, hv]
  · rw [Std.ExtTreeMap.getD_erase]
    simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hk]
  · subst hk; rw [Std.ExtTreeMap.getD_insert_self]
  · rw [Std.ExtTreeMap.getD_insert]
    simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hk]

theorem load_store (s : SlotMap) (k v r : U256) :
    (s.store k v).load r = if r = k then v else s.load r := by
  rw [load_eq_getD, getD_store]
  by_cases h : r = k
  · simp [h]
  · have : U256.toBeBytes r ≠ U256.toBeBytes k := fun he => h (U256.toBeBytes_inj he)
    simp [h, this, load_eq_getD]

@[simp] theorem load_store_self (s : SlotMap) (k v : U256) : (s.store k v).load k = v := by
  simp [load_store]

theorem load_store_ne (s : SlotMap) {k r : U256} (v : U256) (h : r ≠ k) :
    (s.store k v).load r = s.load r := by
  simp [load_store, h]

/-- The last store at a slot wins. -/
@[simp] theorem store_store_self (s : SlotMap) (k v₁ v₂ : U256) :
    (s.store k v₁).store k v₂ = s.store k v₂ := by
  unfold store
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  by_cases h₁ : v₁ = 0 <;> by_cases h₂ : v₂ = 0 <;>
    simp only [h₁, h₂, ite_true, ite_false] <;>
    by_cases hk : U256.toBeBytes k = key <;>
    simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, hk]

/-- A map without a zero word: `OwnStorage.ownStorage` builds one, and stores keep it so. -/
abbrev NoZero (s : SlotMap) : Prop := ∀ k : Bytes32, s[k]? ≠ some 0

theorem NoZero.store {s : SlotMap} (h : s.NoZero) (k v : U256) : (s.store k v).NoZero := by
  intro key
  unfold SlotMap.store
  split_ifs with hv
  · rw [Std.ExtTreeMap.getElem?_erase]
    split
    · simp
    · exact h key
  · rw [Std.ExtTreeMap.getElem?_insert]
    split
    · intro h'
      exact hv (Option.some.inj h')
    · exact h key

/-- A map without a zero word is the map of its loads. -/
theorem getElem?_of_noZero {s : SlotMap} (h : s.NoZero) (key : Bytes32) :
    s[key]? = if s.getD key 0 = 0 then none else some (s.getD key 0) := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases hk : s[key]? with
  | none => simp
  | some v =>
    have : v ≠ 0 := fun hv => h key (by rw [hk, hv])
    simp only [Option.getD_some]
    rw [if_neg this]

/-- Two maps without a zero word that read alike are equal. -/
theorem ext_getD {s t : SlotMap} (hs : s.NoZero) (ht : t.NoZero)
    (h : ∀ key, s.getD key 0 = t.getD key 0) : s = t := by
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  rw [getElem?_of_noZero hs, getElem?_of_noZero ht, h]

end Stele.SlotMap

namespace Reasoning.Theory

/-! ## Ordered maps -/

/-- Lookup-level same-key overwrite for `ExtTreeMap.insert`. -/
theorem extTreeMap_get?_insert_insert_self {α β : Type}
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (write read : α) (v1 v2 : β) :
    ((m.insert write v1).insert write v2).get? read =
      (m.insert write v2).get? read := by
  simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
  split <;> rfl

theorem extTreeMap_insert_insert_self {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (key : α) (v1 v2 : β) :
    (m.insert key v1).insert key v2 = m.insert key v2 := by
  apply Std.ExtTreeMap.ext_getElem?
  intro read
  simpa only [Std.ExtTreeMap.get?_eq_getElem?] using
    extTreeMap_get?_insert_insert_self m key read v1 v2

/-! ## Addresses and mapping keys

A word read from storage or the stack becomes an address by `toAddressMasked`; ABI decoding
builds `ByteOrder.toBE 20 n`.  They are the same address (`toBE_twenty_eq_toAddressMasked`). -/

theorem toBE_twenty_eq_toAddressMasked (w : U256) :
    ByteOrder.toBE 20 w.toNat = toAddressMasked w :=
  Vector.toList_inj.mp (toList_toAddressMasked w).symm

theorem toU256_toAddressMasked_of_canonical {w : U256} (hcanon : w.toNat < 2 ^ 160) :
    (toAddressMasked w).toU256 = w :=
  BitVec.eq_of_toNat_eq (by rw [toNat_toU256_toAddressMasked]; exact Nat.mod_eq_of_lt hcanon)

theorem keyValueToWord_address (a : Address) :
    keyValueToWord (.address a) = a.toU256 := rfl

theorem keyValueToWord_address_of_canonical (w : U256)
    (hcanon : w.toNat < 2 ^ 160) :
    keyValueToWord (.address (toAddressMasked w)) = w :=
  toU256_toAddressMasked_of_canonical hcanon

theorem keyValueToWord_address_ofNat_mask (w : U256) :
    keyValueToWord (.address (toAddressMasked w)) = bitwiseAnd solcAddrMask w := by
  rw [keyValueToWord_address]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toU256_toAddressMasked, show bitwiseAnd solcAddrMask w = bitwiseAnd w solcAddrMask
    from BitVec.and_comm _ _, solcAddrMask_and_toNat]

theorem keyValueToWord_uint256 (w : U256) :
    keyValueToWord (.int (Int.ofNat w.toNat)) = w := by
  simp [keyValueToWord, U256.fromSigned]

theorem keyValueToWord_fixedBytes32 (w : U256) :
    keyValueToWord (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes w).toList)) = w := by
  have h := U256.fromBeBytes_toBeBytes w
  simp only [keyValueToWord, Vector.length_toList, ite_true, Nat.sub_self, Nat.mul_zero,
    Nat.pow_zero, Nat.mul_one]
  simpa [U256.fromBeBytes] using h

theorem keyValueToWord_int_ofNat_of_lt {n : Nat} (hn : n < 2 ^ 256) :
    keyValueToWord (.int (Int.ofNat n)) = BitVec.ofNat 256 n := by
  have hto : (BitVec.ofNat 256 n).toNat = n := ulit_toNat' n hn
  simpa [hto] using keyValueToWord_uint256 (BitVec.ofNat 256 n)

theorem keyValueToWord_uint256_natCast (w : U256) :
    keyValueToWord (.int ((w.toNat : Nat) : Int)) = w := by
  simpa using keyValueToWord_uint256 w

/-! ## Loads and stores at a location

`storageLocLoad` reads bytes `offset … offset + size - 1` of the slot word, counted from the least
significant byte, as the number `slot / 2^(8·offset) % 2^(8·size)`; `storageLocStore` writes them
with `replaceBytes`.  These are the general forms for a location with no bit offset. -/

theorem storageLocLoad_none (s : SlotMap) (loc : StorageLoc) (h : loc.bitOffset = none) :
    storageLocLoad s loc =
      wordToElem loc.type (BitVec.ofNat 256
        ((s.load loc.slot).toNat / 2 ^ (8 * loc.offset.val) % 2 ^ (8 * loc.size.val))) := by
  unfold storageLocLoad
  rw [h]

theorem storageLocStore_none (s : SlotMap) (loc : StorageLoc) (h : loc.bitOffset = none)
    (v : Value) :
    storageLocStore s loc v = (valueToWord v).map fun w =>
      s.store loc.slot (replaceBytes (s.load loc.slot) w loc.offset.val loc.size.val) := by
  unfold storageLocStore storageLocWriteWord
  rw [h]
  cases valueToWord v <;> rfl

theorem storageLocStore_int_some (s : SlotMap) (loc : StorageLoc) (n : Int) :
    ∃ s', storageLocStore s loc (.int n) = some s' := by
  unfold storageLocStore
  simp only [valueToWord, bind, Option.bind, pure]
  exact ⟨_, rfl⟩

theorem land_clearLow (n k : Nat) (hk : k ≤ 256) (hn : n < 2 ^ 256) :
    n &&& ((2 : Nat) ^ 256 - 2 ^ k) = (n / 2 ^ k) * 2 ^ k :=
  natLandClearLow n k hk hn

theorem lor_shift_add (a b k : Nat) (ha : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k :=
  nat_lor_shift_add a b k ha

/-- `n / d * d + x` stays below `M` when `d` divides `M`, `n < M` and `x < d`. -/
private theorem div_mul_add_lt {n x d M : Nat} (hd : d ∣ M) (hn : n < M) (hx : x < d) :
    n / d * d + x < M := by
  have h1 : n / d + 1 ≤ M / d := Nat.div_lt_div_of_lt_of_dvd hd hn
  have h2 : (n / d + 1) * d ≤ M / d * d := Nat.mul_le_mul_right d h1
  rw [Nat.div_mul_cancel hd, Nat.add_mul, Nat.one_mul] at h2
  omega

/-- The number `replaceBytes` builds is a word: it needs no reduction. -/
theorem replaceBytes_toNat (slot w : U256) (start size : Nat) (h : start + size ≤ 32) :
    (replaceBytes slot w start size).toNat =
      slot.toNat % 2 ^ (8 * start) + w.toNat % 2 ^ (8 * size) * 2 ^ (8 * start)
        + slot.toNat / 2 ^ (8 * (start + size)) * 2 ^ (8 * (start + size)) := by
  unfold replaceBytes
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hAB : (2 : Nat) ^ (8 * (start + size)) = 2 ^ (8 * start) * 2 ^ (8 * size) := by
    rw [Nat.mul_add, Nat.pow_add]
  have hdvd : (2 : Nat) ^ (8 * (start + size)) ∣ 2 ^ 256 :=
    Nat.pow_dvd_pow 2 (by omega)
  have hlow : slot.toNat % 2 ^ (8 * start) + w.toNat % 2 ^ (8 * size) * 2 ^ (8 * start) <
      2 ^ (8 * (start + size)) := by
    rw [hAB]
    have hA := Nat.mod_lt slot.toNat (Nat.two_pow_pos (8 * start))
    have hB := Nat.mod_lt w.toNat (Nat.two_pow_pos (8 * size))
    have hmul : (w.toNat % 2 ^ (8 * size) + 1) * 2 ^ (8 * start) ≤
        2 ^ (8 * size) * 2 ^ (8 * start) := Nat.mul_le_mul_right _ hB
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm (2 ^ (8 * start)) (2 ^ (8 * size))]
    omega
  have := div_mul_add_lt hdvd slot.isLt hlow
  omega

/-- A full-slot store writes the word. -/
theorem replaceBytes_full (slot w : U256) : replaceBytes slot w 0 32 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [replaceBytes_toNat _ _ _ _ (by decide)]
  rw [show 8 * (0 + 32) = 256 from rfl, Nat.div_eq_of_lt slot.isLt]
  simp [Nat.mod_eq_of_lt w.isLt, Nat.mod_one]

/-- A full-slot read reads the word. -/
theorem ofNat_full_read (x : U256) :
    BitVec.ofNat 256 (x.toNat / 2 ^ (8 * (0 : Fin 32).val) % 2 ^ (8 * (32 : Fin 33).val)) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

/-- A read of the low `n` bytes is the word under the mask `2^(8n) - 1`. -/
theorem ofNat_low_read (x : U256) (n : Nat) (hn : 8 * n ≤ 256) :
    BitVec.ofNat 256 (x.toNat / 2 ^ (8 * 0) % 2 ^ (8 * n)) =
      bitwiseAnd x (BitVec.ofNat 256 (2 ^ (8 * n) - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (2 : Nat) ^ (8 * n) - 1 < 2 ^ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn
    omega
  have hlt : x.toNat % 2 ^ (8 * n) < 2 ^ 256 := lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  rw [uland_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt hlt

theorem div_eq_ofNat_div (a b : U256) (hb : b ≠ 0) :
    div a b = BitVec.ofNat 256 (a.toNat / b.toNat) := by
  unfold div
  rw [if_neg hb]

/-! ## Full-slot uint256 storage -/

def uint256Loc (slot : U256) : StorageLoc :=
  { slot := slot, offset := 0, size := 32, hbound := by decide,
    type := .int (.uint ⟨256, by decide⟩) }

theorem storageLocLoad_uint256 (s : SlotMap) (slot : U256) :
    storageLocLoad s (uint256Loc slot) =
      .int (Int.ofNat (s.load slot).toNat) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [uint256Loc]
  rw [ofNat_full_read]
  simp only [wordToElem]
  rw [normalizeInt_uint256_word]

theorem storageLocStore_uint256_int (s : SlotMap) (slot : U256) (n : Int) :
    storageLocStore s (uint256Loc slot) (.int n) =
      some (s.store slot (U256.fromSigned n)) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [uint256Loc, valueToWord, pure, Option.map_some]
  rw [show (0 : Fin 32).val = 0 from rfl, show (32 : Fin 33).val = 32 from rfl, replaceBytes_full]

theorem storageLocStore_uint256 (s : SlotMap) (slot val : U256) :
    storageLocStore s (uint256Loc slot) (.int (Int.ofNat val.toNat)) =
      some (s.store slot val) := by
  rw [storageLocStore_uint256_int,
    show U256.fromSigned (Int.ofNat val.toNat) = val from keyValueToWord_uint256 val]

theorem storageLocStore_uint256_succ (s : SlotMap) (slot val : U256) :
    storageLocStore s (uint256Loc slot) (.int (Int.ofNat val.toNat + 1)) =
      some (s.store slot (val + (1 : U256))) := by
  rw [storageLocStore_uint256_int]
  congr 2

theorem storageLocStore_uint256_ofNat (s : SlotMap) (slot : U256) (n : Nat) :
    storageLocStore s (uint256Loc slot) (.int (Int.ofNat n)) =
      some (s.store slot (BitVec.ofNat 256 (Int.ofNat n).toNat)) := by
  rw [storageLocStore_uint256_int]
  simp [U256.fromSigned]

theorem storageLocStore_word_int_some
    (s : SlotMap) (slot : U256) (n : Int) :
    ∃ s', storageLocStore s (uint256Loc slot) (.int n) = some s' :=
  ⟨_, storageLocStore_uint256_int s slot n⟩

/-! ## Full-slot bytes32 storage -/

def bytes32Loc (slot : U256) : StorageLoc :=
  { slot := slot, offset := 0, size := 32, hbound := by decide,
    type := .bytes ⟨31, by decide⟩ }

theorem storageLocLoad_bytes32 (s : SlotMap) (slot : U256) :
    storageLocLoad s (bytes32Loc slot) =
      .fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes (s.load slot)).toList) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [bytes32Loc]
  rw [ofNat_full_read]
  simp [wordToElem]

theorem storageLocStore_bytes32 (s : SlotMap) (slot word : U256) (v : Value)
    (hval : valueToWord v = some word) :
    storageLocStore s (bytes32Loc slot) v = some (s.store slot word) := by
  rw [storageLocStore_none _ _ rfl, hval]
  simp only [bytes32Loc, Option.map_some]
  rw [show (0 : Fin 32).val = 0 from rfl, show (32 : Fin 33).val = 32 from rfl, replaceBytes_full]

theorem valueToWord_bytes32_word (word : U256) :
    valueToWord (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes word).toList)) = some word := by
  have h := keyValueToWord_fixedBytes32 word
  simp only [keyValueToWord, Vector.length_toList, ite_true] at h
  simp only [valueToWord, Vector.length_toList, ite_true]
  simpa using h

/-! ## Packed unsigned integer storage -/

theorem storageLocLoad_uint_offset0 (s : SlotMap) (slot : U256)
    (size : Fin 33) (width : ABI.BitWidth)
    {hbound : (0 : Fin 32).val + size.val - 1 < 32}
    (hwidth : width.val = 8 * size.val) (hbits : 8 * size.val ≤ 256) :
    storageLocLoad s
        { slot := slot, offset := 0, size := size, hbound := hbound,
          type := .int (.uint width) } =
      .int (Int.ofNat (bitwiseAnd (s.load slot)
        (BitVec.ofNat 256 (2 ^ (8 * size.val) - 1))).toNat) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [Fin.val_zero]
  rw [ofNat_low_read _ _ hbits]
  simp only [wordToElem]
  rw [normalizeInt_uint_eq_self]
  · exact Int.natCast_nonneg _
  · apply Int.ofNat_lt.mpr
    rw [uland_toNat, EVM.twoPow, hwidth]
    exact lt_of_le_of_lt (Nat.and_le_right) (by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := Nat.two_pow_pos (8 * size.val)
      omega)

theorem storageLocLoad_uint_offset (s : SlotMap) (slot : U256)
    (offset : Fin 32) (size : Fin 33) (width : ABI.BitWidth)
    {hbound : offset.val + size.val - 1 < 32}
    (hwidth : width.val = 8 * size.val)
    (hoff : 8 * offset.val < 256) (hsize : 8 * size.val ≤ 256) :
    storageLocLoad s
        { slot := slot, offset := offset, size := size, hbound := hbound,
          type := .int (.uint width) } =
      .int (Int.ofNat (bitwiseAnd
        (div (s.load slot) (BitVec.ofNat 256 (256 ^ offset.val)))
          (BitVec.ofNat 256 (256 ^ size.val - 1))).toNat) := by
  rw [storageLocLoad_none _ _ rfl]
  have hpow : ∀ n : Nat, (256 : Nat) ^ n = 2 ^ (8 * n) := fun n => by
    rw [Nat.pow_mul]
  have hoffLt : (2 : Nat) ^ (8 * offset.val) < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hoff
  have hdiv : div (s.load slot) (BitVec.ofNat 256 (256 ^ offset.val)) =
      BitVec.ofNat 256 ((s.load slot).toNat / 2 ^ (8 * offset.val)) := by
    rw [div_eq_ofNat_div, hpow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoffLt]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [hpow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoffLt] at this
    simp at this
  have hq : (s.load slot).toNat / 2 ^ (8 * offset.val) < 2 ^ 256 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (s.load slot).isLt
  have hmask : (2 : Nat) ^ (8 * size.val) - 1 < 2 ^ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hsize
    omega
  have hword : BitVec.ofNat 256 ((s.load slot).toNat / 2 ^ (8 * offset.val) % 2 ^ (8 * size.val)) =
      bitwiseAnd (div (s.load slot) (BitVec.ofNat 256 (256 ^ offset.val)))
        (BitVec.ofNat 256 (256 ^ size.val - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hdiv, uland_toNat, hpow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hq)
  rw [hword]
  simp only [wordToElem]
  rw [normalizeInt_uint_eq_self]
  · exact Int.natCast_nonneg _
  · apply Int.ofNat_lt.mpr
    rw [uland_toNat, EVM.twoPow, hwidth]
    refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [BitVec.toNat_ofNat, hpow, Nat.mod_eq_of_lt hmask]
    have := Nat.two_pow_pos (8 * size.val)
    omega

/-- A one-byte unsigned store at offset 0: the low byte of the slot becomes `value`. -/
theorem storageLocStore_uint8 (s : SlotMap) (slot value : U256)
    (hc : value.toNat < 256) :
    storageLocStore s
      { slot := slot, offset := 0, size := 1, hbound := by decide,
        type := .int (.uint ⟨8, by decide⟩) }
      (.int (Int.ofNat value.toNat)) =
      some (s.store slot
        (bitwiseOr (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256))) value)) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [valueToWord, pure, Option.map_some]
  rw [show U256.fromSigned (Int.ofNat value.toNat) = value from keyValueToWord_uint256 value]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  rw [replaceBytes_toNat _ _ _ _ (by decide)]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add,
    Nat.mul_one]
  rw [u256_lor_toNat_exact, uland_toNat]
  have hlnot : (bitwiseNot (255 : U256)).toNat = 2 ^ 256 - 2 ^ 8 := by decide
  have hc8 : value.toNat < 2 ^ 8 := by simpa using hc
  rw [hlnot, land_clearLow _ 8 (by norm_num) (s.load slot).isLt, Nat.mod_eq_of_lt hc8,
    Nat.lor_comm, lor_shift_add value.toNat _ 8 hc8]

/-! ## Solidity bytes/string storage layout -/

theorem div_two_eq (header : U256) : div header (2 : U256) = header / 2 := by
  apply BitVec.eq_of_toNat_eq
  rw [div_eq_ofNat_div _ _ (by decide), BitVec.toNat_udiv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) header.isLt)

theorem lessThan_eq_ite (a b : U256) : lessThan a b = if a < b then 1 else 0 := by
  simp [lessThan, BitVec.lt_def]

theorem solidityDecodeBytesLengthHeader_zero :
    solidityDecodeBytesLengthHeader (0 : U256) = .ok 0 := by
  rfl

theorem solidityDecodeBytesLengthHeader_short_valid {header len : U256}
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256))
    (hlen : len = bitwiseAnd (div header (2 : U256)) (127 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    solidityDecodeBytesLengthHeader header = .ok len.toNat := by
  rw [div_two_eq] at hlen
  rw [lessThan_eq_ite] at hvalid
  simp only [bitwiseAnd] at hflag hlen hvalid
  rw [hflag] at hvalid
  simp only [solidityDecodeBytesLengthHeader, hflag, ite_true, ← hlen]
  rw [if_neg hvalid]

theorem solidityDecodeBytesLengthHeader_long_valid {header len : U256}
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256))
    (hlen : len = div header (2 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    solidityDecodeBytesLengthHeader header = .ok len.toNat := by
  rw [div_two_eq] at hlen
  rw [lessThan_eq_ite] at hvalid
  simp only [bitwiseAnd] at hflag hvalid
  simp only [solidityDecodeBytesLengthHeader, hflag, ite_false, ← hlen]
  rw [if_neg hvalid]

theorem ult_ne_zero_toNat_lt {a b : U256} (h : lessThan a b ≠ (0 : U256)) :
    a.toNat < b.toNat := by
  by_contra hlt
  exact h (ult_zero (by omega))

theorem solidityShortBytesValid_lt32 {len : U256}
    (hvalid0 : ((0 : U256) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    len.toNat < 32 := by
  have hltNe : lessThan len (32 : U256) ≠ (0 : U256) := by
    intro hltZero
    exact hvalid0 (by rw [hltZero]; rfl)
  simpa using ult_ne_zero_toNat_lt hltNe

theorem checkBytesPacked_of_load_land_one_zero {s : SlotMap}
    {base header : U256}
    (hload : s.load base = header)
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256)) :
    checkBytesPacked base s = true := by
  have hmod : header.toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat hflag
    rw [uInt256_land_one_toNat] at h
    simpa using h
  simp [checkBytesPacked, hload, hmod]

theorem checkBytesPacked_of_load_land_one_ne_zero {s : SlotMap}
    {base header : U256}
    (hload : s.load base = header)
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256)) :
    checkBytesPacked base s = false := by
  have hmod : header.toNat % 2 ≠ 0 := by
    intro h0
    apply hflag
    apply BitVec.eq_of_toNat_eq
    rw [uInt256_land_one_toNat, h0]
    rfl
  simp [checkBytesPacked, hload, hmod]

/-! ## Solidity address storage at byte offset 0 -/

def addressOffset0Loc (slot : U256) : StorageLoc :=
  { slot := slot, offset := 0, size := 20, hbound := by decide, type := .address }

theorem storageLocLoad_address_offset0 (s : SlotMap) (slot : U256) :
    storageLocLoad s (addressOffset0Loc slot) =
      .address (toAddressMasked (bitwiseAnd (s.load slot) solcAddrMask)) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [addressOffset0Loc, wordToElem]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [solcAddrMask_and_toNat, BitVec.toNat_ofNat]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) (s.load slot).isLt)

def setAddressOffset0Word (old addr : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot solcAddrMask)) (bitwiseAnd addr solcAddrMask)

theorem addressOffset0High160Mask_toNat (old : U256) :
    (bitwiseAnd old (bitwiseNot solcAddrMask)).toNat =
      (old.toNat / 2 ^ 160) * 2 ^ 160 := by
  rw [uland_toNat]
  have hlnot : (bitwiseNot solcAddrMask).toNat = 2 ^ 256 - 2 ^ 160 := by decide
  rw [hlnot, land_clearLow old.toNat 160 (by norm_num) old.isLt]

theorem setAddressOffset0Nat_lt_size (old addr : U256)
    (hcanon : addr.toNat < 2 ^ 160) :
    addr.toNat + (old.toNat / 2 ^ 160) * 2 ^ 160 < 2 ^ 256 := by
  have := div_mul_add_lt (d := 2 ^ 160) (M := 2 ^ 256) (Nat.pow_dvd_pow 2 (by decide))
    old.isLt hcanon
  omega

theorem setAddressOffset0Word_toNat (old addr : U256)
    (hcanon : addr.toNat < 2 ^ 160) :
    (setAddressOffset0Word old addr).toNat =
      addr.toNat + (old.toNat / 2 ^ 160) * 2 ^ 160 := by
  unfold setAddressOffset0Word
  rw [u256_lor_toNat_exact, addressOffset0High160Mask_toNat, solcAddrMask_and_toNat,
    Nat.mod_eq_of_lt hcanon]
  rw [Nat.lor_comm, lor_shift_add addr.toNat (old.toNat / 2 ^ 160) 160 hcanon]

theorem setAddressOffset0Word_eq (old addr : U256)
    (hcanon : addr.toNat < 2 ^ 160) :
    setAddressOffset0Word old addr =
      BitVec.ofNat 256 (addr.toNat + (old.toNat / 2 ^ 160) * 2 ^ 160) := by
  apply BitVec.eq_of_toNat_eq
  rw [setAddressOffset0Word_toNat old addr hcanon,
    ulit_toNat' _ (setAddressOffset0Nat_lt_size old addr hcanon)]

theorem valueToWord_address_ofNat_canonical (addr : U256)
    (hcanon : addr.toNat < 2 ^ 160) :
    valueToWord (.address (toAddressMasked addr)) = some addr := by
  simp [valueToWord, toU256_toAddressMasked_of_canonical hcanon, pure]

theorem storageLocStore_address_offset0 (s : SlotMap)
    (slot addr : U256) (hcanon : addr.toNat < 2 ^ 160) :
    storageLocStore s (addressOffset0Loc slot) (.address (toAddressMasked addr)) =
      some (s.store slot (setAddressOffset0Word (s.load slot) addr)) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_address_ofNat_canonical addr hcanon]
  simp only [addressOffset0Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  rw [replaceBytes_toNat _ _ _ _ (by decide), setAddressOffset0Word_toNat _ _ hcanon]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one]
  rw [show (8 * (20 : Fin 33).val) = 160 from rfl, Nat.mod_eq_of_lt hcanon]

/-! ## Solidity address storage at byte offset 1 -/

theorem storageLocLoad_address_offset1 (s : SlotMap) (slot : U256)
    {hbound : (1 : Fin 32).val + (20 : Fin 33).val - 1 < 32} :
    storageLocLoad s
        { slot := slot, offset := 1, size := 20, hbound := hbound, type := .address } =
      .address (toAddressMasked
        (bitwiseAnd (div (s.load slot) (256 : U256)) solcAddrMask)) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [wordToElem]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [solcAddrMask_and_toNat, div_eq_ofNat_div _ _ (by decide), BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have h1 : ((1 : Fin 32) : Nat) = 1 := rfl
  have h20 : ((20 : Fin 33) : Nat) = 20 := rfl
  have h256 : (256 : U256).toNat = 256 := rfl
  have hx := (s.load slot).isLt
  simp only [h1, h20, h256, Nat.reduceMul, Nat.reducePow] at hx ⊢
  omega

/-! ## Packed bool storage at byte offset 0 -/

def boolOffset0Loc (slot : U256) : StorageLoc :=
  { slot := slot, offset := 0, size := 1, hbound := by decide, type := .bool }

def setBoolOffset0Word (old word : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot (255 : U256))) (isZero (isZero word))

theorem storageLocLoad_bool_offset0 (s : SlotMap) (slot : U256) :
    storageLocLoad s (boolOffset0Loc slot) =
      wordToElem .bool (bitwiseAnd (s.load slot) (255 : U256)) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [boolOffset0Loc, Fin.val_zero, Fin.val_one]
  rw [ofNat_low_read _ 1 (by decide)]
  rfl

theorem wordToElemBool (word : U256) :
    wordToElem .bool word = .bool (!decide (word = (0 : U256))) := by
  unfold wordToElem
  by_cases hw : word = 0
  · subst hw; rfl
  · have h : (word == 0) = false := by simpa using hw
    rw [h, decide_eq_false hw]
    rfl

theorem storageLocLoad_bool_offset0_false (s : SlotMap) (slot : U256)
    (hzero : bitwiseAnd (s.load slot) (255 : U256) = (0 : U256)) :
    storageLocLoad s (boolOffset0Loc slot) = .bool false := by
  rw [storageLocLoad_bool_offset0 s slot, hzero]
  rfl

theorem storageLocLoad_bool_offset0_true (s : SlotMap) (slot : U256)
    (hnz : bitwiseAnd (s.load slot) (255 : U256) ≠ (0 : U256)) :
    storageLocLoad s (boolOffset0Loc slot) = .bool true := by
  rw [storageLocLoad_bool_offset0 s slot, wordToElemBool, decide_eq_false hnz]
  rfl

theorem natLandClearLow8 (n : Nat) (hn : n < 2 ^ 256) :
    Nat.land n ((2 : Nat) ^ 256 - 2 ^ 8) = (n / 2 ^ 8) * 2 ^ 8 := by
  simpa using natLandClearLow n 8 (by norm_num) hn

theorem natLorShift8One (q : Nat) : Nat.lor (q * 2 ^ 8) 1 = 1 + q * 2 ^ 8 := by
  rw [nat_lor_comm, nat_lor_shift_add 1 q 8 (by norm_num)]

theorem packedSetTrueNat_lt_size (n : Nat) (hn : n < 2 ^ 256) :
    1 + 256 * (n / 256) < 2 ^ 256 := by
  have := div_mul_add_lt (d := 256) (M := 2 ^ 256) (x := 1) (by decide) hn (by decide)
  omega

theorem packedSetFalseWord_toNat (w : U256) :
    (bitwiseAnd w (bitwiseNot (255 : U256))).toNat = 256 * (w.toNat / 256) := by
  rw [uland_toNat]
  have hlnot : (bitwiseNot (255 : U256)).toNat = 2 ^ 256 - 2 ^ 8 := by decide
  rw [hlnot]
  rw [land_clearLow w.toNat 8 (by norm_num) w.isLt]
  omega

theorem packedSetFalseWord_eq (w : U256) :
    bitwiseAnd w (bitwiseNot (255 : U256)) =
      BitVec.ofNat 256 (256 * (w.toNat / 256)) := by
  apply BitVec.eq_of_toNat_eq
  rw [packedSetFalseWord_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := div_mul_add_lt (d := 256) (M := 2 ^ 256) (x := 0) (by decide) w.isLt (by decide)
  omega

theorem packedSetTrueWord_toNat (w : U256) :
    (bitwiseOr (bitwiseAnd w (bitwiseNot (255 : U256))) (1 : U256)).toNat =
      1 + 256 * (w.toNat / 256) := by
  rw [u256_lor_toNat_exact, packedSetFalseWord_toNat]
  rw [show 256 * (w.toNat / 256) = (w.toNat / 2 ^ 8) * 2 ^ 8 by omega, Nat.lor_comm,
    show (1 : U256).toNat = 1 from rfl, lor_shift_add 1 _ 8 (by norm_num)]

theorem packedSetTrueWord_eq (w : U256) :
    bitwiseOr (bitwiseAnd w (bitwiseNot (255 : U256))) (1 : U256) =
      BitVec.ofNat 256 (1 + 256 * (w.toNat / 256)) := by
  apply BitVec.eq_of_toNat_eq
  rw [packedSetTrueWord_toNat, ulit_toNat' _ (packedSetTrueNat_lt_size w.toNat w.isLt)]

theorem storageLocStore_bool_true_offset0 (s : SlotMap) (slot : U256) :
    storageLocStore s (boolOffset0Loc slot) (.bool true) =
      some (s.store slot
        (bitwiseOr (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256))) (1 : U256))) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [boolOffset0Loc, valueToWord, pure, ite_true, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  rw [replaceBytes_toNat _ _ _ _ (by decide), packedSetTrueWord_toNat]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add,
    Nat.mul_one]
  have : (1 : U256).toNat = 1 := rfl
  rw [this]
  omega

theorem storageLocStore_bool_false_offset0 (s : SlotMap) (slot : U256) :
    storageLocStore s (boolOffset0Loc slot) (.bool false) =
      some (s.store slot (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256)))) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [boolOffset0Loc, valueToWord, pure, Bool.false_eq_true, ite_false, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  rw [replaceBytes_toNat _ _ _ _ (by decide), packedSetFalseWord_toNat]
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add,
    Nat.mul_one]
  have : (0 : U256).toNat = 0 := rfl
  rw [this]
  omega

theorem storageLocStore_bool_word_offset0 (s : SlotMap) (slot word : U256) :
    storageLocStore s (boolOffset0Loc slot) (wordToElem .bool word) =
      some (s.store slot (setBoolOffset0Word (s.load slot) word)) := by
  rw [wordToElemBool]
  by_cases hzero : word = (0 : U256)
  · subst hzero
    have h : setBoolOffset0Word (s.load slot) 0 =
        bitwiseAnd (s.load slot) (bitwiseNot (255 : U256)) := by
      unfold setBoolOffset0Word
      rw [show isZero (isZero (0 : U256)) = 0 by decide]
      exact u256_lor_zero _
    rw [h, decide_eq_true rfl]
    exact storageLocStore_bool_false_offset0 s slot
  · have h : setBoolOffset0Word (s.load slot) word =
        bitwiseOr (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256))) 1 := by
      unfold setBoolOffset0Word
      rw [isZero_eq_zero_of_ne hzero, isZero_zero]
    rw [h, decide_eq_false hzero]
    exact storageLocStore_bool_true_offset0 s slot

theorem storageLocLoad_bool_offset0' (s : SlotMap) (slot : U256)
    {hbound : (0 : Fin 32).val + (1 : Fin 33).val - 1 < 32} :
    storageLocLoad s
        { slot := slot, offset := 0, size := 1, hbound := hbound, type := .bool }
      = wordToElem .bool (bitwiseAnd (s.load slot) (255 : U256)) :=
  storageLocLoad_bool_offset0 s slot

theorem storageLocLoad_bool_offset0_false' (s : SlotMap) (slot : U256)
    {hbound : (0 : Fin 32).val + (1 : Fin 33).val - 1 < 32}
    (hzero : bitwiseAnd (s.load slot) (255 : U256) = (0 : U256)) :
    storageLocLoad s
        { slot := slot, offset := 0, size := 1, hbound := hbound, type := .bool } =
      .bool false :=
  storageLocLoad_bool_offset0_false s slot hzero

theorem storageLocLoad_bool_offset0_true' (s : SlotMap) (slot : U256)
    {hbound : (0 : Fin 32).val + (1 : Fin 33).val - 1 < 32}
    (hnz : bitwiseAnd (s.load slot) (255 : U256) ≠ (0 : U256)) :
    storageLocLoad s
        { slot := slot, offset := 0, size := 1, hbound := hbound, type := .bool } =
      .bool true :=
  storageLocLoad_bool_offset0_true s slot hnz

theorem storageLocStore_bool_true_offset0' (s : SlotMap) (slot : U256)
    {hbound : (0 : Fin 32).val + (1 : Fin 33).val - 1 < 32} :
    storageLocStore s
        { slot := slot, offset := 0, size := 1, hbound := hbound, type := .bool }
        (.bool true) =
      some (s.store slot
        (bitwiseOr (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256))) (1 : U256))) :=
  storageLocStore_bool_true_offset0 s slot

/-! ## A bool at offset 0, then an address at offset 1 -/

set_option maxRecDepth 2000000 in
theorem packedAddressAfterBoolTrueNat_lt_size (old val : U256)
    (hcanon : val.toNat < 2 ^ 160) :
    1 + val.toNat * 2 ^ 8 + old.toNat / 2 ^ 168 * 2 ^ 168 < 2 ^ 256 := by
  have hlow : 1 + val.toNat * 2 ^ 8 < 2 ^ 168 := by omega
  have := div_mul_add_lt (d := 2 ^ 168) (M := 2 ^ 256) (Nat.pow_dvd_pow 2 (by decide))
    old.isLt hlow
  omega

set_option maxRecDepth 2000000 in
theorem packedAddressAfterBoolTrueWord_eq (old val : U256)
    (hcanon : val.toNat < 2 ^ 160) :
    bitwiseOr (1 : U256)
      (bitwiseOr
        (((bitwiseAnd val solcAddrMask) * (256 : U256)))
        (bitwiseAnd
          (bitwiseNot (((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))))
          old)) =
      BitVec.ofNat 256 (1 + val.toNat * 2 ^ 8 + (old.toNat / 2 ^ 168) * 2 ^ 168) := by
  have hmask : (bitwiseNot (((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256)))).toNat =
      2 ^ 256 - 2 ^ 168 := by decide
  have hclean : bitwiseAnd val solcAddrMask = val := solcAddrMask_clean hcanon
  have hshiftlt : val.toNat * 2 ^ 8 < 2 ^ 256 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [u256_lor_toNat_exact, u256_lor_toNat_exact, hclean, BitVec.toNat_mul, uland_toNat, hmask,
    show (256 : U256).toNat = 2 ^ 8 from rfl, Nat.mod_eq_of_lt hshiftlt,
    show (1 : U256).toNat = 1 from rfl]
  rw [show (2 ^ 256 - 2 ^ 168) &&& old.toNat = old.toNat / 2 ^ 168 * 2 ^ 168 by
    rw [Nat.land_comm]; exact land_clearLow old.toNat 168 (by norm_num) old.isLt]
  exact (nat_lor_packed_bool_address_high val.toNat (old.toNat / 2 ^ 168) hcanon).trans
    (ulit_toNat' _ (packedAddressAfterBoolTrueNat_lt_size old val hcanon)).symm

theorem storageLocStore_address_offset1_after_bool_true (s : SlotMap)
    (slot val : U256) (hcanon : val.toNat < 2 ^ 160)
    {hbound : (1 : Fin 32).val + (20 : Fin 33).val - 1 < 32} :
    storageLocStore
        (s.store slot
          (bitwiseOr (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256))) (1 : U256)))
        { slot := slot, offset := 1, size := 20, hbound := hbound, type := .address }
        (.address (toAddressMasked val)) =
      some ((s.store slot
          (bitwiseOr (bitwiseAnd (s.load slot) (bitwiseNot (255 : U256))) (1 : U256))).store
        slot
        (bitwiseOr (1 : U256)
          (bitwiseOr
            (((bitwiseAnd val solcAddrMask) * (256 : U256)))
            (bitwiseAnd
              (bitwiseNot (((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))))
              (s.load slot))))) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_address_ofNat_canonical val hcanon]
  simp only [Option.map_some, SlotMap.load_store_self]
  congr 2
  rw [packedAddressAfterBoolTrueWord_eq _ _ hcanon]
  apply BitVec.eq_of_toNat_eq
  rw [replaceBytes_toNat _ _ _ _ (by decide), packedSetTrueWord_toNat,
    ulit_toNat' _ (packedAddressAfterBoolTrueNat_lt_size _ _ hcanon)]
  have h1 : ((1 : Fin 32) : Nat) = 1 := rfl
  have h20 : ((20 : Fin 33) : Nat) = 20 := rfl
  have hc := hcanon
  have hx := (s.load slot).isLt
  simp only [h1, h20, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hc hx ⊢
  omega

/-! ## Address equalities -/

theorem canonicalAddress_eq_zero_iff (value : U256)
    (hc : value.toNat < 2 ^ 160) :
    toAddressMasked value = ByteOrder.toBE 20 0 ↔ value = (0 : U256) := by
  constructor
  · intro h
    have hv := congrArg Address.toU256 h
    rw [toU256_toAddressMasked_of_canonical hc] at hv
    rw [hv]
    decide
  · intro h
    rw [h]
    decide

theorem sourceAddress_eq_iff (I : Message fork) (w : U256)
    (hc : w.toNat < 2 ^ 160) :
    I.caller = toAddressMasked w ↔ solcSourceWord I = w := by
  constructor
  · intro h
    rw [solcSourceWord, h, toU256_toAddressMasked_of_canonical hc]
  · intro h
    rw [← h, solcSourceWord, toAddressMasked_toU256]

/-! ## Solidity bytes/string backend -/

theorem solidityBytesBaseSlotAndLength?_ok_of_layout
    {layout : StorageLayout}
    {er : EvaledStorageRef} {s : SlotMap} {baseSlot header : U256} {len : Nat}
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hdecode : solidityDecodeBytesLengthHeader header = .ok len) :
    solidityBytesBaseSlotAndLength? layout er s = .ok (baseSlot, len) := by
  unfold solidityBytesBaseSlotAndLength?
  rw [solidityAnchor?_of_anchor hbase]
  simp [hload, hdecode]

theorem solidityBytesBaseSlotAndLength?_revert_of_layout
    {layout : StorageLayout}
    {er : EvaledStorageRef} {s : SlotMap} {baseSlot header : U256}
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hdecode : solidityDecodeBytesLengthHeader header = .revert) :
    solidityBytesBaseSlotAndLength? layout er s = .revert := by
  unfold solidityBytesBaseSlotAndLength?
  rw [solidityAnchor?_of_anchor hbase]
  simp [hload, hdecode]

theorem clearSolidityStringShortZero
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot : U256}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = (0 : U256)) :
    cfg.storageBackend.clear er .string s =
      .ok (s.store baseSlot (0 : U256)) := by
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload solidityDecodeBytesLengthHeader_zero
  simp [hcfg, solidityStorageBackend, solidityClearStorage?,
    solidityPrepareBytesWrite?, hslot, checkBytesPacked, hload,
    solidityBytesHeaderWord, solidityStateResultToEval]

theorem clearSolidityStringShortPacked
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hpacked : checkBytesPacked baseSlot s = true)
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256))
    (hlen : len = bitwiseAnd (div header (2 : U256)) (127 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    cfg.storageBackend.clear er .string s =
      .ok (s.store baseSlot (0 : U256)) := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_short_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  simp [hcfg, solidityStorageBackend, solidityClearStorage?,
    solidityPrepareBytesWrite?, hslot, hpacked, solidityBytesHeaderWord,
    solidityStateResultToEval]

theorem clearSolidityStringLongPrepared
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256))
    (hlen : len = div header (2 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    cfg.storageBackend.clear er .string s =
      .ok (clearSolidityBytesDataWordsFrom
        (s.store baseSlot (0 : U256))
        baseSlot 0 ((len.toNat + 31) / 32)) := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_long_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  have hpacked : checkBytesPacked baseSlot s = false :=
    checkBytesPacked_of_load_land_one_ne_zero hload hflag
  simp [hcfg, solidityStorageBackend, solidityClearStorage?,
    solidityPrepareBytesWrite?, hslot, hpacked, solidityBytesHeaderWord,
    solidityStateResultToEval]

theorem writeSolidityStringShortPacked
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    {value : ByteArray}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hvalueSize : value.size < 32)
    (hload : s.load baseSlot = header)
    (hpacked : checkBytesPacked baseSlot s = true)
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256))
    (hlen : len = bitwiseAnd (div header (2 : U256)) (127 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes value) s =
      .ok (s.store baseSlot (solidityShortBytesWord value)) := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_short_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, hslot, hpacked, hvalueSize]

theorem writeSolidityStringShortFromLongPrepared
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    {value : ByteArray}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hvalueSize : value.size < 32)
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256))
    (hlen : len = div header (2 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes value) s =
      .ok ((clearSolidityBytesDataWordsFrom s baseSlot 0
          ((len.toNat + 31) / 32)).store
        baseSlot (solidityShortBytesWord value)) := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_long_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  have hpacked : checkBytesPacked baseSlot s = false :=
    checkBytesPacked_of_load_land_one_ne_zero hload hflag
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, hslot, hpacked, hvalueSize,
    solidityBytesDataWordCount]

theorem writeSolidityStringLongPacked
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    {value : ByteArray}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hvalueSize : ¬ value.size < 32)
    (hload : s.load baseSlot = header)
    (hpacked : checkBytesPacked baseSlot s = true)
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256))
    (hlen : len = bitwiseAnd (div header (2 : U256)) (127 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes value) s =
      .ok ((writeSolidityBytesDataWordsFrom s baseSlot value 0
          (solidityBytesDataWordCount value.size)).store
        baseSlot (solidityBytesHeaderWord value.size)) := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_short_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, hslot, hpacked, hvalueSize,
    solidityBytesDataWordCount]

theorem writeSolidityStringLongFromLongPrepared
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    {value : ByteArray}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hvalueSize : ¬ value.size < 32)
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256))
    (hlen : len = div header (2 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes value) s =
      .ok ((writeSolidityBytesDataWordsFrom
          (clearSolidityBytesDataWordsFrom s baseSlot
            (solidityBytesDataWordCount value.size)
            (solidityBytesDataWordCount len.toNat - solidityBytesDataWordCount value.size))
          baseSlot value 0 (solidityBytesDataWordCount value.size)).store
        baseSlot (solidityBytesHeaderWord value.size)) := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_long_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  have hpacked : checkBytesPacked baseSlot s = false :=
    checkBytesPacked_of_load_land_one_ne_zero hload hflag
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, hslot, hpacked, hvalueSize,
    solidityBytesDataWordCount]

theorem writeSolidityStringMalformedLong
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header : U256}
    {value : ByteArray}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256))
    (hbad : sub (bitwiseAnd header (1 : U256))
        (lessThan (div header (2 : U256)) (32 : U256)) = (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes value) s = .revert := by
  have hdecode : solidityDecodeBytesLengthHeader header = .revert := by
    rw [div_two_eq, lessThan_eq_ite] at hbad
    simp only [bitwiseAnd, sub] at hflag hbad
    simp only [solidityDecodeBytesLengthHeader, hflag, ite_false]
    rw [if_pos hbad]
  have hslot :=
    solidityBytesBaseSlotAndLength?_revert_of_layout hbase hload hdecode
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, hslot]

theorem writeSolidityStringMalformedShort
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header : U256}
    {value : ByteArray}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256))
    (hbad : sub (bitwiseAnd header (1 : U256))
        (lessThan (bitwiseAnd (div header (2 : U256)) (127 : U256)) (32 : U256)) = (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes value) s = .revert := by
  have hdecode : solidityDecodeBytesLengthHeader header = .revert := by
    rw [div_two_eq, lessThan_eq_ite] at hbad
    simp only [bitwiseAnd, sub] at hflag hbad
    simp only [solidityDecodeBytesLengthHeader, hflag, ite_true]
    rw [hflag] at hbad
    exact if_pos hbad
  have hslot :=
    solidityBytesBaseSlotAndLength?_revert_of_layout hbase hload hdecode
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, hslot]

theorem solidityShortBytesWord_empty : solidityShortBytesWord ByteArray.empty = 0 := by
  rfl

theorem writeSolidityStringEmptyFromZero
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot : U256}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = (0 : U256)) :
    cfg.storageBackend.write er .string (.bytes ByteArray.empty) s =
      .ok (s.store baseSlot (0 : U256)) := by
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload solidityDecodeBytesLengthHeader_zero
  simp [hcfg, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, solidityStateResultToEval, solidityShortBytesWord_empty,
    hslot, checkBytesPacked, hload]

theorem readSolidityStringShortPackedExists
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) = (0 : U256))
    (hlen : len = bitwiseAnd (div header (2 : U256)) (127 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    ∃ copy : ByteArray, cfg.storageBackend.read er .string s = .ok (.bytes copy) ∧
      copy.size = len.toNat := by
  have hvalid0 : ((0 : U256) - (lessThan len (32 : U256))) ≠ (0 : U256) := by
    rw [hflag] at hvalid; exact hvalid
  have hlt32 : len.toNat < 32 := solidityShortBytesValid_lt32 hvalid0
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_short_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  refine ⟨(wordBytes header).extract 0 len.toNat, ?_, ?_⟩
  · simp [hcfg, solidityStorageBackend, solidityReadStorage?,
      solidityReadBytesValue?, solidityValueResultToEval, hslot, hload, hlt32]
  · simp [ByteArray.size_extract]
    omega

theorem readSolidityStringLongExists
    {cfg : Config} {layout : StorageLayout}
    {s : SlotMap} {er : EvaledStorageRef} {baseSlot header len : U256}
    (hcfg : cfg.storageBackend = solidityStorageBackend layout)
    (hbase : layout er = some (.anchor baseSlot))
    (hload : s.load baseSlot = header)
    (hflag : bitwiseAnd header (1 : U256) ≠ (0 : U256))
    (hlen : len = div header (2 : U256))
    (hvalid : ((bitwiseAnd header (1 : U256)) - (lessThan len (32 : U256))) ≠ (0 : U256)) :
    ∃ copy : ByteArray, cfg.storageBackend.read er .string s = .ok (.bytes copy) ∧
      copy.size = len.toNat := by
  have hdecode : solidityDecodeBytesLengthHeader header = .ok len.toNat :=
    solidityDecodeBytesLengthHeader_long_valid hflag hlen hvalid
  have hslot :=
    solidityBytesBaseSlotAndLength?_ok_of_layout hbase hload hdecode
  let copy : ByteArray :=
    if len.toNat < 32 then
      (wordBytes header).extract 0 len.toNat
    else
      (readSolidityBytesDataWordsFrom s baseSlot 0
        (solidityBytesDataWordCount len.toNat)).extract 0 len.toNat
  have hcopySize : copy.size = len.toNat := by
    by_cases hlt : len.toNat < 32
    · simp [copy, hlt, ByteArray.size_extract]
      omega
    · have hcover : len.toNat ≤ 32 * solidityBytesDataWordCount len.toNat := by
        unfold solidityBytesDataWordCount
        omega
      simp [copy, hlt, ByteArray.size_extract, hcover]
  refine ⟨copy, ?_, hcopySize⟩
  simp [hcfg, solidityStorageBackend, solidityReadStorage?,
    solidityReadBytesValue?, solidityValueResultToEval, hslot, hload, copy]
  by_cases hlt : len.toNat < 32 <;> simp [hlt]

/-! ## Solidity struct writes -/

/-- A struct write writes its fields in declaration order. -/
theorem solidityWriteFields_cons {layout : StorageLayout} {s s' s'' : SlotMap}
    {er : EvaledStorageRef} {name : Ident} {ty : StorageType} {value : Value}
    {types : List (Ident × StorageType)} {values : List (Ident × Value)}
    (hhead : solidityWriteStorage? layout s
      { er with steps := er.steps ++ [.field name] } ty value = .ok s')
    (htail : solidityWriteFields? layout s' er types values = .ok s'') :
    solidityWriteFields? layout s er ((name, ty) :: types) ((name, value) :: values) =
      .ok s'' := by
  rw [solidityWriteFields?]
  simpa only [if_pos rfl, ite_true, hhead, bind, EvalResult.bind] using htail

/-! ## The storage of a transaction state

EthLib's `SSTORE` writes a word into the transaction's writes (`sstoreState`, the state of
`RD.sstore` without its read records); Stele writes back a whole storage map
(`OwnStorage.setOwnStorage`), recording only the keys whose word changes.  The two meet up to
`EVM.StateEquiv`: they read alike, but their write logs can differ. -/

section TransactionStorage

open EthLib.Execution.State (StorageMap)

/-- The word in storage slot `slot` of the executing account. -/
abbrev codeOwnerStorageWord (ee : Message fork) (σ : TransactionState) (slot : U256) : U256 :=
  σ.getStorage ee.currentTarget (U256.toBeBytes slot)

theorem slot_sstoreState (σ : TransactionState) (a : Address) (key : Bytes32) (v : U256)
    (b : Address) (k : Bytes32) :
    StorageMap.slot (sstoreState σ a key v).storageWrites b k =
      if b = a ∧ k = key then some v else StorageMap.slot σ.storageWrites b k := by
  simp only [sstoreState, slot_eq_getElem?, Std.ExtTreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases hb : a = b
  · subst hb
    simp only [ite_true, Option.getD_some, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, true_and]
    by_cases hk : key = k
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · simp [hb, Ne.symm hb]

/-- The word an `SSTORE` leaves at each key of each account. -/
theorem getStorage_sstoreState (σ : TransactionState) (a : Address) (key : Bytes32) (v : U256)
    (b : Address) (k : Bytes32) :
    (sstoreState σ a key v).getStorage b k =
      if b = a ∧ k = key then v else σ.getStorage b k := by
  unfold TransactionState.getStorage
  rw [slot_sstoreState]
  by_cases h : b = a ∧ k = key
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    rfl

theorem sstoreState_getStorage_self (σ : TransactionState) (a : Address) (slot val : U256) :
    (sstoreState σ a (U256.toBeBytes slot) val).getStorage a (U256.toBeBytes slot) = val := by
  simp [getStorage_sstoreState]

/-- An `SSTORE` to one slot preserves a read from a different slot of the same account. -/
theorem sstoreState_getStorage_ne (σ : TransactionState) (a : Address)
    (readSlot writeSlot val : U256) (hne : readSlot ≠ writeSlot) :
    (sstoreState σ a (U256.toBeBytes writeSlot) val).getStorage a (U256.toBeBytes readSlot) =
      σ.getStorage a (U256.toBeBytes readSlot) := by
  have : U256.toBeBytes readSlot ≠ U256.toBeBytes writeSlot :=
    fun h => hne (U256.toBeBytes_inj h)
  simp [getStorage_sstoreState, this]

/-- An `SSTORE` changes no account. -/
@[simp] theorem getAccountOptional_sstoreState (σ : TransactionState) (a : Address)
    (key : Bytes32) (v : U256) (x : Address) :
    (sstoreState σ a key v).getAccountOptional x = σ.getAccountOptional x := rfl

/-- The last `SSTORE` at a key wins, as an equality of states. -/
theorem sstoreState_self_update (σ : TransactionState) (a : Address) (key : Bytes32)
    (v₁ v₂ : U256) :
    sstoreState σ a key v₂ = sstoreState (sstoreState σ a key v₁) a key v₂ := by
  simp only [sstoreState, Std.ExtTreeMap.getD_insert_self, extTreeMap_insert_insert_self]

theorem extTreeMap_insert_comm {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k₁ k₂ : α} (hne : k₁ ≠ k₂) (v₁ v₂ : β) :
    (m.insert k₁ v₁).insert k₂ v₂ = (m.insert k₂ v₂).insert k₁ v₁ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_insert]
  by_cases h₁ : cmp k₁ k = .eq <;> by_cases h₂ : cmp k₂ k = .eq <;> simp only [h₁, h₂, ite_true,
    ite_false, reduceCtorEq]
  exact absurd ((Std.LawfulEqCmp.eq_of_compare h₁).trans (Std.LawfulEqCmp.eq_of_compare h₂).symm)
    hne

/-- `SSTORE`s to distinct keys of one account commute, as an equality of states. -/
theorem sstoreState_comm (σ : TransactionState) (a : Address) (slot₁ val₁ slot₂ val₂ : U256)
    (hne : slot₁ ≠ slot₂) :
    sstoreState (sstoreState σ a (U256.toBeBytes slot₁) val₁) a (U256.toBeBytes slot₂) val₂ =
      sstoreState (sstoreState σ a (U256.toBeBytes slot₂) val₂) a (U256.toBeBytes slot₁) val₁ := by
  have hk : U256.toBeBytes slot₁ ≠ U256.toBeBytes slot₂ := fun h => hne (U256.toBeBytes_inj h)
  simp only [sstoreState, Std.ExtTreeMap.getD_insert_self, extTreeMap_insert_insert_self,
    extTreeMap_insert_comm _ hk]

theorem solcSlotWordAt_sstore_ne (σ : TransactionState) (I : Message fork)
    (readSlot writeSlot val : U256) (hne : readSlot ≠ writeSlot) :
    solcSlotWordAt readSlot (sstoreState σ I.currentTarget (U256.toBeBytes writeSlot) val) I =
      solcSlotWordAt readSlot σ I :=
  sstoreState_getStorage_ne σ I.currentTarget readSlot writeSlot val hne

theorem solcSlotWord_sstore_ne' (σ : TransactionState) (I : Message fork)
    (readSlot writeSlot val : U256) (hne : readSlot ≠ writeSlot) :
    solcSlotWord (sstoreState σ I.currentTarget (U256.toBeBytes writeSlot) val) I readSlot =
      solcSlotWord σ I readSlot :=
  sstoreState_getStorage_ne σ I.currentTarget readSlot writeSlot val hne

/-- The storage map that `ownStorage` builds holds no zero word. -/
theorem noZero_ownStorage (tx : TransactionState) (a : Address) :
    (OwnStorage.ownStorage tx a).NoZero := by
  have key : ∀ o : Option U256, o.filter (fun w => w != 0) ≠ some 0 := by
    intro o
    cases o with
    | none => simp
    | some w =>
      intro h'
      simp only [Option.filter] at h'
      split at h'
      · rename_i hc; cases h'; simp at hc
      · cases h'
  intro k h
  simp only [OwnStorage.ownStorage, Std.ExtTreeMap.getElem?_filter'] at h
  exact key _ h

/-- After a write-back, the map of the account is the written map, up to its zero words. -/
theorem getD_ownStorage_setOwnStorage (tx : TransactionState) (a : Address) (s : SlotMap)
    (key : Bytes32) :
    (OwnStorage.ownStorage (OwnStorage.setOwnStorage tx a s) a).getD key 0 = s.getD key 0 := by
  rw [getD_ownStorage, getStorage_setOwnStorage]

/-- After a write-back of a map without zero words, the map of the account is that map. -/
theorem ownStorage_setOwnStorage (tx : TransactionState) (a : Address) {s : SlotMap}
    (hs : s.NoZero) :
    OwnStorage.ownStorage (OwnStorage.setOwnStorage tx a s) a = s :=
  SlotMap.ext_getD (noZero_ownStorage _ _) hs (getD_ownStorage_setOwnStorage tx a s)

theorem solcSlotWord_setOwnStorage (σ : TransactionState) (I : Message fork) (s : SlotMap)
    (k : U256) :
    solcSlotWord (OwnStorage.setOwnStorage σ I.currentTarget s) I k = s.load k :=
  getStorage_setOwnStorage σ I.currentTarget s _

end TransactionStorage

/-! ## States that read alike -/

namespace StateEquiv

theorem symm {s t : TransactionState} (h : EVM.StateEquiv s t) : EVM.StateEquiv t s :=
  ⟨fun a => (h.accounts a).symm, fun a k => (h.storage a k).symm,
    fun a k => (h.original a k).symm, fun x => (h.code x).symm,
    fun a k => (h.transient a k).symm, h.created.symm⟩

theorem trans {s t u : TransactionState} (h₁ : EVM.StateEquiv s t) (h₂ : EVM.StateEquiv t u) :
    EVM.StateEquiv s u :=
  ⟨fun a => (h₁.accounts a).trans (h₂.accounts a),
    fun a k => (h₁.storage a k).trans (h₂.storage a k),
    fun a k => (h₁.original a k).trans (h₂.original a k),
    fun x => (h₁.code x).trans (h₂.code x),
    fun a k => (h₁.transient a k).trans (h₂.transient a k), h₁.created.trans h₂.created⟩

/-- States that read alike read alike after the same `SSTORE`. -/
theorem sstoreState {s t : TransactionState} (h : EVM.StateEquiv s t) (a : Address)
    (key : Bytes32) (v : U256) :
    EVM.StateEquiv (_root_.sstoreState s a key v) (_root_.sstoreState t a key v) :=
  ⟨h.accounts, fun b k => by simp only [getStorage_sstoreState, h.storage b k], h.original,
    h.code, h.transient, h.created⟩

/-- States that read alike read alike after the same write-back. -/
theorem setOwnStorage {s t : TransactionState} (h : EVM.StateEquiv s t) (a : Address)
    (m : SlotMap) :
    EVM.StateEquiv (OwnStorage.setOwnStorage s a m) (OwnStorage.setOwnStorage t a m) := by
  refine ⟨h.accounts, fun b k => ?_, h.original, h.code, h.transient, h.created⟩
  by_cases hb : b = a
  · subst hb; rw [getStorage_setOwnStorage, getStorage_setOwnStorage]
  · rw [getStorage_setOwnStorage_ne _ hb, getStorage_setOwnStorage_ne _ hb, h.storage]

end StateEquiv

/-- A write-back of a map that differs by one store is that `SSTORE`. -/
theorem stateEquiv_setOwnStorage_store (tx : TransactionState) (a : Address) (s : SlotMap)
    (k v : U256) :
    EVM.StateEquiv (OwnStorage.setOwnStorage tx a (s.store k v))
      (sstoreState (OwnStorage.setOwnStorage tx a s) a (U256.toBeBytes k) v) := by
  refine ⟨fun _ => rfl, fun b key => ?_, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
  rw [getStorage_sstoreState]
  by_cases hb : b = a
  · subst hb
    rw [getStorage_setOwnStorage, getStorage_setOwnStorage, SlotMap.getD_store]
    simp
  · rw [getStorage_setOwnStorage_ne _ hb, getStorage_setOwnStorage_ne _ hb]
    simp [hb]

/-- Writing back the map of an account changes no read. -/
theorem stateEquiv_setOwnStorage_ownStorage (tx : TransactionState) (a : Address) :
    EVM.StateEquiv (OwnStorage.setOwnStorage tx a (OwnStorage.ownStorage tx a)) tx := by
  refine ⟨fun _ => rfl, fun b key => ?_, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
  by_cases hb : b = a
  · subst hb; rw [getStorage_setOwnStorage, getD_ownStorage]
  · rw [getStorage_setOwnStorage_ne _ hb]

/-- A Stele write of one slot is the `SSTORE` of that slot. -/
theorem stateEquiv_setOwnStorage_ownStorage_store (tx : TransactionState) (a : Address)
    (k v : U256) :
    EVM.StateEquiv (OwnStorage.setOwnStorage tx a ((OwnStorage.ownStorage tx a).store k v))
      (sstoreState tx a (U256.toBeBytes k) v) :=
  StateEquiv.trans (stateEquiv_setOwnStorage_store tx a _ k v)
    (StateEquiv.sstoreState (stateEquiv_setOwnStorage_ownStorage tx a) a _ v)

/-- The last write-back wins. -/
theorem stateEquiv_setOwnStorage_setOwnStorage (tx : TransactionState) (a : Address)
    (s₁ s₂ : SlotMap) :
    EVM.StateEquiv (OwnStorage.setOwnStorage (OwnStorage.setOwnStorage tx a s₁) a s₂)
      (OwnStorage.setOwnStorage tx a s₂) := by
  refine ⟨fun _ => rfl, fun b key => ?_, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩
  by_cases hb : b = a
  · subst hb; rw [getStorage_setOwnStorage, getStorage_setOwnStorage]
  · rw [getStorage_setOwnStorage_ne _ hb, getStorage_setOwnStorage_ne _ hb,
      getStorage_setOwnStorage_ne _ hb]

theorem getStorageOriginal_setOwnStorage (tx : TransactionState) (a : Address) (m : SlotMap)
    (x : Address) (k : Bytes32) :
    (OwnStorage.setOwnStorage tx a m).getStorageOriginal x k = tx.getStorageOriginal x k := rfl

theorem getTransientStorage_setOwnStorage (tx : TransactionState) (a : Address) (m : SlotMap)
    (x : Address) (k : Bytes32) :
    (OwnStorage.setOwnStorage tx a m).getTransientStorage x k = tx.getTransientStorage x k := rfl

theorem createdAccounts_setOwnStorage (tx : TransactionState) (a : Address) (m : SlotMap) :
    (OwnStorage.setOwnStorage tx a m).createdAccounts = tx.createdAccounts := rfl

/-- Write-backs of maps that read alike read alike. -/
theorem stateEquiv_setOwnStorage_congr (tx : TransactionState) (a : Address) {m m' : SlotMap}
    (h : ∀ key, m.getD key 0 = m'.getD key 0) :
    EVM.StateEquiv (OwnStorage.setOwnStorage tx a m) (OwnStorage.setOwnStorage tx a m') := by
  refine ⟨fun x => (getAccountOptional_setOwnStorage tx a m x).trans
      (getAccountOptional_setOwnStorage tx a m' x).symm, fun b key => ?_,
    fun x k => (getStorageOriginal_setOwnStorage tx a m x k).trans
      (getStorageOriginal_setOwnStorage tx a m' x k).symm,
    fun h => (getCode_setOwnStorage tx a m h).trans (getCode_setOwnStorage tx a m' h).symm,
    fun x k => (getTransientStorage_setOwnStorage tx a m x k).trans
      (getTransientStorage_setOwnStorage tx a m' x k).symm,
    (createdAccounts_setOwnStorage tx a m).trans (createdAccounts_setOwnStorage tx a m').symm⟩
  by_cases hb : b = a
  · subst hb; rw [getStorage_setOwnStorage, getStorage_setOwnStorage, h]
  · rw [getStorage_setOwnStorage_ne _ hb, getStorage_setOwnStorage_ne _ hb]

/-! ## Solidity bytes data words, as `SSTORE`s -/

/-- The `SSTORE`s of the data words of `bytes`, from word `idx`, as the bytecode writes them. -/
def solidityDataWordsForwardFrom (owner : Address) (τ : TransactionState)
    (baseSlot : U256) (bytes : ByteArray) (idx : Nat) : Nat → TransactionState
  | 0 => τ
  | n + 1 =>
      solidityDataWordsForwardFrom owner
        (sstoreState τ owner (U256.toBeBytes (solidityBytesDataSlot baseSlot idx))
          (loadWord bytes (idx * 32) 32))
        baseSlot bytes (idx + 1) n

theorem solidityDataWordsForwardFrom_append
    (owner : Address) (τ : TransactionState) (baseSlot : U256)
    (bytes : ByteArray) :
    ∀ (idx fuel tail : Nat),
      solidityDataWordsForwardFrom owner τ baseSlot bytes idx (fuel + tail) =
        solidityDataWordsForwardFrom owner
          (solidityDataWordsForwardFrom owner τ baseSlot bytes idx fuel)
          baseSlot bytes (idx + fuel) tail := by
  intro idx fuel tail
  induction fuel generalizing τ idx with
  | zero => simp [solidityDataWordsForwardFrom]
  | succ n ih =>
    rw [show n + 1 + tail = (n + tail) + 1 by omega]
    simp only [solidityDataWordsForwardFrom]
    rw [ih, show idx + 1 + n = idx + (n + 1) by omega]

/-- The zeroing `SSTORE`s of `fuel` data words, from slot `base + idx`, as the bytecode writes
    them. -/
def clearDataWordsForwardFrom (owner : Address) (τ : TransactionState)
    (base idx : U256) : Nat → TransactionState
  | 0 => τ
  | n + 1 =>
      clearDataWordsForwardFrom owner
        (sstoreState τ owner (U256.toBeBytes (base + idx)) (0 : U256)) base ((1 : U256) + idx) n

theorem solidityDataWordsForwardFrom_congr {s t : TransactionState} (h : EVM.StateEquiv s t)
    (owner : Address) (baseSlot : U256) (bytes : ByteArray) (idx fuel : Nat) :
    EVM.StateEquiv (solidityDataWordsForwardFrom owner s baseSlot bytes idx fuel)
      (solidityDataWordsForwardFrom owner t baseSlot bytes idx fuel) := by
  induction fuel generalizing s t idx with
  | zero => exact h
  | succ n ih =>
    simp only [solidityDataWordsForwardFrom]
    exact ih (StateEquiv.sstoreState h _ _ _) _

theorem clearDataWordsForwardFrom_congr {s t : TransactionState} (h : EVM.StateEquiv s t)
    (owner : Address) (base idx : U256) (fuel : Nat) :
    EVM.StateEquiv (clearDataWordsForwardFrom owner s base idx fuel)
      (clearDataWordsForwardFrom owner t base idx fuel) := by
  induction fuel generalizing s t idx with
  | zero => exact h
  | succ n ih =>
    simp only [clearDataWordsForwardFrom]
    exact ih (StateEquiv.sstoreState h _ _ _) _

/-- Writing back data words written into a map is their `SSTORE`s. -/
theorem setOwnStorage_writeSolidityBytesDataWordsFrom_stateEquiv
    (tx : TransactionState) (a : Address) (s : SlotMap) (baseSlot : U256) (bytes : ByteArray)
    (idx fuel : Nat) :
    EVM.StateEquiv
      (OwnStorage.setOwnStorage tx a (writeSolidityBytesDataWordsFrom s baseSlot bytes idx fuel))
      (solidityDataWordsForwardFrom a (OwnStorage.setOwnStorage tx a s) baseSlot bytes idx fuel) := by
  induction fuel generalizing s idx with
  | zero => exact EVM.StateEquiv.refl _
  | succ n ih =>
    simp only [writeSolidityBytesDataWordsFrom, solidityDataWordsForwardFrom]
    exact StateEquiv.trans (ih _ _)
      (solidityDataWordsForwardFrom_congr (stateEquiv_setOwnStorage_store tx a s _ _) _ _ _ _ _)

/-- Writing back data words cleared in a map is their zeroing `SSTORE`s. -/
theorem setOwnStorage_clearSolidityBytesDataWordsFrom_stateEquiv
    (tx : TransactionState) (a : Address) (s : SlotMap) (baseSlot : U256) (idx fuel : Nat) :
    EVM.StateEquiv
      (OwnStorage.setOwnStorage tx a (clearSolidityBytesDataWordsFrom s baseSlot idx fuel))
      (clearDataWordsForwardFrom a (OwnStorage.setOwnStorage tx a s)
        (solidityBytesDataBaseSlot baseSlot) (BitVec.ofNat 256 idx) fuel) := by
  induction fuel generalizing s idx with
  | zero => exact EVM.StateEquiv.refl _
  | succ n ih =>
    simp only [clearSolidityBytesDataWordsFrom, clearDataWordsForwardFrom]
    rw [u256_one_add_ofNat]
    exact StateEquiv.trans (ih _ _)
      (clearDataWordsForwardFrom_congr (stateEquiv_setOwnStorage_store tx a s _ _) _ _ _ _)

/-- Clearing data words of an account's storage map is their zeroing `SSTORE`s. -/
theorem clearSolidityBytesDataWordsFrom_stateEquiv
    (tx : TransactionState) (a : Address) (baseSlot : U256) (idx fuel : Nat) :
    EVM.StateEquiv
      (OwnStorage.setOwnStorage tx a
        (clearSolidityBytesDataWordsFrom (OwnStorage.ownStorage tx a) baseSlot idx fuel))
      (clearDataWordsForwardFrom a tx
        (solidityBytesDataBaseSlot baseSlot) (BitVec.ofNat 256 idx) fuel) :=
  StateEquiv.trans (setOwnStorage_clearSolidityBytesDataWordsFrom_stateEquiv tx a _ _ _ _)
    (clearDataWordsForwardFrom_congr (stateEquiv_setOwnStorage_ownStorage tx a) _ _ _ _)

/-! ## Frames that read alike -/

section Frames

variable {Meter : Type}

/-- Two frames with the same message, whose states no read tells apart. -/
structure EVMStateEquiv (evm₁ evm₂ : Evm fork Meter) : Prop where
  message : evm₁.message = evm₂.message
  state : EVM.StateEquiv evm₁.state evm₂.state

namespace EVMStateEquiv

theorem refl (evm : Evm fork Meter) : EVMStateEquiv evm evm :=
  ⟨rfl, EVM.StateEquiv.refl _⟩

theorem symm {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂) :
    EVMStateEquiv evm₂ evm₁ :=
  ⟨h.message.symm, StateEquiv.symm h.state⟩

theorem trans {evm₁ evm₂ evm₃ : Evm fork Meter} (h₁ : EVMStateEquiv evm₁ evm₂)
    (h₂ : EVMStateEquiv evm₂ evm₃) : EVMStateEquiv evm₁ evm₃ :=
  ⟨h₁.message.trans h₂.message, StateEquiv.trans h₁.state h₂.state⟩

theorem initState {σ₁ σ₂ : TransactionState} {A₁ A₂ : Substate} {g₁ g₂ : Meter}
    {I : Message fork} (hσ : EVM.StateEquiv σ₁ σ₂) :
    EVMStateEquiv (startFrame I σ₁ A₁ g₁) (startFrame I σ₂ A₂ g₂) :=
  ⟨rfl, hσ⟩

theorem slotLoad {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂) (k : U256) :
    (ownStorage evm₁).load k = (ownStorage evm₂).load k := by
  simp only [ownStorage, load_ownStorage, h.message, h.state.storage]

theorem storage_eq {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂) :
    ownStorage evm₁ = ownStorage evm₂ :=
  SlotMap.ext_getD (noZero_ownStorage _ _) (noZero_ownStorage _ _) fun key => by
    simp only [ownStorage, getD_ownStorage, h.message, h.state.storage]

end EVMStateEquiv

/-- `solcSlotWordAt` transports across `EVMStateEquiv`. -/
theorem solcSlotWordAt_eq_of_equiv {a b : Evm fork Meter} (h : EVMStateEquiv a b) (s : U256) :
    solcSlotWordAt s a.state a.message = solcSlotWordAt s b.state b.message := by
  simp only [solcSlotWordAt, solcSlotWord, h.message, h.state.storage]

/-! ## Threading the slot map through Stele frames

Stele storage backends act on the executing account's storage map (`ownStorage`) and write the
result back with `setOwnStorage`.  Proofs thread that map: every intermediate Stele frame reads
like `setOwnStorage evm₀ s` for the entry frame `evm₀` and a slot map `s` (`EVMStateEquiv`), reads
are `s.load k`, and writes are `SlotMap.store`s computed by the slot-map `storageLocStore_*`
lemmas.  The EVM side is met once, at the boundary: the entry frame's reads are `solcSlotWord`s
(`storage_initState_load`), and a slot-map store is an `SSTORE` up to `EVM.StateEquiv`
(`setOwnStorage_store_stateEquiv`). -/

/-- The executing account exists. -/
abbrev CodeOwnerExists (evm : Evm fork Meter) : Prop :=
  evm.state.getAccountOptional evm.message.currentTarget ≠ none

/-- A write-back keeps the executing account present. -/
theorem CodeOwnerExists.setStorage {evm : Evm fork Meter} (hex : CodeOwnerExists evm)
    (s : SlotMap) : CodeOwnerExists (setOwnStorage evm s) := hex

@[simp] theorem setOwnStorage_message (evm : Evm fork Meter) (s : SlotMap) :
    (setOwnStorage evm s).message = evm.message := rfl

@[simp] theorem setOwnStorage_substate (evm : Evm fork Meter) (s : SlotMap) :
    (setOwnStorage evm s).substate = evm.substate := rfl

/-- Setting the executing account's storage only changes the state. -/
theorem setOwnStorage_eq_state_update (evm : Evm fork Meter) (s : SlotMap) :
    { evm with state := (setOwnStorage evm s).state } = setOwnStorage evm s := rfl

theorem load_ownStorage_setOwnStorage (evm : Evm fork Meter) (s : SlotMap) (k : U256) :
    (ownStorage (setOwnStorage evm s)).load k = s.load k :=
  getD_ownStorage_setOwnStorage evm.state _ s _

theorem ownStorage_setOwnStorage_of_noZero (evm : Evm fork Meter) {s : SlotMap}
    (hs : s.NoZero) : ownStorage (setOwnStorage evm s) = s :=
  ownStorage_setOwnStorage evm.state _ hs

theorem setOwnStorage_setOwnStorage (evm : Evm fork Meter) (s₁ s₂ : SlotMap) :
    EVMStateEquiv (setOwnStorage (setOwnStorage evm s₁) s₂) (setOwnStorage evm s₂) :=
  ⟨rfl, stateEquiv_setOwnStorage_setOwnStorage evm.state _ s₁ s₂⟩

theorem setOwnStorage_ownStorage (evm : Evm fork Meter) :
    EVMStateEquiv (setOwnStorage evm (ownStorage evm)) evm :=
  ⟨rfl, stateEquiv_setOwnStorage_ownStorage evm.state _⟩

/-- Writing back a map that reads like `s`, then storing in it, reads like storing in `s`. -/
theorem setOwnStorage_store_setOwnStorage (evm : Evm fork Meter) (s : SlotMap) (k v : U256) :
    EVMStateEquiv
      (setOwnStorage (setOwnStorage evm s) ((ownStorage (setOwnStorage evm s)).store k v))
      (setOwnStorage evm (s.store k v)) := by
  refine ⟨rfl, ?_⟩
  exact StateEquiv.trans (stateEquiv_setOwnStorage_setOwnStorage _ _ _ _)
    (stateEquiv_setOwnStorage_congr _ _ fun key => by
      rw [SlotMap.getD_store, SlotMap.getD_store,
        show (ownStorage (setOwnStorage evm s)).getD key 0 = s.getD key 0 from
          getD_ownStorage_setOwnStorage evm.state evm.message.currentTarget s key])

theorem load_setOwnStorage_store_ne (evm : Evm fork Meter) {k r : U256} (v : U256)
    (hne : r ≠ k) :
    (ownStorage (setOwnStorage evm ((ownStorage evm).store k v))).load r =
      (ownStorage evm).load r := by
  rw [load_ownStorage_setOwnStorage, SlotMap.load_store_ne _ _ hne]

/-- Loads and stores at a location respect maps that read alike. -/
theorem storageLocStore_load_congr {m s s' : SlotMap} {loc : StorageLoc} {v : Value}
    (hms : ∀ key, m.getD key 0 = s.getD key 0) (h : storageLocStore s loc v = some s') :
    ∃ m', storageLocStore m loc v = some m' ∧ ∀ key, m'.getD key 0 = s'.getD key 0 := by
  have hload : m.load loc.slot = s.load loc.slot := hms _
  unfold storageLocStore at h ⊢
  rw [hload]
  cases hv : valueToWord v with
  | none => simp [hv, bind, Option.bind] at h
  | some w =>
    simp only [hv, bind, Option.bind, Option.some.injEq] at h ⊢
    refine ⟨_, rfl, fun key => ?_⟩
    rw [← h, SlotMap.getD_store, SlotMap.getD_store, hms]

/-- The store step of a threaded frame: a slot-map store `storageLocStore s loc v = some s'`
    takes a frame that reads like `setOwnStorage evm₀ s` to one that reads like
    `setOwnStorage evm₀ s'` (the `hstore` premise of `assignStorageRef_storage_scalar[_value]`). -/
theorem storageLocStore_threaded {evm₀ evm : Evm fork Meter}
    {s s' : SlotMap} {loc : StorageLoc} {v : Value}
    (hevm : EVMStateEquiv evm (setOwnStorage evm₀ s))
    (h : storageLocStore s loc v = some s') :
    ∃ evm', (storageLocStore (ownStorage evm) loc v).map (setOwnStorage evm) = some evm' ∧
      EVMStateEquiv evm' (setOwnStorage evm₀ s') := by
  have ha : evm.message.currentTarget = evm₀.message.currentTarget :=
    congrArg (·.currentTarget) hevm.message
  have hst : EVM.StateEquiv evm.state
      (OwnStorage.setOwnStorage evm₀.state evm₀.message.currentTarget s) := hevm.state
  have hms : ∀ key, (ownStorage evm).getD key 0 = s.getD key 0 := fun key => by
    simp only [ownStorage, getD_ownStorage, hst.storage, ha]
    exact getStorage_setOwnStorage _ _ _ _
  obtain ⟨m', hm', hm'eq⟩ := storageLocStore_load_congr hms h
  refine ⟨setOwnStorage evm m', by rw [hm']; rfl, hevm.message, ?_⟩
  show EVM.StateEquiv (OwnStorage.setOwnStorage evm.state evm.message.currentTarget m')
    (OwnStorage.setOwnStorage evm₀.state evm₀.message.currentTarget s')
  rw [ha]
  exact StateEquiv.trans (StateEquiv.setOwnStorage hst _ m')
    (StateEquiv.trans (stateEquiv_setOwnStorage_setOwnStorage _ _ _ _)
      (stateEquiv_setOwnStorage_congr _ _ hm'eq))

theorem storageLocStore_plain {evm : Evm fork Meter} {s' : SlotMap} {loc : StorageLoc}
    {v : Value} (h : storageLocStore (ownStorage evm) loc v = some s') :
    (storageLocStore (ownStorage evm) loc v).map (setOwnStorage evm) =
      some (setOwnStorage evm s') := by
  rw [h]
  rfl

/-! ## The boundary with the EVM state -/

/-- Reads at entry are `SLOAD`s of the state. -/
theorem storage_initState_load (σ : TransactionState) (A : Substate) (g : Meter)
    (I : Message fork) (k : U256) :
    (ownStorage (startFrame I σ A g)).load k = solcSlotWord σ I k :=
  load_ownStorage σ _ k

/-- `storage_initState_load` with the read in layout form. -/
theorem slotLoad_initState_solcSlotWordAt {σ : TransactionState} {A : Substate}
    {I : Message fork} {g : Meter} (slot : U256) :
    (ownStorage (startFrame I σ A g)).load slot = solcSlotWordAt slot σ I :=
  storage_initState_load σ A g I slot

theorem codeOwnerExists_initState {σ : TransactionState} {A : Substate} {g : Meter}
    {I : Message fork} (hacc : σ.getAccountOptional I.currentTarget ≠ none) :
    CodeOwnerExists (startFrame I σ A g) := hacc

/-- Reads of the executing account's storage are `SLOAD`s of the state. -/
theorem storage_load_eq_solcSlotWord (evm : Evm fork Meter) (k : U256) :
    (ownStorage evm).load k = solcSlotWord evm.state evm.message k :=
  load_ownStorage _ _ k

/-- A Stele write of one slot of the executing account is an `SSTORE`, up to the write log. -/
theorem setOwnStorage_storage_store_stateEquiv (evm : Evm fork Meter) (k v : U256) :
    EVM.StateEquiv (setOwnStorage evm ((ownStorage evm).store k v)).state
      (sstoreState evm.state evm.message.currentTarget (U256.toBeBytes k) v) :=
  stateEquiv_setOwnStorage_ownStorage_store evm.state _ k v

/-- A write-back of a map that differs by one store is that `SSTORE`. -/
theorem setOwnStorage_store_stateEquiv (evm : Evm fork Meter) (s : SlotMap) (k v : U256) :
    EVM.StateEquiv (setOwnStorage evm (s.store k v)).state
      (sstoreState (setOwnStorage evm s).state evm.message.currentTarget (U256.toBeBytes k) v) :=
  stateEquiv_setOwnStorage_store evm.state _ s k v

/-- Storing the same word into frames that read alike yields frames that read alike. -/
theorem EVMStateEquiv.setStorage_slot {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂)
    (k v : U256) :
    EVMStateEquiv (setOwnStorage evm₁ ((ownStorage evm₁).store k v))
      (setOwnStorage evm₂ ((ownStorage evm₂).store k v)) := by
  have ha : evm₁.message.currentTarget = evm₂.message.currentTarget :=
    congrArg (·.currentTarget) h.message
  have hst : EVM.StateEquiv evm₁.state evm₂.state := h.state
  refine ⟨h.message, ?_⟩
  show EVM.StateEquiv
    (OwnStorage.setOwnStorage evm₁.state evm₁.message.currentTarget ((ownStorage evm₁).store k v))
    (OwnStorage.setOwnStorage evm₂.state evm₂.message.currentTarget ((ownStorage evm₂).store k v))
  have hm : ∀ key, ((ownStorage evm₁).store k v).getD key 0 =
      ((ownStorage evm₂).store k v).getD key 0 := fun key => by
    rw [SlotMap.getD_store, SlotMap.getD_store]
    simp only [ownStorage, getD_ownStorage, hst.storage, ha]
  rw [ha]
  exact StateEquiv.trans (StateEquiv.setOwnStorage hst _ _)
    (stateEquiv_setOwnStorage_congr _ _ hm)

theorem EVMStateEquiv.setStorage_slot_of_eq {evm₁ evm₂ : Evm fork Meter}
    (h : EVMStateEquiv evm₁ evm₂) (k : U256) {v₁ v₂ : U256} (hv : v₁ = v₂) :
    EVMStateEquiv (setOwnStorage evm₁ ((ownStorage evm₁).store k v₁))
      (setOwnStorage evm₂ ((ownStorage evm₂).store k v₂)) := by
  subst hv
  exact h.setStorage_slot k v₁

end Frames

end Reasoning.Theory
