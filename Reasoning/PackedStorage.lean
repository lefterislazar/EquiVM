import Reasoning.Storage

/-!
# Packed storage helpers

Shared uint48 and boolean field updates, and their storage semantics.  Stele reads and writes a
packed field numerically (`storageLocLoad_none`, `storageLocStore_none`, `replaceBytes_toNat`), so
each store lemma is the word arithmetic of the masks that solc's bytecode applies.
-/

open ABI EthLib.Base EthLib.Execution.Evm Stele
open EthLib.Execution.State (TransactionState)
open Reasoning.Reach (solcSlotWord solcSlotWordAt)

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace Reasoning.Theory

def packedUInt48Int : IntType := .uint ⟨48, by decide⟩
def packedUInt48Modulus : Int := (2 : Int) ^ 48
def packedUInt48StorageType : StorageType := .elem (.int packedUInt48Int)
def packedUInt256StorageType : StorageType := .elem (.int (.uint ⟨256, by decide⟩))
def packedAddressStorageType : StorageType := .elem .address

def packedUInt48Loc (slot : U256) (offset : Fin 32)
    (hbound : offset.val + 6 - 1 < 32) : StorageLoc :=
  { slot := slot, offset := offset, size := 6, hbound := hbound, type := .int packedUInt48Int }

def packedBoolLocAt (slot : U256) (offset : Fin 32) : StorageLoc :=
  { slot := slot, offset := offset, size := 1, hbound := by omega, type := .bool }

abbrev uint48Mask : U256 :=
  (0xffffffffffff : U256)

theorem uint48Mask_toNat : uint48Mask.toNat = 2 ^ 48 - 1 := rfl

variable {fork : Fork}

def uint48Offset0Word (slot : U256) (σ : TransactionState) (I : Message fork) : U256 :=
  bitwiseAnd (solcSlotWordAt slot σ I) uint48Mask

def uint48Offset6Word (slot : U256) (σ : TransactionState) (I : Message fork) : U256 :=
  bitwiseAnd uint48Mask (div (solcSlotWordAt slot σ I) (BitVec.ofNat 256 (256 ^ 6)))

def uint48Offset20Word (slot : U256) (σ : TransactionState) (I : Message fork) : U256 :=
  bitwiseAnd uint48Mask (div (solcSlotWordAt slot σ I) (BitVec.ofNat 256 (256 ^ 20)))

def uint48Offset26Word (slot : U256) (σ : TransactionState) (I : Message fork) : U256 :=
  bitwiseAnd uint48Mask (div (solcSlotWordAt slot σ I) (BitVec.ofNat 256 (256 ^ 26)))

theorem uint48Masked_toNat (w : U256) : (bitwiseAnd w uint48Mask).toNat = w.toNat % 2 ^ 48 := by
  rw [uland_toNat, uint48Mask_toNat, Nat.and_two_pow_sub_one_eq_mod]

theorem uint48Masked_lt (w : U256) :
    (bitwiseAnd w uint48Mask).toNat < EVM.twoPow 48 := by
  rw [uint48Masked_toNat, EVM.twoPow]
  exact Nat.mod_lt _ (by decide)

theorem uint48Mask_clean_of_canonical {w : U256}
    (h : w.toNat < EVM.twoPow 48) :
    bitwiseAnd w uint48Mask = w := by
  apply BitVec.eq_of_toNat_eq
  rw [uint48Masked_toNat]
  exact Nat.mod_eq_of_lt h

theorem uint48Mask_clean (w : U256) :
    bitwiseAnd (bitwiseAnd w uint48Mask) uint48Mask =
      bitwiseAnd w uint48Mask :=
  uint48Mask_clean_of_canonical (uint48Masked_lt w)

theorem storageLocLoad_uint48_offset0 (s : SlotMap) (slot : U256) :
    storageLocLoad s (packedUInt48Loc slot ⟨0, by decide⟩ (by decide)) =
      .int (Int.ofNat (bitwiseAnd (s.load slot) uint48Mask).toNat) :=
  storageLocLoad_uint_offset0 s slot ⟨6, by decide⟩ ⟨48, by decide⟩
    (hbound := by decide) (by decide) (by decide)

theorem storageLocLoad_uint48_offset6 (s : SlotMap) (slot : U256) :
    storageLocLoad s (packedUInt48Loc slot ⟨6, by decide⟩ (by decide)) =
      .int (Int.ofNat (bitwiseAnd
        (div (s.load slot) (BitVec.ofNat 256 (256 ^ 6))) uint48Mask).toNat) :=
  storageLocLoad_uint_offset s slot ⟨6, by decide⟩ ⟨6, by decide⟩ ⟨48, by decide⟩
    (hbound := by decide) (by decide) (by decide) (by decide)

theorem storageLocLoad_uint48_offset20 (s : SlotMap) (slot : U256) :
    storageLocLoad s (packedUInt48Loc slot ⟨20, by decide⟩ (by decide)) =
      .int (Int.ofNat (bitwiseAnd
        (div (s.load slot) (BitVec.ofNat 256 (256 ^ 20))) uint48Mask).toNat) :=
  storageLocLoad_uint_offset s slot ⟨20, by decide⟩ ⟨6, by decide⟩ ⟨48, by decide⟩
    (hbound := by decide) (by decide) (by decide) (by decide)

theorem storageLocLoad_uint48_offset26 (s : SlotMap) (slot : U256) :
    storageLocLoad s (packedUInt48Loc slot ⟨26, by decide⟩ (by decide)) =
      .int (Int.ofNat (bitwiseAnd
        (div (s.load slot) (BitVec.ofNat 256 (256 ^ 26))) uint48Mask).toNat) :=
  storageLocLoad_uint_offset s slot ⟨26, by decide⟩ ⟨6, by decide⟩ ⟨48, by decide⟩
    (hbound := by decide) (by decide) (by decide) (by decide)

theorem wordOfInt_emod_uint48 (w : U256) :
    U256.fromSigned (Int.ofNat w.toNat % packedUInt48Modulus) =
      bitwiseAnd w uint48Mask := by
  have hcast : Int.ofNat w.toNat % packedUInt48Modulus = ((w.toNat % 2 ^ 48 : Nat) : Int) := by
    simp [packedUInt48Modulus, Int.natCast_mod]
  rw [hcast]
  apply BitVec.eq_of_toNat_eq
  rw [uint48Masked_toNat]
  simp only [U256.fromSigned, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem valueToWord_uint48 (data : U256) :
    valueToWord (.int (Int.ofNat data.toNat % packedUInt48Modulus)) =
      some (bitwiseAnd data uint48Mask) := by
  simp only [valueToWord, pure, wordOfInt_emod_uint48]

theorem valueToWord_int_zero : valueToWord (.int 0) = some 0 := rfl

def setUint48Offset0Word (old data : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot uint48Mask)) (bitwiseAnd data uint48Mask)

theorem setUint48Offset0Word_toNat (old data : U256) :
    (setUint48Offset0Word old data).toNat =
      (bitwiseAnd data uint48Mask).toNat + (old.toNat / 2 ^ 48) * 2 ^ 48 := by
  unfold setUint48Offset0Word
  have hnot : (bitwiseNot uint48Mask).toNat = 2 ^ 256 - 2 ^ 48 := by decide
  rw [u256_lor_toNat_exact, uland_toNat old, hnot, land_clearLow _ 48 (by norm_num) old.isLt,
    Nat.lor_comm, uint48Masked_toNat]
  exact lor_shift_add _ _ 48 (Nat.mod_lt _ (by decide))

theorem storageLocStore_uint48_offset0_word (s : SlotMap) (slot data : U256) :
    storageLocStore s (packedUInt48Loc slot ⟨0, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus)) =
      some (s.store slot (setUint48Offset0Word (s.load slot) data)) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_uint48]
  simp only [packedUInt48Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 0 6 (by decide)).trans ?_
  rw [setUint48Offset0Word_toNat, uint48Masked_toNat]
  have hx := (s.load slot).isLt
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢
  omega

abbrev uint48Offset6Mask : U256 :=
  BitVec.ofNat 256 ((2 : Nat) ^ 96 - 2 ^ 48)

def setUint48Offset6Word (old data : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot uint48Offset6Mask))
    (((bitwiseAnd data uint48Mask) * (BitVec.ofNat 256 (2 ^ 48))))

theorem natLandKeepLow48High96 (n : Nat) (hn : n < 2 ^ 256) :
    n &&& ((2 ^ 48 - 1) ||| (((2 : Nat) ^ (256 - 96) - 1) <<< 96)) =
      (n % 2 ^ 48) ||| ((n / 2 ^ 96) * 2 ^ 96) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_mod_two_pow]
  rw [show (n / 2 ^ 96) * 2 ^ 96 = (n / 2 ^ 96) <<< 96 by rw [Nat.shiftLeft_eq]]
  rw [testBit_shiftLeft, testBit_shiftLeft]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hi48 : i < 48
  · have hnot96 : ¬ 96 ≤ i := by omega
    simp [hi48, hnot96]
  · by_cases hi96 : i < 96
    · simp [hi48, hi96]
    · have h96le : 96 ≤ i := Nat.le_of_not_gt hi96
      by_cases hi256 : i < 256
      · have hlt : i - 96 < 256 - 96 := by omega
        simp [hi48, hi96, hlt]
        exact (divPow_testBit n 96 i h96le).symm
      · have hnlt : ¬ i - 96 < 256 - 96 := by omega
        simp [hi48, hi96, hnlt]
        have hq : n / 2 ^ 96 < 2 ^ (256 - 96) := by
          apply Nat.div_lt_of_lt_mul
          norm_num
          exact hn
        have hpow : n / 2 ^ 96 < 2 ^ (i - 96) := by
          exact lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact Nat.testBit_lt_two_pow hpow

/-- `low ||| high * 2^m ||| mid * 2^k` is a sum when the parts do not overlap. -/
private theorem lor3_eq_add (low mid high k m : Nat) (hlow : low < 2 ^ k)
    (hmid : low + mid * 2 ^ k < 2 ^ m) :
    (low ||| high * 2 ^ m) ||| mid * 2 ^ k = low + mid * 2 ^ k + high * 2 ^ m := by
  rw [Nat.or_assoc, Nat.or_comm (high * 2 ^ m), ← Nat.or_assoc, lor_shift_add _ _ _ hlow,
    lor_shift_add _ _ _ hmid]

theorem setUint48Offset6Word_toNat (old data : U256) :
    (setUint48Offset6Word old data).toNat =
      old.toNat % 2 ^ 48 +
        (bitwiseAnd data uint48Mask).toNat * 2 ^ 48 +
        (old.toNat / 2 ^ 96) * 2 ^ 96 := by
  unfold setUint48Offset6Word
  rw [u256_lor_toNat_exact]
  have hnot : (bitwiseNot uint48Offset6Mask).toNat =
      (2 ^ 48 - 1) ||| (((2 : Nat) ^ (256 - 96) - 1) <<< 96) := by
    decide
  rw [uland_toNat old, hnot, natLandKeepLow48High96 old.toNat old.isLt, BitVec.toNat_mul,
    show (BitVec.ofNat 256 (2 ^ 48)).toNat = 2 ^ 48 from rfl]
  have hmid := uint48Masked_lt data
  rw [EVM.twoPow] at hmid
  have hlow := Nat.mod_lt old.toNat (show 0 < 2 ^ 48 by decide)
  rw [Nat.mod_eq_of_lt (show (bitwiseAnd data uint48Mask).toNat * 2 ^ 48 < 2 ^ 256 by omega),
    lor3_eq_add _ _ _ 48 96 hlow (by omega)]

theorem storageLocStore_uint48_offset6_word (s : SlotMap) (slot data : U256) :
    storageLocStore s (packedUInt48Loc slot ⟨6, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus)) =
      some (s.store slot (setUint48Offset6Word (s.load slot) data)) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_uint48]
  simp only [packedUInt48Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 6 6 (by decide)).trans ?_
  rw [setUint48Offset6Word_toNat, uint48Masked_toNat]
  have hx := (s.load slot).isLt
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢
  omega

theorem clearStorage_uint256_zero {layout : StorageLayout} {s : SlotMap}
    {er : EvaledStorageRef} {slot : U256}
    (hloc : layout er = some (.leaf (uint256Loc slot))) :
    solidityClearStorage? layout s er packedUInt256StorageType =
      .ok (s.store slot (0 : U256)) := by
  simp only [solidityClearStorage?, packedUInt256StorageType, solidityLeafLoc?, hloc,
    EvalResult.ofOption, EvalResult.bind, bind]
  change EvalResult.ofOption EvalError.storageError
      (storageLocStore s (uint256Loc slot) (.int (Int.ofNat (0 : U256).toNat))) =
    .ok (s.store slot (0 : U256))
  rw [storageLocStore_uint256 s slot (0 : U256)]
  rfl

theorem storageLocStore_addr_zero (s : SlotMap) (slot : U256) :
    storageLocStore s (addressOffset0Loc slot) (.int 0) =
      some (s.store slot (setAddressOffset0Word (s.load slot) (0 : U256))) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_int_zero]
  simp only [addressOffset0Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 0 20 (by decide)).trans ?_
  rw [setAddressOffset0Word_toNat _ _ (by decide)]
  have h0 : (0 : U256).toNat = 0 := rfl
  have hx := (s.load slot).isLt
  simp only [h0, Fin.val_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢
  omega

theorem clearStorage_addr_zero {layout : StorageLayout} {s : SlotMap}
    {er : EvaledStorageRef} {slot : U256}
    (hloc : layout er = some (.leaf (addressOffset0Loc slot))) :
    solidityClearStorage? layout s er packedAddressStorageType =
      .ok (s.store slot (setAddressOffset0Word (s.load slot) (0 : U256))) := by
  simp only [solidityClearStorage?, packedAddressStorageType, solidityLeafLoc?, hloc,
    EvalResult.ofOption, EvalResult.bind, bind]
  change EvalResult.ofOption EvalError.storageError
      (storageLocStore s (addressOffset0Loc slot) (.int (Int.ofNat (0 : U256).toNat))) =
    .ok (s.store slot (setAddressOffset0Word (s.load slot) (0 : U256)))
  rw [show (Int.ofNat (0 : U256).toNat) = 0 from rfl, storageLocStore_addr_zero]
  rfl

def clearUint48Offset20Word (old : U256) : U256 :=
  BitVec.ofNat 256 (old.toNat % 2 ^ 160 + old.toNat / 2 ^ 208 * 2 ^ 208)

def clearUint48Offset26Word (old : U256) : U256 :=
  BitVec.ofNat 256 (old.toNat % 2 ^ 208)

def setUint48Offset26Word (old data : U256) : U256 :=
  BitVec.ofNat 256
    (old.toNat % 2 ^ 208 + (bitwiseAnd data uint48Mask).toNat * 2 ^ 208)

def setUint48Offset20Word (old data : U256) : U256 :=
  BitVec.ofNat 256
    (old.toNat % 2 ^ 160 + (bitwiseAnd data uint48Mask).toNat * 2 ^ 160 +
      old.toNat / 2 ^ 208 * 2 ^ 208)

theorem clearUint48Offset20Word_toNat (old : U256) :
    (clearUint48Offset20Word old).toNat =
      old.toNat % 2 ^ 160 + old.toNat / 2 ^ 208 * 2 ^ 208 := by
  unfold clearUint48Offset20Word
  apply ulit_toNat'
  have hx := old.isLt
  simp only [Nat.reducePow] at hx ⊢
  omega

theorem clearUint48Offset26Word_toNat (old : U256) :
    (clearUint48Offset26Word old).toNat = old.toNat % 2 ^ 208 := by
  unfold clearUint48Offset26Word
  apply ulit_toNat'
  have := Nat.mod_lt old.toNat (show 0 < 2 ^ 208 by decide)
  omega

theorem setUint48Offset26Word_toNat (old data : U256) :
    (setUint48Offset26Word old data).toNat =
      old.toNat % 2 ^ 208 + (bitwiseAnd data uint48Mask).toNat * 2 ^ 208 := by
  unfold setUint48Offset26Word
  apply ulit_toNat'
  have hd := uint48Masked_lt data
  simp only [EVM.twoPow, Nat.reducePow] at hd ⊢
  omega

theorem setUint48Offset20Word_toNat (old data : U256) :
    (setUint48Offset20Word old data).toNat =
      old.toNat % 2 ^ 160 + (bitwiseAnd data uint48Mask).toNat * 2 ^ 160 +
        old.toNat / 2 ^ 208 * 2 ^ 208 := by
  unfold setUint48Offset20Word
  apply ulit_toNat'
  have hd := uint48Masked_lt data
  have hx := old.isLt
  simp only [EVM.twoPow, Nat.reducePow] at hd hx ⊢
  omega

def setUint48Offset20RawWord (old data : U256) : U256 :=
  bitwiseOr
    (bitwiseAnd old (bitwiseNot (bitwiseShl (160 : U256) uint48Mask)))
    ((bitwiseShl (160 : U256) (1 : U256)) * (bitwiseAnd uint48Mask data))

theorem natLandKeepLow160High208 (n : Nat) (hn : n < 2 ^ 256) :
    n &&& ((2 ^ 160 - 1) ||| (((2 : Nat) ^ (256 - 208) - 1) <<< 208)) =
      (n % 2 ^ 160) ||| ((n / 2 ^ 208) * 2 ^ 208) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_mod_two_pow]
  rw [show (n / 2 ^ 208) * 2 ^ 208 = (n / 2 ^ 208) <<< 208 by
    rw [Nat.shiftLeft_eq]]
  rw [testBit_shiftLeft, testBit_shiftLeft]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hi160 : i < 160
  · have hnot208 : ¬ 208 ≤ i := by omega
    simp [hi160, hnot208]
  · by_cases hi208 : i < 208
    · simp [hi160, hi208]
    · have h208le : 208 ≤ i := Nat.le_of_not_gt hi208
      by_cases hi256 : i < 256
      · have hlt : i - 208 < 256 - 208 := by omega
        simp [hi160, hi208, hlt]
        exact (divPow_testBit n 208 i h208le).symm
      · have hnlt : ¬ i - 208 < 256 - 208 := by omega
        simp [hi160, hi208, hnlt]
        have hq : n / 2 ^ 208 < 2 ^ (256 - 208) := by
          apply Nat.div_lt_of_lt_mul
          norm_num
          exact hn
        have hpow : n / 2 ^ 208 < 2 ^ (i - 208) := by
          exact lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact Nat.testBit_lt_two_pow hpow

theorem setUint48Offset20RawWord_eq_setUint48Offset20Word (old data : U256) :
    setUint48Offset20RawWord old data = setUint48Offset20Word old data := by
  apply BitVec.eq_of_toNat_eq
  rw [setUint48Offset20RawWord, setUint48Offset20Word_toNat, u256_lor_toNat_exact]
  have hnot : (bitwiseNot (bitwiseShl (160 : U256) uint48Mask)).toNat =
      (2 ^ 160 - 1) ||| (((2 : Nat) ^ (256 - 208) - 1) <<< 208) := by
    decide
  have hshl : (bitwiseShl (160 : U256) (1 : U256)).toNat = 2 ^ 160 := by decide
  rw [uland_toNat old, hnot, natLandKeepLow160High208 old.toNat old.isLt, BitVec.toNat_mul, hshl,
    show bitwiseAnd uint48Mask data = bitwiseAnd data uint48Mask from BitVec.and_comm _ _]
  have hmid := uint48Masked_lt data
  rw [EVM.twoPow] at hmid
  have hlow := Nat.mod_lt old.toNat (show 0 < 2 ^ 160 by decide)
  rw [Nat.mul_comm (2 ^ 160),
    Nat.mod_eq_of_lt (show (bitwiseAnd data uint48Mask).toNat * 2 ^ 160 < 2 ^ 256 by omega),
    lor3_eq_add _ _ _ 160 208 hlow (by omega)]

theorem clearUint48Offset26Word_zero :
    clearUint48Offset26Word (0 : U256) = (0 : U256) := by
  apply BitVec.eq_of_toNat_eq
  rw [clearUint48Offset26Word_toNat]
  rfl

theorem clearUint48Offset26_after_offset20_after_address_zero (old : U256) :
    clearUint48Offset26Word
        (clearUint48Offset20Word (setAddressOffset0Word old (0 : U256))) =
      (0 : U256) := by
  apply BitVec.eq_of_toNat_eq
  rw [clearUint48Offset26Word_toNat, clearUint48Offset20Word_toNat,
    setAddressOffset0Word_toNat _ _ (by decide)]
  have h0 : (0 : U256).toNat = 0 := rfl
  rw [h0]
  simp only [Nat.reducePow]
  omega

theorem storageLocStore_uint48_offset20_zero (s : SlotMap) (slot : U256) :
    storageLocStore s (packedUInt48Loc slot ⟨20, by decide⟩ (by decide)) (.int 0) =
      some (s.store slot (clearUint48Offset20Word (s.load slot))) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_int_zero]
  simp only [packedUInt48Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 20 6 (by decide)).trans ?_
  rw [clearUint48Offset20Word_toNat]
  have h0 : (0 : U256).toNat = 0 := rfl
  simp only [h0, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
  omega

theorem storageLocStore_uint48_offset26_zero (s : SlotMap) (slot : U256) :
    storageLocStore s (packedUInt48Loc slot ⟨26, by decide⟩ (by decide)) (.int 0) =
      some (s.store slot (clearUint48Offset26Word (s.load slot))) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_int_zero]
  simp only [packedUInt48Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 26 6 (by decide)).trans ?_
  rw [clearUint48Offset26Word_toNat]
  have h0 : (0 : U256).toNat = 0 := rfl
  have hx := (s.load slot).isLt
  simp only [h0, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢
  omega

theorem storageLocStore_uint48_offset26_word (s : SlotMap) (slot data : U256) :
    storageLocStore s (packedUInt48Loc slot ⟨26, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus)) =
      some (s.store slot (setUint48Offset26Word (s.load slot) data)) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_uint48]
  simp only [packedUInt48Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 26 6 (by decide)).trans ?_
  rw [setUint48Offset26Word_toNat, uint48Masked_toNat]
  have hx := (s.load slot).isLt
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢
  omega

theorem storageLocStore_uint48_offset20_word (s : SlotMap) (slot data : U256) :
    storageLocStore s (packedUInt48Loc slot ⟨20, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus)) =
      some (s.store slot (setUint48Offset20Word (s.load slot) data)) := by
  rw [storageLocStore_none _ _ rfl, valueToWord_uint48]
  simp only [packedUInt48Loc, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 20 6 (by decide)).trans ?_
  rw [setUint48Offset20Word_toNat, uint48Masked_toNat]
  have hx := (s.load slot).isLt
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢
  omega

theorem clearStorage_uint48_offset20_zero {layout : StorageLayout} {s : SlotMap}
    {er : EvaledStorageRef} {slot : U256}
    (hloc :
      layout er = some (.leaf (packedUInt48Loc slot ⟨20, by decide⟩ (by decide)))) :
    solidityClearStorage? layout s er packedUInt48StorageType =
      .ok (s.store slot (clearUint48Offset20Word (s.load slot))) := by
  simp only [solidityClearStorage?, packedUInt48StorageType, solidityLeafLoc?, hloc,
    EvalResult.ofOption, EvalResult.bind, bind]
  change EvalResult.ofOption EvalError.storageError
      (storageLocStore s (packedUInt48Loc slot ⟨20, by decide⟩ (by decide)) (.int 0)) =
    .ok (s.store slot (clearUint48Offset20Word (s.load slot)))
  rw [storageLocStore_uint48_offset20_zero]
  rfl

theorem clearStorage_uint48_offset26_zero {layout : StorageLayout} {s : SlotMap}
    {er : EvaledStorageRef} {slot : U256}
    (hloc :
      layout er = some (.leaf (packedUInt48Loc slot ⟨26, by decide⟩ (by decide)))) :
    solidityClearStorage? layout s er packedUInt48StorageType =
      .ok (s.store slot (clearUint48Offset26Word (s.load slot))) := by
  simp only [solidityClearStorage?, packedUInt48StorageType, solidityLeafLoc?, hloc,
    EvalResult.ofOption, EvalResult.bind, bind]
  change EvalResult.ofOption EvalError.storageError
      (storageLocStore s (packedUInt48Loc slot ⟨26, by decide⟩ (by decide)) (.int 0)) =
    .ok (s.store slot (clearUint48Offset26Word (s.load slot)))
  rw [storageLocStore_uint48_offset26_zero]
  rfl

def setBoolPairTrueWord (old : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot (65535 : U256))) (257 : U256)

def clearBoolOffset1Word (old : U256) : U256 :=
  bitwiseAnd old (bitwiseNot (65280 : U256))

theorem solcSlotWord_sstore_ne (σ : TransactionState) (I : Message fork)
    (readSlot writeSlot value : U256) (hne : readSlot ≠ writeSlot) :
    solcSlotWord (sstoreState σ I.currentTarget (U256.toBeBytes writeSlot) value) I readSlot =
      solcSlotWord σ I readSlot :=
  sstoreState_getStorage_ne σ I.currentTarget readSlot writeSlot value hne

theorem clearLow16Bits_toNat (old : U256) :
    (bitwiseAnd old (bitwiseNot (65535 : U256))).toNat = old.toNat / 65536 * 65536 := by
  have hnot : (bitwiseNot (65535 : U256)).toNat = 2 ^ 256 - 2 ^ 16 := by decide
  rw [uland_toNat, hnot, land_clearLow _ 16 (by decide) old.isLt]
  simp only [Nat.reducePow]

theorem setBoolPairTrueWord_toNat (old : U256) :
    (setBoolPairTrueWord old).toNat = 257 + old.toNat / 65536 * 65536 := by
  rw [setBoolPairTrueWord, u256_lor_toNat_exact, clearLow16Bits_toNat, Nat.or_comm]
  exact lor_shift_add 257 (old.toNat / 65536) 16 (by decide)

theorem clearBoolOffset1Word_toNat (old : U256) :
    (clearBoolOffset1Word old).toNat = old.toNat % 256 + old.toNat / 65536 * 65536 := by
  rw [clearBoolOffset1Word, uland_toNat]
  have hm : (bitwiseNot (65280 : U256)).toNat =
      (2 ^ 8 - 1) ||| (2 ^ 256 - 2 ^ 16) := by decide
  rw [hm, Nat.and_or_distrib_left, Nat.and_two_pow_sub_one_eq_mod,
    land_clearLow old.toNat 16 (by decide) old.isLt]
  exact lor_shift_add (old.toNat % 2 ^ 8) (old.toNat / 2 ^ 16) 16
    (by have := Nat.mod_lt old.toNat (by decide : 0 < 2 ^ 8); omega)

def setBoolOffset1Word (old : U256) (value : Bool) : U256 :=
  BitVec.ofNat 256 (old.toNat % 256 + 256 * value.toNat + old.toNat / 65536 * 65536)

theorem setBoolOffset1Word_toNat (old : U256) (value : Bool) :
    (setBoolOffset1Word old value).toNat =
      old.toNat % 256 + 256 * value.toNat + old.toNat / 65536 * 65536 := by
  apply ulit_toNat'
  have h := old.isLt
  cases value <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.reducePow]
      at h ⊢ <;> omega

theorem setBoolOffset1Word_false (old : U256) :
    setBoolOffset1Word old false = clearBoolOffset1Word old := by
  apply BitVec.eq_of_toNat_eq
  rw [setBoolOffset1Word_toNat, clearBoolOffset1Word_toNat]
  rfl

theorem setInitializingThenInitialized (old : U256) :
    bitwiseOr (bitwiseAnd (setBoolOffset1Word old true) (bitwiseNot (255 : U256))) (1 : U256) =
      setBoolPairTrueWord old := by
  apply BitVec.eq_of_toNat_eq
  rw [packedSetTrueWord_toNat, setBoolOffset1Word_toNat, setBoolPairTrueWord_toNat]
  simp only [Bool.toNat_true, Nat.mul_one]
  omega

theorem storageLocStore_bool_offset1 (s : SlotMap) (slot : U256) (value : Bool) :
    storageLocStore s (packedBoolLocAt slot 1) (.bool value) =
      some (s.store slot (setBoolOffset1Word (s.load slot) value)) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [packedBoolLocAt, valueToWord, pure, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 1 1 (by decide)).trans ?_
  rw [setBoolOffset1Word_toNat]
  have h1 : ((1 : Fin 32) : Nat) = 1 := rfl
  have hw0 : (0 : U256).toNat = 0 := rfl
  have hw1 : (1 : U256).toNat = 1 := rfl
  have hx := (s.load slot).isLt
  cases value <;>
    simp only [h1, hw0, hw1, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_true,
      ite_false, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢ <;>
    omega

theorem solcSlotWord_sstore_present (σ : TransactionState) (I : Message fork)
    (slot value : U256) :
    solcSlotWord (sstoreState σ I.currentTarget (U256.toBeBytes slot) value) I slot = value :=
  sstoreState_getStorage_self σ I.currentTarget slot value

theorem initializingBeginWord (old : U256) :
    bitwiseAnd (div (setBoolPairTrueWord old) (256 : U256)) (255 : U256) = (1 : U256) := by
  apply BitVec.eq_of_toNat_eq
  rw [uland_toNat, div_eq_ofNat_div _ _ (by decide), BitVec.toNat_ofNat,
    show (255 : U256).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    setBoolPairTrueWord_toNat, show (256 : U256).toNat = 256 from rfl]
  have hx := old.isLt
  have h1 : (1 : U256).toNat = 1 := rfl
  simp only [h1, Nat.reducePow] at hx ⊢
  omega

def setBoolTrueOffset20Word (old : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot (bitwiseShl (160 : U256) (255 : U256))))
    (bitwiseShl (160 : U256) (1 : U256))

theorem setBoolTrueOffset20Word_toNat (old : U256) :
    (setBoolTrueOffset20Word old).toNat =
      old.toNat % 2 ^ 160 + 2 ^ 160 + old.toNat / 2 ^ 168 * 2 ^ 168 := by
  have hm : (bitwiseNot (bitwiseShl (160 : U256) (255 : U256))).toNat =
      (2 ^ 160 - 1) ||| (2 ^ 256 - 2 ^ 168) := by decide
  have hp : (bitwiseShl (160 : U256) (1 : U256)).toNat = 2 ^ 160 := by decide
  rw [setBoolTrueOffset20Word, u256_lor_toNat_exact, uland_toNat, hm, hp, Nat.and_or_distrib_left,
    Nat.and_two_pow_sub_one_eq_mod, land_clearLow old.toNat 168 (by decide) old.isLt,
    Nat.or_right_comm]
  have hlo : old.toNat % 2 ^ 160 < 2 ^ 160 := Nat.mod_lt _ (by decide)
  have hbit : old.toNat % 2 ^ 160 ||| 2 ^ 160 = old.toNat % 2 ^ 160 + 2 ^ 160 := by
    simpa only [Nat.one_mul] using lor_shift_add _ 1 160 hlo
  rw [hbit]
  exact lor_shift_add _ _ 168 (by omega)

theorem storageLocStore_bool_true_offset20 (s : SlotMap) (slot : U256) :
    storageLocStore s (packedBoolLocAt slot 20) (.bool true) =
      some (s.store slot (setBoolTrueOffset20Word (s.load slot))) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [packedBoolLocAt, valueToWord, pure, ite_true, Option.map_some]
  refine congrArg some (congrArg (SlotMap.store _ _) ?_)
  apply BitVec.eq_of_toNat_eq
  refine (replaceBytes_toNat _ _ 20 1 (by decide)).trans ?_
  rw [setBoolTrueOffset20Word_toNat]
  have h20 : ((20 : Fin 32) : Nat) = 20 := rfl
  have h1 : (1 : U256).toNat = 1 := rfl
  have hx := (s.load slot).isLt
  simp only [h20, h1, Fin.val_one, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at hx ⊢

theorem setAddressOffset0Word_comm (old bidder : U256)
    (hcanon : bidder.toNat < 2 ^ 160) :
    bitwiseOr (bitwiseAnd bidder solcAddrMask)
        (bitwiseAnd (bitwiseNot solcAddrMask) old) =
      setAddressOffset0Word old bidder := by
  unfold setAddressOffset0Word
  rw [u256_land_comm (bitwiseNot solcAddrMask) old, solcAddrMask_clean hcanon]
  exact BitVec.or_comm _ _

end Reasoning.Theory
