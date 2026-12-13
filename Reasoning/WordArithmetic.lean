import Reasoning.PackedStorage
import Reasoning.SteleBody
import Reasoning.Initcode

/-!
# Word arithmetic used by compiler proofs

Signed and unsigned arithmetic guards, byte masks, address conversions, and bounded offsets,
stated over EthLib's words (`U256 = BitVec 256`) and the word functions of its instructions
(`div`, `lessThan`, `bitwiseAnd`, `bitwiseShl`, …).  ADD/SUB/MUL are BitVec's `+`, `-`, `*`
(`add_eq_add`, `sub_eq_sub`, `mul_eq_mul` normalize EthLib's names).

Addresses are EthLib's `Address` (20 bytes): a word names the address `toAddressMasked w`, and an
address has the word `a.toU256`.  The hypotheses here are the original arithmetic bounds,
independent of any contract or bytecode.
-/

open ABI EthLib.Base EthLib.Execution.Evm Stele

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace Reasoning.Theory

/-! ## Basic word facts -/

theorem u256_zero_toNat : (0 : U256).toNat = 0 := rfl

theorem uInt256One_toNat : (1 : U256).toNat = 1 := rfl

theorem uInt256Two_toNat : (2 : U256).toNat = 2 := rfl

theorem u256_32_toNat : (32 : U256).toNat = 32 := rfl

theorem u256_64_toNat : (64 : U256).toNat = 64 := rfl

theorem u256_128_toNat : (128 : U256).toNat = 128 := rfl

theorem uInt256Two_ne_zero : (2 : U256) ≠ 0 := by decide

theorem uInt256_toNat_eq_one {a : U256} (h : a.toNat = 1) : a = 1 :=
  BitVec.eq_of_toNat_eq (by rw [h]; rfl)

theorem ofNat_toNat_mod (k : Nat) : (BitVec.ofNat 256 k).toNat = k % 2 ^ 256 :=
  BitVec.toNat_ofNat _ _

theorem ofNat_toNat_lt (n : Nat) (h : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n :=
  ulit_toNat' n h

theorem boolWordClean_iff (word : U256) :
    isZero (isZero word) = word ↔ word = 0 ∨ word = 1 := by
  unfold isZero
  by_cases hz : word = 0
  · simp [hz]
  · rw [ite_eq_right hz, ite_eq_left rfl]
    constructor
    · intro h; exact Or.inr h.symm
    · rintro (h | h)
      · exact absurd h hz
      · exact h.symm

theorem checkedMul_div_ne {a b : U256} (hb : 2 ^ 256 ≤ b.toNat * a.toNat) :
    div (b * a) a ≠ b :=
  u256_mul_div_right_overflow_ne b a hb

theorem word_add_sub_left (a b : U256) : (a + b) - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem word_div_one (word : U256) : div word 1 = word := by
  apply BitVec.eq_of_toNat_eq
  rw [udiv_toNat]
  exact Nat.div_one word.toNat

theorem u256_div_one (w : U256) : div w 1 = w := word_div_one w

theorem lnot3_add_returnSize {size : Nat} (hl : 4 ≤ size) (hb : size < 2 ^ 256) :
    bitwiseNot 3 + BitVec.ofNat 256 size = BitVec.ofNat 256 (size - 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ulit_toNat' size hb, ulit_toNat' (size - 4) (by omega), lnot_toNat_gen]
  change (2 ^ 256 - 1 - 3 + size) % 2 ^ 256 = size - 4
  omega

/-- The signed `int256` negative encoding: `-int256(x)` two's-complements to `0 - x`. -/
theorem wordOfInt_neg_natCast_eq_sub_zero (x : U256) :
    U256.fromSigned (-(Int.ofNat x.toNat)) = 0 - x := by
  rw [U256.fromSigned, BitVec.ofInt_neg, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  simp

theorem wordOfInt_neg_natCast_eq_sub_zero_of_le_sign (w : U256) (_hle : w.toNat ≤ 2 ^ 255) :
    U256.fromSigned (-(Int.ofNat w.toNat)) = 0 - w :=
  wordOfInt_neg_natCast_eq_sub_zero w

theorem wordOfInt_toNat_of_neg_of_abs_lt (i : Int) (hneg : i < 0)
    (hle : i.natAbs < 2 ^ 256) :
    (U256.fromSigned i).toNat = 2 ^ 256 - i.natAbs := by
  rw [U256.fromSigned, BitVec.toNat_ofInt]
  omega

theorem wordOfInt_ofNat_eq (k : Nat) : U256.fromSigned (Int.ofNat k) = BitVec.ofNat 256 k := by
  rw [U256.fromSigned, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]

theorem wordOfInt_sub_toUInt256 (x y : U256) :
    U256.fromSigned ((x.toNat : Int) - (y.toNat : Int)) = x - y := by
  rw [U256.fromSigned, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  simp

theorem wordOfInt_sub_words {a b : U256} (_h : b.toNat ≤ a.toNat) :
    U256.fromSigned ((a.toNat : Int) - (b.toNat : Int)) = a - b :=
  wordOfInt_sub_toUInt256 a b

theorem setAddressOffset0Word_bytecode (old dataKey : U256) :
    bitwiseOr (bitwiseAnd dataKey solcAddrMask)
        (bitwiseAnd (bitwiseNot solcAddrMask) old) =
      setAddressOffset0Word old dataKey := by
  unfold setAddressOffset0Word
  rw [show bitwiseAnd (bitwiseNot solcAddrMask) old = bitwiseAnd old (bitwiseNot solcAddrMask)
    from BitVec.and_comm _ _]
  exact BitVec.or_comm _ _

theorem ctorSetAddressWord_eq (old data : U256) :
    bitwiseOr (bitwiseAnd data solcAddrMask)
        (bitwiseAnd (bitwiseNot solcAddrMask) old) =
      setAddressOffset0Word old data :=
  setAddressOffset0Word_bytecode old data

theorem maskedWord_address_canonical (flip : U256) :
    (bitwiseAnd flip solcAddrMask).toNat < 2 ^ 160 :=
  solcAddrMask_result_canonical flip

theorem mul_zero_left (x : U256) : (0 : U256) * x = 0 := by simp

theorem uint256_mul_zero (x : U256) : x * (0 : U256) = 0 := by simp

theorem uint256_zero_mul (x : U256) : (0 : U256) * x = 0 := by simp

theorem u256_mul_zero_right (w : U256) : w * 0 = 0 := by simp

theorem u256_mul_zero_left (w : U256) : 0 * w = 0 := by simp

theorem uint256_div_zero_num (x : U256) : div 0 x = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [udiv_toNat, u256_zero_toNat, Nat.zero_div]

theorem u256_div_zero_left (w : U256) : div 0 w = 0 := uint256_div_zero_num w

theorem uInt256DivZeroTwo : div (0 : U256) 2 = 0 := by decide

theorem uInt256DivOneTwo : div (1 : U256) 2 = 0 := by decide

theorem mulDiv_cancel {x y : U256}
    (hx : x ≠ 0) (hmul : x.toNat * y.toNat < 2 ^ 256) :
    div (x * y) x = y := by
  rw [BitVec.mul_comm]
  exact checkedMul_div_eq hx (by rw [Nat.mul_comm]; exact hmul)

theorem mulDiv_cancel_comm {x y : U256}
    (hx : x ≠ 0) (hmul : x.toNat * y.toNat < 2 ^ 256) :
    div (y * x) x = y := by
  rw [BitVec.mul_comm y x]
  exact mulDiv_cancel hx hmul

theorem mulDiv_overflow_ne (x y : U256)
    (hover : 2 ^ 256 ≤ x.toNat * y.toNat) :
    div (y * x) x ≠ y :=
  u256_mul_div_right_overflow_ne y x (by rw [Nat.mul_comm]; exact hover)

theorem mulGuard_of_fit {x y : U256}
    (hy : y ≠ 0) (hfit : x.toNat * y.toNat < 2 ^ 256) :
    div (x * y) y = x :=
  checkedMul_div_eq hy hfit

theorem mulOverflow_of_guard_fail {x y : U256}
    (hy : y ≠ 0) (hguard : div (x * y) y ≠ x) :
    2 ^ 256 ≤ x.toNat * y.toNat := by
  by_contra hnot
  exact hguard (mulGuard_of_fit hy (Nat.lt_of_not_ge hnot))

theorem mulFit_of_guard {x y : U256} (hguard : div (x * y) y = x) :
    x.toNat * y.toNat < 2 ^ 256 := by
  by_contra hnot
  exact (u256_mul_div_right_overflow_ne x y (Nat.le_of_not_gt hnot)) hguard

/-- SafeMath mul division-check succeeds when the product fits and `a ≠ 0`. -/
theorem mulOkEqOne {a b : U256} (ha : a ≠ 0) (hfit : b.toNat * a.toNat < 2 ^ 256) :
    equal (div (b * a) a) b = 1 := by
  rw [checkedMul_div_eq ha hfit, uInt256_eq_self]

/-- SafeMath mul division-check fails on overflow (`2^256 ≤ b*a`). -/
theorem mulOverflowEqZero {a b : U256} (_ha : a ≠ 0) (hover : 2 ^ 256 ≤ b.toNat * a.toNat) :
    equal (div (b * a) a) b = 0 :=
  uInt256_eq_zero_of_ne (fun h => u256_mul_div_right_overflow_ne b a hover (uInt256_eq_one_eq h))

theorem u256_eq_ne_zero_to_eq {a b : U256} (h : equal a b ≠ 0) : a = b := by
  by_contra hab
  exact h (by simp [equal, hab])

theorem subOne_eq_addNotZero (a : U256) : a - 1 = a + bitwiseNot 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, lnot_toNat_gen, u256_zero_toNat, uInt256One_toNat]
  omega

theorem u256_add_lnot_zero_eq_sub_one (Z : U256) : Z + bitwiseNot 0 = Z - 1 :=
  (subOne_eq_addNotZero Z).symm

theorem lnot_zero_add (Z : U256) : bitwiseNot 0 + Z = Z - 1 := by
  rw [BitVec.add_comm, u256_add_lnot_zero_eq_sub_one]

theorem u256_lnot_zero_toNat : (bitwiseNot (0 : U256)).toNat = 2 ^ 256 - 1 := by
  rw [lnot_toNat_gen]; rfl

theorem uint256_lnot_zero_max : bitwiseNot (0 : U256) = BitVec.ofNat 256 (2 ^ 256 - 1) := by
  decide

theorem u256_pred_lt_of_ne_zero (len : U256) (hlen : len ≠ 0) :
    lessThan (len + bitwiseNot 0) len = 1 := by
  rw [u256_add_lnot_zero_eq_sub_one]
  apply ult_one
  have hpos : 0 < len.toNat := by
    by_contra hnot
    exact hlen (uint256_toNat_eq_zero (by omega))
  rw [usub_toNat (by rw [uInt256One_toNat]; omega), uInt256One_toNat]
  omega

theorem u256_sub_one_eq_pred_of_pos (w : U256) (hpos : 0 < w.toNat) :
    w - 1 = BitVec.ofNat 256 (w.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [usub_toNat (by rw [uInt256One_toNat]; omega), uInt256One_toNat,
    ulit_toNat' _ (by have := w.isLt; omega)]

theorem u256_add_lnot_zero_eq_pred_of_pos (len : U256) (hpos : 0 < len.toNat) :
    len + bitwiseNot 0 = BitVec.ofNat 256 (len.toNat - 1) := by
  rw [u256_add_lnot_zero_eq_sub_one, u256_sub_one_eq_pred_of_pos len hpos]

theorem shiftLeft96_toNat_of_lt_160 (w : U256) (hw : w.toNat < 2 ^ 160) :
    (bitwiseShl 96 w).toNat = w.toNat * 2 ^ 96 := by
  unfold bitwiseShl
  rw [ite_eq_left (by decide), BitVec.toNat_shiftLeft, show (96 : U256).toNat = 96 from rfl,
    Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem addressWord_val_clean (addr : Address) :
    bitwiseAnd addr.toU256 solcAddrMask = addr.toU256 :=
  solcAddrMask_clean (Address.toNat_toU256_lt addr)

theorem addressWord_shiftLeft96_shiftRight96 (addr : Address) :
    bitwiseShr 96 (bitwiseShl 96 addr.toU256) = addr.toU256 := by
  apply BitVec.eq_of_toNat_eq
  have hshift := shiftLeft96_toNat_of_lt_160 addr.toU256 (Address.toNat_toU256_lt addr)
  unfold bitwiseShr
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (96 : U256).toNat = 96 from rfl,
    Nat.shiftRight_eq_div_pow, hshift]
  exact Nat.mul_div_cancel _ (by positivity)

theorem addressWord_shiftLeft96_high_mask (addr : Address) :
    bitwiseAnd (bitwiseShl 96 addr.toU256) (bitwiseNot (bitwiseShl 96 1 - 1)) =
      bitwiseShl 96 addr.toU256 := by
  rw [show bitwiseNot (bitwiseShl 96 1 - 1 : U256) =
      BitVec.ofNat 256 ((2 : Nat) ^ 256 - 2 ^ 96) by decide]
  apply u256_land_high_mask_eq_self (hk := by norm_num)
  rw [shiftLeft96_toNat_of_lt_160 _ (Address.toNat_toU256_lt addr)]
  exact Nat.mul_mod_left _ _

theorem ctorAddressHighShift (a : Address) :
    bitwiseAnd (bitwiseShl 96 a.toU256) (bitwiseNot (bitwiseShl 96 1 - 1)) =
      bitwiseShl 96 a.toU256 :=
  addressWord_shiftLeft96_high_mask a

theorem ctorAddressHighShiftDecode (a : Address) :
    bitwiseShr 96 (bitwiseShl 96 a.toU256) = a.toU256 :=
  addressWord_shiftLeft96_shiftRight96 a

theorem uInt256_one_add_ofNat_of_lt {n : Nat} (_hn : n + 1 < 2 ^ 256) :
    (1 : U256) + BitVec.ofNat 256 n = BitVec.ofNat 256 (n + 1) :=
  u256_one_add_ofNat n

theorem not_u256_ge_of_toNat_lt {a b : U256} (h : a.toNat < b.toNat) : ¬ a ≥ b := by
  rw [ge_iff_le, BitVec.le_def]; omega

theorem u256_mul32_toNat_of_toNat {a : U256} {n : Nat}
    (ha : a.toNat = n) (h : 32 * n < 2 ^ 256) :
    (a * 32).toNat = 32 * n := by
  rw [umul_toNat a 32 (by rw [ha, u256_32_toNat]; omega), ha, u256_32_toNat]
  omega

theorem nat_le_paddedSize (n : Nat) : n ≤ ABI.paddedSize n := by
  have hdecomp := Nat.div_add_mod (n + 31) 32
  have hmod := Nat.mod_lt (n + 31) (by norm_num : 0 < 32)
  unfold ABI.paddedSize
  omega

theorem paddedSize_le_add31 (n : Nat) : ABI.paddedSize n ≤ n + 31 := by
  unfold ABI.paddedSize
  exact Nat.mul_div_le (n + 31) 32

theorem paddedSize_of_pos_le32 (r : Nat) (h1 : 0 < r) (h2 : r ≤ 32) : ABI.paddedSize r = 32 := by
  unfold ABI.paddedSize; omega

/-! ## Addresses

A word names the address `toAddressMasked w` (its low 160 bits); an address has the word
`a.toU256`.  EthLib states the round trips (`toAddressMasked_toU256`, `toNat_toU256_lt`,
`toNat_toU256_toAddressMasked`). -/

theorem word_of_addressOfNat_eq_mask (w : U256) :
    (toAddressMasked w).toU256 = bitwiseAnd w solcAddrMask :=
  BitVec.eq_of_toNat_eq (by rw [toNat_toU256_toAddressMasked, solcAddrMask_and_toNat])

theorem word_of_addressOfNat_eq_mask' (who : U256) :
    (toAddressMasked who).toU256 = bitwiseAnd who solcAddrMask :=
  word_of_addressOfNat_eq_mask who

theorem addressOfNat_toNat_masked (w : U256) :
    (toAddressMasked w).toU256.toNat = (bitwiseAnd w solcAddrMask).toNat := by
  rw [word_of_addressOfNat_eq_mask]

theorem accountAddress_ofNat_toNat_eq_mask (w : U256) :
    (toAddressMasked w).toU256.toNat = (bitwiseAnd solcAddrMask w).toNat := by
  rw [word_of_addressOfNat_eq_mask, u256_land_comm]

theorem accountAddressOfNat_word_eq_mask (w : U256) :
    (toAddressMasked w).toU256 = bitwiseAnd solcAddrMask w := by
  rw [word_of_addressOfNat_eq_mask, u256_land_comm]

theorem addressOfNat_eq_of_masked_word (w : U256) :
    toAddressMasked w = toAddressMasked (bitwiseAnd w solcAddrMask) := by
  rw [solcAddressValue_masked w, u256_land_comm]

theorem addressOfNat_eq_iff_solcAddrMask_eq (a b : U256) :
    toAddressMasked a = toAddressMasked b ↔
      bitwiseAnd solcAddrMask a = bitwiseAnd solcAddrMask b := by
  constructor
  · intro h
    rw [← accountAddressOfNat_word_eq_mask, ← accountAddressOfNat_word_eq_mask, h]
  · intro h
    apply Address.toU256_injective
    rw [accountAddressOfNat_word_eq_mask, accountAddressOfNat_word_eq_mask, h]

theorem solcAddrMask_idem_right (w : U256) :
    bitwiseAnd (bitwiseAnd w solcAddrMask) solcAddrMask = bitwiseAnd w solcAddrMask :=
  maskTwice w solcAddrMask

theorem solcAddrMask_idem_left (w : U256) :
    bitwiseAnd solcAddrMask (bitwiseAnd w solcAddrMask) = bitwiseAnd w solcAddrMask :=
  solcAddrMask_clean_left (solcAddrMask_result_canonical w)

theorem solcAddrMask_idem_left_left (w : U256) :
    bitwiseAnd solcAddrMask (bitwiseAnd solcAddrMask w) = bitwiseAnd solcAddrMask w := by
  rw [u256_land_comm solcAddrMask w]
  exact solcAddrMask_idem_left w

theorem maskedAddress_injective {a b : U256}
    (haddr : toAddressMasked (bitwiseAnd a solcAddrMask) =
      toAddressMasked (bitwiseAnd b solcAddrMask)) :
    bitwiseAnd a solcAddrMask = bitwiseAnd b solcAddrMask := by
  have h := congrArg Address.toU256 haddr
  rwa [word_of_addressOfNat_eq_mask, word_of_addressOfNat_eq_mask, solcAddrMask_idem_right,
    solcAddrMask_idem_right] at h

/-- The address of a word is the zero address exactly when its low 160 bits are zero. -/
theorem toAddressMasked_eq_zero_iff (w : U256) :
    toAddressMasked w = toAddressMasked 0 ↔ bitwiseAnd w solcAddrMask = 0 := by
  rw [addressOfNat_eq_iff_solcAddrMask_eq, u256_land_comm solcAddrMask w]
  simp [bitwiseAnd]

theorem maskedAddress_ne_zero_of_mask_ne_zero {w : U256}
    (h : bitwiseAnd w solcAddrMask ≠ 0) :
    toAddressMasked (bitwiseAnd w solcAddrMask) ≠ toAddressMasked 0 := by
  rw [Ne, toAddressMasked_eq_zero_iff, solcAddrMask_idem_right]; exact h

theorem addressOfNat_ne_zero_of_word_ne_zero {w : U256}
    (hcanon : w.toNat < 2 ^ 160) (hne : w ≠ 0) :
    toAddressMasked w ≠ toAddressMasked 0 := by
  rw [Ne, toAddressMasked_eq_zero_iff, solcAddrMask_clean hcanon]; exact hne

theorem addressMask_land_complement_eq_zero (w : U256) :
    bitwiseAnd (bitwiseAnd w (bitwiseNot solcAddrMask)) solcAddrMask = 0 := by
  simp [bitwiseAnd, bitwiseNot, BitVec.and_assoc]

theorem setAddressOffset0Word_zero (old : U256) :
    setAddressOffset0Word old 0 = bitwiseAnd old (bitwiseNot solcAddrMask) := by
  simp [setAddressOffset0Word, bitwiseAnd, bitwiseOr]

theorem ctorSetAddressOffset0Word_low_address (old : U256) (a : Address) :
    bitwiseAnd solcAddrMask (setAddressOffset0Word old a.toU256) = a.toU256 := by
  apply BitVec.eq_of_toNat_eq
  have ha := Address.toNat_toU256_lt a
  rw [u256_land_comm, solcAddrMask_and_toNat, setAddressOffset0Word_toNat _ _ ha,
    Nat.mul_comm (old.toNat / 2 ^ 160), Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ha

theorem addressMaskLiteral_clean_of_canonical {src : U256} (hcanon : src.toNat < 2 ^ 160) :
    bitwiseAnd (BitVec.ofNat 256 (2 ^ 160 - 1)) src = src :=
  solcAddrMask_clean_left hcanon

theorem solcAddrMask_literal_eval :
    bitwiseShl (160 : U256) 1 - 1 = solcAddrMask := solcAddrMask_build'

/-! ## Shifts, halving and parity -/

theorem rpow_div_two_toNat_le_pred {n : U256} {v : Nat}
    (hnz : n ≠ 0) (hle : n.toNat ≤ v + 1) :
    (div n 2).toNat ≤ v := by
  have hnPos : 0 < n.toNat := by
    by_contra h
    exact hnz (uint256_toNat_eq_zero (by omega))
  rw [udiv_toNat, uInt256Two_toNat]
  omega

theorem rpowShiftRight128_toNat (x : U256) :
    (bitwiseShr 128 x).toNat = x.toNat / 2 ^ 128 := by
  unfold bitwiseShr
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, u256_128_toNat, Nat.shiftRight_eq_div_pow]

theorem rpowShiftRight128_zero_of_square_fit (x : U256)
    (hfit : x.toNat * x.toNat < 2 ^ 256) :
    bitwiseShr 128 x = 0 := by
  have hxlt : x.toNat < 2 ^ 128 := by
    by_contra hnot
    have hxge : 2 ^ 128 ≤ x.toNat := Nat.le_of_not_lt hnot
    have hsqge : 2 ^ 256 ≤ x.toNat * x.toNat := by nlinarith [hxge]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [rpowShiftRight128_toNat, u256_zero_toNat]
  exact Nat.div_eq_of_lt hxlt

theorem rpowShiftRight128_ne_zero_of_square_overflow (x : U256)
    (hover : 2 ^ 256 ≤ x.toNat * x.toNat) :
    bitwiseShr 128 x ≠ 0 := by
  intro hzero
  have hnat := congrArg BitVec.toNat hzero
  rw [rpowShiftRight128_toNat, u256_zero_toNat] at hnat
  have hxlt : x.toNat < 2 ^ 128 :=
    Nat.lt_of_div_eq_zero (by norm_num : 0 < 2 ^ 128) hnat
  have hsq : x.toNat * x.toNat < 2 ^ 256 := by nlinarith [hxlt]
  omega

theorem uInt256_land_one_eq_zero_of_even {n : U256} (heven : n.toNat % 2 = 0) :
    bitwiseAnd n 1 = 0 :=
  BitVec.eq_of_toNat_eq (by rw [uInt256_land_one_toNat, heven]; rfl)

theorem uInt256_land_one_eq_one_of_odd {n : U256} (hodd : n.toNat % 2 ≠ 0) :
    bitwiseAnd n 1 = 1 :=
  BitVec.eq_of_toNat_eq (by rw [uInt256_land_one_toNat, uInt256One_toNat]; omega)

theorem u256_add_overflow_lt (a b : U256) (hover : 2 ^ 256 ≤ a.toNat + b.toNat) :
    lessThan (a + b) a = 1 := by
  apply ult_one
  rw [BitVec.toNat_add]
  have := b.isLt
  omega

theorem u256_land_zero_left (a : U256) : bitwiseAnd 0 a = 0 := by simp [bitwiseAnd]

theorem u256_land_zero_right (a : U256) : bitwiseAnd a 0 = 0 := by simp [bitwiseAnd]

theorem uint48Mask_add_toNat_mod (a b : U256) (hb : b.toNat < 2 ^ 48) :
    (bitwiseAnd (a + b) uint48Mask).toNat =
      ((bitwiseAnd a uint48Mask).toNat + b.toNat) % 2 ^ 48 := by
  rw [uint48Masked_toNat, uint48Masked_toNat, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 48 ≤ 256))]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  rw [Nat.add_mod, Nat.mod_eq_of_lt hb]

theorem uint48Mask_add_no_wrap_toNat (a b : U256)
    (hfit : (bitwiseAnd a uint48Mask).toNat + b.toNat < 2 ^ 48) :
    (bitwiseAnd (a + b) uint48Mask).toNat = (bitwiseAnd a uint48Mask).toNat + b.toNat := by
  rw [uint48Mask_add_toNat_mod a b (by omega), Nat.mod_eq_of_lt hfit]

theorem uint48AddGuard_false_of_no_wrap (a b : U256)
    (hfit : (bitwiseAnd a uint48Mask).toNat + b.toNat < 2 ^ 48) :
    lessThan (bitwiseAnd (a + b) uint48Mask) (bitwiseAnd a uint48Mask) = 0 := by
  apply ult_zero
  rw [uint48Mask_add_no_wrap_toNat a b hfit]
  exact Nat.le_add_right _ _

theorem uint48AddGuard_true_of_wrap (a b : U256)
    (hb : b.toNat < 2 ^ 48)
    (hover : 2 ^ 48 ≤ (bitwiseAnd a uint48Mask).toNat + b.toNat) :
    lessThan (bitwiseAnd (a + b) uint48Mask) (bitwiseAnd a uint48Mask) = 1 := by
  apply ult_one
  rw [uint48Mask_add_toNat_mod a b hb]
  have hx : (bitwiseAnd a uint48Mask).toNat < 2 ^ 48 := uint48Masked_lt a
  omega

/-! ## Bit masks over `Nat` -/

theorem natLandClearMiddle160_208 (n : Nat) (hn : n < 2 ^ 256) :
    Nat.land n ((2 : Nat) ^ 256 - 2 ^ 208 + 2 ^ 160 - 1) =
      n % 2 ^ 160 + (n / 2 ^ 208) * 2 ^ 208 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (n &&& ((2 : Nat) ^ 256 - 2 ^ 208 + 2 ^ 160 - 1)).testBit i =
    (n % 2 ^ 160 + n / 2 ^ 208 * 2 ^ 208).testBit i
  have hmask :
      (2 : Nat) ^ 256 - 2 ^ 208 + 2 ^ 160 - 1 =
        Nat.lor (2 ^ 160 - 1) ((2 ^ 48 - 1) <<< 208) := by
    rw [Nat.shiftLeft_eq]
    rw [nat_lor_shift_add (2 ^ 160 - 1) (2 ^ 48 - 1) 208]
    · norm_num [Nat.pow_add]
    · norm_num
  have hrhs :
      n % 2 ^ 160 + n / 2 ^ 208 * 2 ^ 208 =
        Nat.lor (n % 2 ^ 160) ((n / 2 ^ 208) * 2 ^ 208) := by
    rw [nat_lor_shift_add (n % 2 ^ 160) (n / 2 ^ 208) 208]
    · exact (Nat.mod_lt _ (by positivity : 0 < 2 ^ 160)).trans_le (by norm_num)
  rw [hmask, hrhs]
  rw [Nat.testBit_and]
  change (n.testBit i && (((2 ^ 160 - 1) ||| ((2 ^ 48 - 1) <<< 208)).testBit i)) =
    (((n % 2 ^ 160) ||| (n / 2 ^ 208 * 2 ^ 208)).testBit i)
  rw [Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  rw [show (n / 2 ^ 208) * 2 ^ 208 = (n / 2 ^ 208) <<< 208 by rw [Nat.shiftLeft_eq]]
  rw [testBit_shiftLeft, testBit_shiftLeft]
  by_cases hi160 : i < 160
  · have hi208 : i < 208 := by omega
    simp [hi160, hi208]
  · have hnot160 : ¬ i < 160 := hi160
    by_cases hi208 : i < 208
    · simp [hnot160, hi208]
    · have h208le : 208 ≤ i := Nat.le_of_not_gt hi208
      by_cases hi256 : i < 256
      · have hlt48 : i - 208 < 48 := by omega
        have hmaskBit :
            Nat.testBit 281474976710655 (i - 208) = true := by
          change Nat.testBit (2 ^ 48 - 1) (i - 208) = true
          rw [Nat.testBit_two_pow_sub_one]
          simp [hlt48]
        simp [hnot160, hi208, hmaskBit]
        exact (divPow_testBit n 208 i h208le).symm
      · have hnot48 : ¬ i - 208 < 48 := by omega
        have hmaskBit :
            Nat.testBit 281474976710655 (i - 208) = false := by
          change Nat.testBit (2 ^ 48 - 1) (i - 208) = false
          rw [Nat.testBit_two_pow_sub_one]
          simp [hnot48]
        simp [hnot160, hi208, hmaskBit]
        have hq : n / 2 ^ 208 < 2 ^ 48 := by
          apply Nat.div_lt_of_lt_mul
          rw [show 2 ^ 208 * 2 ^ 48 = (2 : Nat) ^ 256 by
            rw [← Nat.pow_add]]
          exact hn
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem natLandClearMiddle48_96 (n : Nat) (hn : n < 2 ^ 256) :
    Nat.land n ((2 : Nat) ^ 256 - 2 ^ 96 + 2 ^ 48 - 1) =
      n % 2 ^ 48 + (n / 2 ^ 96) * 2 ^ 96 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (n &&& ((2 : Nat) ^ 256 - 2 ^ 96 + 2 ^ 48 - 1)).testBit i =
    (n % 2 ^ 48 + n / 2 ^ 96 * 2 ^ 96).testBit i
  have hmask :
      (2 : Nat) ^ 256 - 2 ^ 96 + 2 ^ 48 - 1 =
        Nat.lor (2 ^ 48 - 1) ((2 ^ 160 - 1) <<< 96) := by
    rw [Nat.shiftLeft_eq]
    rw [nat_lor_shift_add (2 ^ 48 - 1) (2 ^ 160 - 1) 96]
    · norm_num [Nat.pow_add]
    · norm_num
  have hrhs :
      n % 2 ^ 48 + n / 2 ^ 96 * 2 ^ 96 =
        Nat.lor (n % 2 ^ 48) ((n / 2 ^ 96) * 2 ^ 96) := by
    rw [nat_lor_shift_add (n % 2 ^ 48) (n / 2 ^ 96) 96]
    · exact (Nat.mod_lt _ (by positivity : 0 < 2 ^ 48)).trans_le (by norm_num)
  rw [hmask, hrhs]
  rw [Nat.testBit_and]
  change (n.testBit i && (((2 ^ 48 - 1) ||| ((2 ^ 160 - 1) <<< 96)).testBit i)) =
    (((n % 2 ^ 48) ||| (n / 2 ^ 96 * 2 ^ 96)).testBit i)
  rw [Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  rw [show (n / 2 ^ 96) * 2 ^ 96 = (n / 2 ^ 96) <<< 96 by rw [Nat.shiftLeft_eq]]
  rw [testBit_shiftLeft, testBit_shiftLeft]
  by_cases hi48 : i < 48
  · have hi96 : i < 96 := by omega
    simp [hi48, hi96]
  · have hnot48 : ¬ i < 48 := hi48
    by_cases hi96 : i < 96
    · simp [hnot48, hi96]
    · have h96le : 96 ≤ i := Nat.le_of_not_gt hi96
      by_cases hi256 : i < 256
      · have hlt160 : i - 96 < 160 := by omega
        have hmaskBit :
            Nat.testBit 1461501637330902918203684832716283019655932542975
              (i - 96) = true := by
          change Nat.testBit (2 ^ 160 - 1) (i - 96) = true
          rw [Nat.testBit_two_pow_sub_one]
          simp [hlt160]
        simp [hnot48, hi96, hmaskBit]
        exact (divPow_testBit n 96 i h96le).symm
      · have hnot160 : ¬ i - 96 < 160 := by omega
        have hmaskBit :
            Nat.testBit 1461501637330902918203684832716283019655932542975
              (i - 96) = false := by
          change Nat.testBit (2 ^ 160 - 1) (i - 96) = false
          rw [Nat.testBit_two_pow_sub_one]
          simp [hnot160]
        simp [hnot48, hi96, hmaskBit]
        have hq : n / 2 ^ 96 < 2 ^ 160 := by
          apply Nat.div_lt_of_lt_mul
          rw [show 2 ^ 96 * 2 ^ 160 = (2 : Nat) ^ 256 by
            rw [← Nat.pow_add]]
          exact hn
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-! ## Comparison results -/

theorem ult_eq_zero_to_le {a b : U256} (h : lessThan a b = 0) : b.toNat ≤ a.toNat := by
  unfold lessThan at h
  split at h
  · exact absurd h (by decide)
  · omega

theorem ugt_eq_zero_to_le {a b : U256} (h : greaterThan a b = 0) : a.toNat ≤ b.toNat := by
  unfold greaterThan at h
  split at h
  · exact absurd h (by decide)
  · omega

theorem ugt_ne_zero_to_gt {a b : U256} (h : greaterThan a b ≠ 0) : b.toNat < a.toNat := by
  unfold greaterThan at h
  split at h
  · omega
  · exact absurd rfl h

theorem ugt_eq_one_toNat_lt {a b : U256} (h : greaterThan a b = 1) : b.toNat < a.toNat :=
  ugt_ne_zero_to_gt (by rw [h]; decide)

theorem ult_eq_one_of_ne_zero {a b : U256} (h : lessThan a b ≠ 0) : lessThan a b = 1 := by
  unfold lessThan at h ⊢
  split <;> simp_all

theorem u256_isZero_ne_zero_to_eq_zero {a : U256} (h : isZero a ≠ 0) : a = 0 := by
  unfold isZero at h
  split at h
  · assumption
  · exact absurd rfl h

/-! ## Signed words

A word's two's-complement reading is `U256.toSigned w`; an integer's word is `U256.fromSigned i`
(EthLib's `toSigned_fromSigned` inverts it on `[-2^255, 2^255)`).  SDIV divides the absolute
values `natAbs` of the signed readings. -/

theorem u256_size_eq_two_sign : (2 : Nat) ^ 256 = 2 ^ 255 + 2 ^ 255 := by norm_num

theorem u256_sign_lt_size : (2 : Nat) ^ 255 < 2 ^ 256 := by norm_num

theorem toSigned_zero : U256.toSigned 0 = 0 := by decide

theorem toSigned_of_lt_sign {w : U256} (h : w.toNat < 2 ^ 255) : U256.toSigned w = w.toNat := by
  unfold U256.toSigned; rw [ite_eq_left h]

theorem toSigned_of_ge_sign {w : U256} (h : 2 ^ 255 ≤ w.toNat) :
    U256.toSigned w = (w.toNat : Int) - 2 ^ 256 := by
  unfold U256.toSigned; rw [ite_eq_right (by omega)]

theorem u256_sdiv_zero_left (w : U256) : sdiv 0 w = 0 := by
  unfold sdiv
  simp only [toSigned_zero]
  split
  · rfl
  · split
    · rename_i h; exact absurd h.1 (by decide)
    · simp [U256.fromSigned]

/-- SDIV of a negative word by a nonnegative one: minus the quotient of the absolute values. -/
theorem u256_sdiv_high_low {prod rate : U256}
    (hprodHigh : 2 ^ 255 ≤ prod.toNat) (hrateLow : rate.toNat < 2 ^ 255) :
    sdiv prod rate = 0 - div (0 - prod) rate := by
  have hp := prod.isLt
  have hneg : (0 - prod).toNat = 2 ^ 256 - prod.toNat := by
    rw [usub_toNat_underflow (by rw [u256_zero_toNat]; omega), u256_zero_toNat]; omega
  unfold sdiv
  simp only [toSigned_of_ge_sign hprodHigh, toSigned_of_lt_sign hrateLow]
  by_cases hr : rate.toNat = 0
  · have hr0 : rate = 0 := uint256_toNat_eq_zero hr
    subst hr0
    simp [div]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsign : (((prod.toNat : Int) - 2 ^ 256) * (rate.toNat : Int)).sign = -1 :=
      Int.sign_eq_neg_one_of_neg (Int.mul_neg_of_neg_of_pos (by omega) (by omega))
    rw [hsign, udiv_toNat_eq]
    · have h1 : ((prod.toNat : Int) - 2 ^ 256).natAbs = (0 - prod).toNat := by omega
      have h2 : ((rate.toNat : Int)).natAbs = rate.toNat := by omega
      rw [U256.fromSigned, neg_one_mul, BitVec.ofInt_neg, BitVec.ofInt_natCast, h1, h2]
      simp
    · intro h; exact hr (by rw [h]; rfl)
where
  udiv_toNat_eq {a b : U256} (hb : b ≠ 0) : div a b = BitVec.ofNat 256 (a.toNat / b.toNat) := by
    unfold div; rw [ite_eq_right hb]

theorem u256_div_toNat_eq_of_toNat {a b z : U256} {denom : Nat}
    (ha : a.toNat = denom * z.toNat) (hb : b.toNat = denom) (hdenomPos : 0 < denom) :
    (div a b).toNat = z.toNat := by
  rw [udiv_toNat, ha, hb]
  exact Nat.mul_div_right z.toNat hdenomPos

theorem int_neg_mul_bound_to_nat {a r : Nat}
    (h : -((2 : Int) ^ 255) ≤ Int.ofNat a * -Int.ofNat r) :
    r * a ≤ 2 ^ 255 := by
  have h' : ((a * r : Nat) : Int) ≤ (2 : Int) ^ 255 := by
    push_cast
    simp only [Int.ofNat_eq_natCast] at h
    linarith
  rw [Nat.mul_comm]
  exact_mod_cast h'

theorem nat_mul_pred_mod {a M : Nat} (ha0 : 0 < a) (haM : a < M) :
    a * (M - 1) % M = M - a := by
  have hmod : a * (M - 1) = (a - 1) * M + (M - a) := by
    apply Nat.cast_injective (R := Int)
    have h1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
    have h2 : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
    have h3 : ((M - a : Nat) : Int) = (M : Int) - (a : Int) := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, h1, h2, h3]
    ring
  rw [hmod, Nat.add_mod, Nat.mul_mod_left]
  simp [Nat.mod_eq_of_lt (by omega : M - a < M)]

/-- Negating a nonzero word: `0 - w` is `2^256 - w`. -/
theorem u256_zero_sub_toNat_of_pos {w : U256} (hpos : 0 < w.toNat) :
    (0 - w).toNat = 2 ^ 256 - w.toNat := by
  rw [usub_toNat_underflow (by rw [u256_zero_toNat]; exact hpos), u256_zero_toNat]; omega

/-- The negation of a nonzero word of absolute value at most `2^255` is a negative word. -/
theorem u256_zero_sub_high {w : U256} (hpos : 0 < w.toNat) (hle : w.toNat ≤ 2 ^ 255) :
    2 ^ 255 ≤ (0 - w).toNat := by
  rw [u256_zero_sub_toNat_of_pos hpos]; omega

theorem u256_zero_sub_low_contra {q art : U256}
    (hqLe : q.toNat ≤ 2 ^ 255) (hartLow : art.toNat < 2 ^ 255) (hartNe : art ≠ 0)
    (hnegVal : (0 - q).toNat = art.toNat) : False := by
  by_cases hq : q.toNat = 0
  · rw [uint256_toNat_eq_zero hq, BitVec.sub_self] at hnegVal
    exact hartNe (uint256_toNat_eq_zero (by rw [← hnegVal]; rfl))
  · have := u256_zero_sub_high (Nat.pos_of_ne_zero hq) hqLe
    omega

/-- The SDIV bound: `|prod| / |rate| = art` with `prod` negative gives `|rate| * art ≤ 2^255`. -/
theorem u256_abs_div_eq_bound_to_sign {prod : U256} {rabs art : Nat}
    (hprodHigh : 2 ^ 255 ≤ prod.toNat)
    (hdiv : (U256.toSigned prod).natAbs / rabs = art) :
    rabs * art ≤ 2 ^ 255 := by
  have hp := prod.isLt
  have habs : (U256.toSigned prod).natAbs = 2 ^ 256 - prod.toNat := by
    rw [toSigned_of_ge_sign hprodHigh]; omega
  rw [← hdiv, habs]
  calc rabs * ((2 ^ 256 - prod.toNat) / rabs) ≤ 2 ^ 256 - prod.toNat := Nat.mul_div_le _ _
    _ ≤ 2 ^ 255 := by omega

theorem slt_zero_eq_zero_to_nonneg (w : U256) (h : signedLessThan w 0 = 0) :
    0 ≤ U256.toSigned w := by
  unfold signedLessThan at h
  rw [toSigned_zero] at h
  split at h
  · exact absurd h (by decide)
  · omega

theorem sgt_zero_eq_zero_to_nonpos (w : U256) (h : signedGreaterThan w 0 = 0) :
    U256.toSigned w ≤ 0 := by
  unfold signedGreaterThan at h
  rw [toSigned_zero] at h
  split at h
  · exact absurd h (by decide)
  · omega

theorem slt_zero_ne_zero_to_neg (w : U256) (h : signedLessThan w 0 ≠ 0) :
    U256.toSigned w < 0 := by
  unfold signedLessThan at h
  rw [toSigned_zero] at h
  split at h
  · assumption
  · exact absurd rfl h

theorem sgt_zero_ne_zero_to_pos (w : U256) (h : signedGreaterThan w 0 ≠ 0) :
    0 < U256.toSigned w := by
  unfold signedGreaterThan at h
  rw [toSigned_zero] at h
  split at h
  · assumption
  · exact absurd rfl h

theorem uintWordLeMaxInt256_of_slt_zero {w : U256} (hmax : signedLessThan w 0 = 0) :
    Int.ofNat w.toNat ≤ maxInt256 := by
  have hnonneg := slt_zero_eq_zero_to_nonneg w hmax
  have := w.isLt
  unfold U256.toSigned at hnonneg
  unfold maxInt256
  simp only [Int.ofNat_eq_natCast]
  split at hnonneg <;> omega

theorem u256_toNat_lt_sign_of_slt_zero {w : U256} (hslt : signedLessThan w 0 = 0) :
    w.toNat < 2 ^ 255 := by
  have hle := uintWordLeMaxInt256_of_slt_zero hslt
  unfold maxInt256 at hle
  simp only [Int.ofNat_eq_natCast] at hle
  omega

theorem u256_slt_zero_ne_zero_of_high {w : U256} (hhi : 2 ^ 255 ≤ w.toNat) :
    signedLessThan w 0 ≠ 0 := by
  rw [show (0 : U256) = BitVec.ofNat 256 0 from rfl, slt_lit_one_high (by norm_num) hhi]
  decide

theorem uintWordGtMaxInt256_of_slt_ne_zero {w : U256} (hslt : signedLessThan w 0 ≠ 0) :
    maxInt256 < Int.ofNat w.toNat := by
  have hneg := slt_zero_ne_zero_to_neg w hslt
  unfold U256.toSigned at hneg
  unfold maxInt256
  simp only [Int.ofNat_eq_natCast]
  split at hneg <;> omega

/-- An integer in the signed range is the signed reading of its word. -/
theorem int_eq_signed_word_of_range_mod {i : Int} {w : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = w) : i = U256.toSigned w := by
  rw [← hw, U256.toSigned_fromSigned hlo hhi]

theorem int_nonneg_of_word_slt_zero {i : Int} {w : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = w) (hslt : signedLessThan w 0 = 0) : 0 ≤ i := by
  rw [int_eq_signed_word_of_range_mod hlo hhi hw]
  exact slt_zero_eq_zero_to_nonneg w hslt

theorem int_nonpos_of_word_sgt_zero {i : Int} {w : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = w) (hsgt : signedGreaterThan w 0 = 0) : i ≤ 0 := by
  rw [int_eq_signed_word_of_range_mod hlo hhi hw]
  exact sgt_zero_eq_zero_to_nonpos w hsgt

theorem int_neg_of_word_slt_ne_zero {i : Int} {w : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = w) (hslt : signedLessThan w 0 ≠ 0) : i < 0 := by
  rw [int_eq_signed_word_of_range_mod hlo hhi hw]
  exact slt_zero_ne_zero_to_neg w hslt

theorem int_pos_of_word_sgt_ne_zero {i : Int} {w : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = w) (hsgt : signedGreaterThan w 0 ≠ 0) : 0 < i := by
  rw [int_eq_signed_word_of_range_mod hlo hhi hw]
  exact sgt_zero_ne_zero_to_pos w hsgt

theorem signedAddGuardNegCond_of_word {i : Int} {word old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = word)
    (hneg : signedLessThan word 0 = 0 ∨ greaterThan new old = 0) :
    0 ≤ i ∨ new.toNat ≤ old.toNat := by
  rcases hneg with hslt | hgt
  · exact Or.inl (int_nonneg_of_word_slt_zero hlo hhi hw hslt)
  · exact Or.inr (ugt_eq_zero_to_le hgt)

theorem signedAddGuardPosCond_of_word {i : Int} {word old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = word)
    (hpos : signedGreaterThan word 0 = 0 ∨ lessThan new old = 0) :
    i ≤ 0 ∨ old.toNat ≤ new.toNat := by
  rcases hpos with hsgt | hlt
  · exact Or.inl (int_nonpos_of_word_sgt_zero hlo hhi hw hsgt)
  · exact Or.inr (ult_eq_zero_to_le hlt)

theorem signedAddGuardNegFalseCond_of_word {i : Int} {word old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = word)
    (hnegFail : ¬ (signedLessThan word 0 = 0 ∨ greaterThan new old = 0)) :
    i < 0 ∧ old.toNat < new.toNat :=
  ⟨int_neg_of_word_slt_ne_zero hlo hhi hw (fun h => hnegFail (Or.inl h)),
    ugt_ne_zero_to_gt (fun h => hnegFail (Or.inr h))⟩

theorem signedAddGuardPosFalseCond_of_word {i : Int} {word old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ i) (hhi : i < (2 : Int) ^ 255)
    (hw : U256.fromSigned i = word)
    (hposFail : ¬ (signedGreaterThan word 0 = 0 ∨ lessThan new old = 0)) :
    0 < i ∧ new.toNat < old.toNat :=
  ⟨int_pos_of_word_sgt_ne_zero hlo hhi hw (fun h => hposFail (Or.inl h)),
    ult_ne_zero_toNat_lt (fun h => hposFail (Or.inr h))⟩

theorem signedAddGuardNegCond_of_not {i : Int} {old new : Nat}
    (h : ¬ (0 ≤ i ∨ new ≤ old)) : i < 0 ∧ old < new := by
  omega

theorem signedAddGuardPosCond_of_not {i : Int} {old new : Nat}
    (h : ¬ (i ≤ 0 ∨ old ≤ new)) : 0 < i ∧ new < old := by
  omega

theorem signedSubGuardNegCond_of_word {dtab : Int} {dtabWord old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ dtab) (hhi : dtab < (2 : Int) ^ 255)
    (hw : U256.fromSigned dtab = dtabWord)
    (h : signedGreaterThan dtabWord 0 = 0 ∨ greaterThan new old = 0) :
    dtab ≤ 0 ∨ new.toNat ≤ old.toNat := by
  rcases h with hsgt | hgt
  · exact Or.inl (int_nonpos_of_word_sgt_zero hlo hhi hw hsgt)
  · exact Or.inr (ugt_eq_zero_to_le hgt)

theorem signedSubGuardPosCond_of_word {dtab : Int} {dtabWord old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ dtab) (hhi : dtab < (2 : Int) ^ 255)
    (hw : U256.fromSigned dtab = dtabWord)
    (h : signedLessThan dtabWord 0 = 0 ∨ lessThan new old = 0) :
    0 ≤ dtab ∨ old.toNat ≤ new.toNat := by
  rcases h with hslt | hlt
  · exact Or.inl (int_nonneg_of_word_slt_zero hlo hhi hw hslt)
  · exact Or.inr (ult_eq_zero_to_le hlt)

theorem signedSubGuardNegFailCond_of_word {dtab : Int} {dtabWord old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ dtab) (hhi : dtab < (2 : Int) ^ 255)
    (hw : U256.fromSigned dtab = dtabWord)
    (h : ¬ (signedGreaterThan dtabWord 0 = 0 ∨ greaterThan new old = 0)) :
    0 < dtab ∧ old.toNat < new.toNat :=
  ⟨int_pos_of_word_sgt_ne_zero hlo hhi hw (fun h' => h (Or.inl h')),
    ugt_ne_zero_to_gt (fun h' => h (Or.inr h'))⟩

theorem signedSubGuardPosFailCond_of_word {dtab : Int} {dtabWord old new : U256}
    (hlo : -((2 : Int) ^ 255) ≤ dtab) (hhi : dtab < (2 : Int) ^ 255)
    (hw : U256.fromSigned dtab = dtabWord)
    (h : ¬ (signedLessThan dtabWord 0 = 0 ∨ lessThan new old = 0)) :
    dtab < 0 ∧ new.toNat < old.toNat :=
  ⟨int_neg_of_word_slt_ne_zero hlo hhi hw (fun h' => h (Or.inl h')),
    ult_ne_zero_toNat_lt (fun h' => h (Or.inr h'))⟩

/-- Subtracting a signed integer from a word wraps like SUB of its word. -/
theorem signedSubWrap (old sub : U256) (subInt : Int) (hsub : U256.fromSigned subInt = sub) :
    U256.fromSigned ((old.toNat : Int) - subInt) = old - sub := by
  rw [← hsub, U256.fromSigned, U256.fromSigned, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  simp

/-- Adding a signed integer to a word wraps like ADD of its word. -/
theorem signedAddWrap (old wad : U256) (wadInt : Int) (hwad : U256.fromSigned wadInt = wad) :
    U256.fromSigned ((old.toNat : Int) + wadInt) = wad + old := by
  rw [← hwad, U256.fromSigned, U256.fromSigned, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.add_comm]
  simp

/-! ## Checked multiplication guards -/

theorem uintCheckedMulFail_to_overflow {a b : U256}
    (hfail : ¬ (b = 0 ∨ equal (div (a * b) b) a ≠ 0)) :
    2 ^ 256 ≤ a.toNat * b.toNat := by
  by_contra hnot
  apply hfail
  by_cases hb : b = 0
  · exact Or.inl hb
  · right
    rw [mulGuard_of_fit hb (by omega), uInt256_eq_self]
    decide

theorem uintCheckedMulGuard_to_fit_and_source_guard {a b : U256}
    (hguard : b = 0 ∨ equal (div (a * b) b) a ≠ 0) :
    a.toNat * b.toNat < 2 ^ 256 ∧
      (b.toNat = 0 ∨ (a * b).toNat / b.toNat = a.toNat) := by
  by_cases hb : b = 0
  · subst hb
    exact ⟨by simp, Or.inl rfl⟩
  · rcases hguard with h | h
    · exact absurd h hb
    · have hdiv := u256_eq_ne_zero_to_eq h
      refine ⟨mulFit_of_guard hdiv, Or.inr ?_⟩
      have := congrArg BitVec.toNat hdiv
      rwa [udiv_toNat] at this

/-! ## AND/OR with zero -/

theorem u256_land_left_ne_zero_of_land_ne_zero {a b : U256} (h : bitwiseAnd a b ≠ 0) : a ≠ 0 := by
  rintro rfl; exact h (u256_land_zero_left b)

theorem u256_land_right_ne_zero_of_land_ne_zero {a b : U256} (h : bitwiseAnd a b ≠ 0) : b ≠ 0 := by
  rintro rfl; exact h (u256_land_zero_right a)

theorem u256_lor_left_ne_zero_of_lor_ne_zero_right_zero {a b : U256}
    (h : bitwiseOr a b ≠ 0) (hb : b = 0) : a ≠ 0 := by
  rw [hb, u256_lor_zero] at h
  exact h

theorem u256_lor_one_left_ne_zero (w : U256) : bitwiseOr 1 w ≠ 0 := u256_lor_one_ne_zero w

theorem u256_lor_one_ne_zero' (w : U256) : bitwiseOr 1 w ≠ 0 := u256_lor_one_ne_zero w

theorem u256_lor_one_right_ne_zero (w : U256) : bitwiseOr w 1 ≠ 0 := by
  rw [show bitwiseOr w 1 = bitwiseOr 1 w from BitVec.or_comm _ _]
  exact u256_lor_one_ne_zero w

theorem nat_lor_lt_two_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.lor a b < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

theorem u256_lor_eq_zero_left {a b : U256} (h : bitwiseOr a b = 0) : a = 0 := by
  have := congrArg (fun x => bitwiseAnd x a) h
  simp [bitwiseOr, bitwiseAnd, BitVec.and_comm, BitVec.and_or_distrib_left] at this
  exact this.1

theorem u256_lor_eq_zero_right {a b : U256} (h : bitwiseOr a b = 0) : b = 0 :=
  u256_lor_eq_zero_left (a := b) (b := a) (by rw [← h]; exact BitVec.or_comm _ _)

theorem u256_lor_ne_zero_right {a b : U256} (hb : b ≠ 0) : bitwiseOr a b ≠ 0 :=
  fun h => hb (u256_lor_eq_zero_right h)

theorem u256_xor_ne_zero_of_ne {a b : U256} (h : a ≠ b) : bitwiseXor a b ≠ 0 := by
  intro hx
  apply h
  have := congrArg (fun x => x ^^^ b) hx
  simpa [bitwiseXor, BitVec.xor_assoc] using this

theorem u256_add_one_ne_self (x : U256) : x + 1 ≠ x := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, uInt256One_toNat] at this
  have := x.isLt
  omega

theorem u256_add_one_ne_self' (a : U256) : a + 1 ≠ a := u256_add_one_ne_self a

/-! ## Additions without wrap, cursors and offsets -/

theorem u256_add_zero (K : U256) : K + 0 = K := by simp

theorem uadd_zero_r (a : U256) : a + 0 = a := by simp

theorem uadd_assoc (a b c : U256) : a + b + c = a + (b + c) := BitVec.add_assoc a b c

theorem clearCursor_toNat (K : U256) (oldWords i : Nat)
    (hK : K.toNat + oldWords < 2 ^ 256) (hi : i ≤ oldWords) :
    (K + BitVec.ofNat 256 i).toNat = K.toNat + i :=
  uadd_word_ofNat_toNat K i (by omega)

theorem clearCursor_succ (K : U256) (a : Nat) :
    (1 : U256) + (K + BitVec.ofNat 256 a) = K + BitVec.ofNat 256 (a + 1) := by
  rw [← u256_one_add_ofNat, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm 1 K]

theorem uadd_ofNat_succ (b : U256) (k : Nat) :
    (1 : U256) + (b + BitVec.ofNat 256 k) = b + BitVec.ofNat 256 (k + 1) :=
  clearCursor_succ b k

theorem land255_double (x : U256) :
    bitwiseAnd (bitwiseAnd 255 x) 255 = bitwiseAnd x 255 := by
  simp only [bitwiseAnd]
  rw [BitVec.and_comm 255 x, BitVec.and_assoc, BitVec.and_self]

theorem longFuel_continue_nat {n i : Nat} (hn : 0 < n) (hi : i < (n - 1) / 32) :
    32 * i + 32 < n := by
  have hiSucc : i + 1 ≤ (n - 1) / 32 := Nat.succ_le_of_lt hi
  have hmul : 32 * (i + 1) ≤ 32 * ((n - 1) / 32) := Nat.mul_le_mul_left 32 hiSucc
  have hdiv : 32 * ((n - 1) / 32) ≤ n - 1 := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - 1) 32
  omega

theorem longFuel_done_nat {n : Nat} (hn : 0 < n) : n ≤ 32 * ((n - 1) / 32) + 32 := by
  have hdecomp : n - 1 = (n - 1) / 32 * 32 + (n - 1) % 32 := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (n - 1) 32).symm
  have hmod : (n - 1) % 32 < 32 := Nat.mod_lt _ (by decide)
  omega

theorem longFuel_bound {n : Nat} (hn : n < 2 ^ 255) :
    160 + 32 * ((n - 1) / 32) + 32 < 2 ^ 256 := by
  have hdiv : 32 * ((n - 1) / 32) ≤ n - 1 := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - 1) 32
  omega

/-- Wrapping `sub` on store, valid even on underflow (solc 0.5 `unchecked`). -/
theorem wordOfInt_sub_natCasts (a b : U256) :
    U256.fromSigned (Int.ofNat a.toNat - Int.ofNat b.toNat) = a - b :=
  wordOfInt_sub_toUInt256 a b

/-- `fromSigned (a - b) = a - b` when `b ≤ a` (the unchecked `-=` on store). -/
theorem wordOfInt_sub_words_of_le (a b : U256) (_hle : b.toNat ≤ a.toNat) :
    U256.fromSigned (Int.ofNat a.toNat - Int.ofNat b.toNat) = a - b :=
  wordOfInt_sub_toUInt256 a b

theorem high168Mask_toNat (old : U256) :
    (bitwiseAnd (BitVec.ofNat 256 (2 ^ 256 - 2 ^ 168)) old).toNat =
      (old.toNat / 2 ^ 168) * 2 ^ 168 :=
  u256_land_high_mask_toNat old 168 (by norm_num)

/-- The `2^64 - 1` literal built by `PUSH1 1; PUSH1 1; PUSH1 0x40; SHL; SUB`. -/
theorem u64mask_toNat : (bitwiseShl 0x40 1 - 1 : U256).toNat = 2 ^ 64 - 1 := by decide

/-- The length bound check `iszero(gt(n, 2^64-1))` is taken when the array length `n < 2^64`. -/
theorem decoderValidLen (n : Nat) (hn : n < 2 ^ 64) :
    isZero (greaterThan (BitVec.ofNat 256 n) (bitwiseShl 0x40 1 - 1)) ≠ 0 := by
  rw [ugt_zero (by rw [u64mask_toNat, ulit_toNat' _ (by omega)]; omega)]
  decide

/-- The decoded array head `0x80 + 0x20 = 0xa0`. -/
theorem arrayHead_eq : (128 + BitVec.ofNat 256 32 : U256) = BitVec.ofNat 256 160 := by decide

theorem arrayHead_toNat : (128 + BitVec.ofNat 256 32 : U256).toNat = 160 := by
  rw [arrayHead_eq]; rfl

theorem add128_32_toNat : ((128 : U256) + 32).toNat = 160 := by decide

theorem u256_add_ne_zero_of_right_ne_zero {a b : U256}
    (hb : b ≠ 0) (hfit : a.toNat + b.toNat < 2 ^ 256) : a + b ≠ 0 := by
  intro hzero
  have hz := congrArg BitVec.toNat hzero
  rw [BitVec.toNat_add_of_lt hfit, u256_zero_toNat] at hz
  exact hb (uint256_toNat_eq_zero (by omega))

/-- Checked-add overflow: `a > b + a` when `a + b` wraps. -/
theorem checkedAddOverflowGt (a b : U256) (hover : 2 ^ 256 ≤ a.toNat + b.toNat) :
    greaterThan a (b + a) = 1 := by
  apply ugt_one
  rw [BitVec.toNat_add]
  have := b.isLt
  omega

theorem checkedAddNoOverflowGt (a b : U256) (hfit : a.toNat + b.toNat < 2 ^ 256) :
    greaterThan a (b + a) = 0 := by
  apply ugt_zero
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem u256_gt_add_right_of_overflow (target addend : U256)
    (hover : 2 ^ 256 ≤ target.toNat + addend.toNat) :
    greaterThan target (addend + target) = 1 :=
  checkedAddOverflowGt target addend hover

theorem u256_gt_add_right_of_overflow' (count weight : U256)
    (hover : 2 ^ 256 ≤ count.toNat + weight.toNat) :
    greaterThan count (weight + count) = 1 :=
  checkedAddOverflowGt count weight hover

theorem addressMask_div256_doubleMask (w : U256) :
    bitwiseAnd solcAddrMask (bitwiseAnd solcAddrMask (div w 256)) =
      bitwiseAnd (div w 256) solcAddrMask := by
  rw [solcAddrMask_idem_left_left, u256_land_comm]

theorem uint256Word_of_nonneg_int_toNat (biddingTime : Int)
    (h0 : 0 ≤ biddingTime) (hlt : biddingTime < 2 ^ 256) :
    (BitVec.ofNat 256 biddingTime.toNat).toNat = biddingTime.toNat :=
  constructorUInt256Word_toNat biddingTime h0 hlt

theorem uint256Word_of_nonneg_int_toNat' (revealTime : Int)
    (h0 : 0 ≤ revealTime) (hlt : revealTime < 2 ^ 256) :
    (BitVec.ofNat 256 revealTime.toNat).toNat = revealTime.toNat :=
  constructorUInt256Word_toNat revealTime h0 hlt

theorem add4_word_toNat (w : U256) (hle : w.toNat ≤ ABI.solcMaxU64) :
    ((4 : U256) + w).toNat = 4 + w.toNat := by
  unfold ABI.solcMaxU64 at hle
  rw [BitVec.toNat_add_of_lt (by rw [show (4 : U256).toNat = 4 from rfl]; omega)]
  rfl

theorem add4_word_add31_toNat (w : U256) (hle : w.toNat ≤ ABI.solcMaxU64) :
    (((4 : U256) + w) + 31).toNat = 4 + w.toNat + 31 := by
  have h4 := add4_word_toNat w hle
  unfold ABI.solcMaxU64 at hle
  rw [BitVec.toNat_add_of_lt (by rw [h4, show (31 : U256).toNat = 31 from rfl]; omega), h4]
  rfl

theorem calldataArrayElemAddr_toNat {off i : U256} {lim : Nat}
    (hbound : 4 + (off.toNat + 32 + 32 * i.toNat) + 32 ≤ lim)
    (hsize : lim < 2 ^ 256) :
    ((32 : U256) * i + (((4 : U256) + off) + 32)).toNat =
      4 + (off.toNat + 32 + 32 * i.toNat) := by
  have hmul : ((32 : U256) * i).toNat = 32 * i.toNat := by
    rw [BitVec.toNat_mul, u256_32_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : ((4 : U256) + off).toNat = 4 + off.toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [show (4 : U256).toNat = 4 from rfl]; omega)]; rfl
  have h32 : (((4 : U256) + off) + 32).toNat = 4 + off.toNat + 32 := by
    rw [BitVec.toNat_add_of_lt (by rw [h4, u256_32_toNat]; omega), h4, u256_32_toNat]
  rw [BitVec.toNat_add_of_lt (by rw [hmul, h32]; omega), hmul, h32]
  omega

theorem word_ne_of_u256_eq_zero {a b : U256} (h : equal a b = 0) : a ≠ b := by
  rintro rfl
  rw [uInt256_eq_self] at h
  exact absurd h (by decide)

/-! ## Literals, `min`, and halving -/

theorem u256_min32_ofNat_toNat_of_ge32 (n : Nat) (h1 : 32 ≤ n) (h2 : n < 2 ^ 256) :
    (min (32 : U256) (BitVec.ofNat 256 n)).toNat = 32 :=
  umin_ofNat_right_toNat_of_ge (c := 32) (by norm_num) h1 h2

theorem u256_min32_ofNat_toNat_of_lt32 (n : Nat) (h : n < 32) :
    (min (32 : U256) (BitVec.ofNat 256 n)).toNat = n :=
  umin_ofNat_right_toNat_of_lt (c := 32) (by norm_num) h (by omega)

theorem ctorMin32_toNat_of_lt {n : Nat} (h : n < 32) :
    (min (32 : U256) (BitVec.ofNat 256 n)).toNat = n :=
  u256_min32_ofNat_toNat_of_lt32 n h

theorem ctorMin32_toNat_of_ge {n : Nat} (h32 : 32 ≤ n) (hsize : n < 2 ^ 256) :
    (min (32 : U256) (BitVec.ofNat 256 n)).toNat = 32 :=
  u256_min32_ofNat_toNat_of_ge32 n h32 hsize

theorem word_ofNat_add_one_eq (slot : U256) :
    BitVec.ofNat 256 (slot.toNat + 1) = slot + 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, uInt256One_toNat]

theorem cDiv_mul2 {v : U256} (h : 2 * v.toNat < 2 ^ 256) : div (v * 2) 2 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [udiv_toNat, mul2_toNat h, uInt256Two_toNat]
  omega

theorem cMul2_wrap_toNat {v : U256} (hover : 2 ^ 256 ≤ 2 * v.toNat) :
    (v * 2).toNat = 2 * v.toNat - 2 ^ 256 := by
  rw [BitVec.toNat_mul, uInt256Two_toNat]
  have := v.isLt
  omega

theorem cDiv_mul2_overflow_lt {v : U256} (hover : 2 ^ 256 ≤ 2 * v.toNat) :
    (div (v * 2) 2).toNat < v.toNat := by
  rw [udiv_toNat, cMul2_wrap_toNat hover, uInt256Two_toNat]
  have := v.isLt
  omega

theorem cEq_mul2_div_overflow {v : U256} (hover : 2 ^ 256 ≤ 2 * v.toNat) :
    equal v (div (v * 2) 2) = 0 := by
  apply uInt256_eq_zero_of_ne
  intro h
  have hlt := cDiv_mul2_overflow_lt hover
  rw [← uInt256_eq_one_eq h] at hlt
  omega

theorem cAdd1_overflow_gt {v : U256} (hover : 2 ^ 256 ≤ v.toNat + 1) :
    greaterThan 1 (v + 1) = 1 := by
  apply ugt_one
  rw [BitVec.toNat_add, uInt256One_toNat]
  have := v.isLt
  omega

theorem ctorCheckedAddOverflowLt (timestamp biddingTime : U256)
    (hover : 2 ^ 256 ≤ timestamp.toNat + biddingTime.toNat) :
    lessThan (biddingTime + timestamp) timestamp = 1 :=
  constructorCheckedAddOverflowLt timestamp biddingTime hover

theorem ctorCheckedAddNoOverflowLt (timestamp biddingTime : U256)
    (hno : ¬ 2 ^ 256 ≤ timestamp.toNat + biddingTime.toNat) :
    lessThan (biddingTime + timestamp) timestamp = 0 :=
  constructorCheckedAddNoOverflowLt timestamp biddingTime hno

theorem u256_div2_toNat_lt_sign {header len : U256} (hlen : len = div header 2) :
    len.toNat < 2 ^ 255 := by
  rw [hlen, udiv_toNat, uInt256Two_toNat]
  have := header.isLt
  omega

/-! ## Word comparisons against `aw * 32`

Pure word facts about `aw * 32` (the old active-word memory bound). -/

theorem wordMul32_toNat {aw : U256} (hNoWrap : aw.toNat * 32 < 2 ^ 256) :
    (aw * 32).toNat = aw.toNat * 32 := by
  rw [BitVec.toNat_mul, u256_32_toNat]; exact Nat.mod_eq_of_lt hNoWrap

/-- Symbolic `¬ off ≥ aw·32` from `off < aw.toNat·32` (no `aw·32` overflow). -/
theorem wordMul32_not_ge_of_lt {off aw : U256} (hlt : off.toNat < aw.toNat * 32)
    (hNoWrap : aw.toNat * 32 < 2 ^ 256) : ¬ off ≥ aw * 32 := by
  rw [ge_iff_le, BitVec.le_def, wordMul32_toNat hNoWrap]; omega

theorem awNotGe {aw : U256} (hawsz : aw.toNat * 32 < 2 ^ 256) (haw : 8 ≤ aw.toNat)
    (off : U256) (hoff : off.toNat ≤ 228) : ¬ (off ≥ aw * 32) :=
  wordMul32_not_ge_of_lt (by omega) hawsz

theorem not_mload64_oob_of_aw_ge3_small {aw : U256}
    (haw : 3 ≤ aw.toNat) (hawSmall : aw.toNat * 32 < 2 ^ 256) :
    ¬ ((64 : U256) ≥ aw * 32) :=
  wordMul32_not_ge_of_lt (by rw [u256_64_toNat]; omega) hawSmall

theorem wordMul32_not_le64_of_ge3 {aw : U256}
    (hge : 3 ≤ aw.toNat) (hNoWrap : aw.toNat * 32 < 2 ^ 256) :
    ¬ (64 : U256) ≥ aw * 32 :=
  not_mload64_oob_of_aw_ge3_small hge hNoWrap

theorem set_Mul32_not_le128_of_ge5 {aw : U256}
    (hge : 5 ≤ aw.toNat) (hNoWrap : aw.toNat * 32 < 2 ^ 256) :
    ¬ (128 : U256) ≥ aw * 32 :=
  wordMul32_not_ge_of_lt (by rw [u256_128_toNat]; omega) hNoWrap

theorem set_Mul32_not_le64_of_ge5 {aw : U256}
    (hge : 5 ≤ aw.toNat) (hNoWrap : aw.toNat * 32 < 2 ^ 256) :
    ¬ (64 : U256) ≥ aw * 32 :=
  not_mload64_oob_of_aw_ge3_small (by omega) hNoWrap

/-! ## Solidity `bytes`/`string` storage headers -/

theorem land_one_eq_one_of_ne_zero {w : U256} (h : bitwiseAnd w 1 ≠ 0) : bitwiseAnd w 1 = 1 := by
  apply BitVec.eq_of_toNat_eq
  have hbit := uInt256_land_one_toNat w
  have hne : (bitwiseAnd w 1).toNat ≠ 0 := fun hz => h (uint256_toNat_eq_zero hz)
  rw [uInt256One_toNat]
  omega

theorem solidityBytesLongValid_gt31 {header len : U256}
    (hflag : bitwiseAnd header 1 ≠ 0)
    (hvalid : bitwiseAnd header 1 - lessThan len 32 ≠ 0) :
    lessThan 31 len ≠ 0 := by
  rw [land_one_eq_one_of_ne_zero hflag] at hvalid
  have hge32 : 32 ≤ len.toNat := by
    by_contra hlt
    exact hvalid (by rw [ult_one (by rw [u256_32_toNat]; omega)]; decide)
  rw [ult_one (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]
  decide

theorem solidityBytesLongValid_nonzero {header len : U256}
    (hflag : bitwiseAnd header 1 ≠ 0)
    (hvalid : bitwiseAnd header 1 - lessThan len 32 ≠ 0) :
    len ≠ 0 := by
  have hgtNat := ult_ne_zero_toNat_lt (solidityBytesLongValid_gt31 hflag hvalid)
  rintro rfl
  exact absurd hgtNat (by decide)

theorem ceil32_eq_pred_div_add_one {n : Nat} (hn : 0 < n) :
    (31 + n) / 32 = (n - 1) / 32 + 1 := by
  omega

theorem u256_gt31_eq_zero_of_lt32 {len : U256} (hlt32 : len.toNat < 32) :
    lessThan 31 len = 0 :=
  ult_zero (by rw [show (31 : U256).toNat = 31 from rfl]; omega)

theorem shortPackedHeader_mask_of_short {len : U256} (hshort : len.toNat < 32) :
    bitwiseNot (bitwiseShr (8 * len) (bitwiseNot 0)) =
      BitVec.ofNat 256 (2 ^ 256 - 2 ^ (256 - 8 * len.toNat)) := by
  have hlen : len = BitVec.ofNat 256 len.toNat := (u256_ofNat_toNat len).symm
  generalize len.toNat = n at hlen hshort ⊢
  subst hlen
  interval_cases n <;> decide

theorem solidityBytesHeaderWord_long_flag {len : Nat}
    (hlong : ¬ len < 32) (hlenMax : len ≤ ABI.solcMaxU64) :
    bitwiseAnd (solidityBytesHeaderWord len) 1 ≠ 0 := by
  unfold ABI.solcMaxU64 at hlenMax
  intro hzero
  have hbit := uInt256_land_one_toNat (solidityBytesHeaderWord len)
  rw [hzero, u256_zero_toNat, solidityBytesHeaderWord, ite_eq_right hlong,
    ulit_toNat' _ (by omega)] at hbit
  omega

theorem solidityBytesHeaderWord_eq_len_mul_two_add_one {len : U256} {n : Nat}
    (hsize : n = len.toNat) (hlong : ¬ len.toNat < 32) (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    solidityBytesHeaderWord n = len * 2 + 1 := by
  subst n
  unfold ABI.solcMaxU64 at hlenMax
  rw [solidityBytesHeaderWord, ite_eq_right hlong]
  apply BitVec.eq_of_toNat_eq
  rw [ulit_toNat' _ (by omega), BitVec.toNat_add, mul2_toNat' (by omega), uInt256One_toNat]
  omega
where
  mul2_toNat' {r : U256} (h : r.toNat * 2 < 2 ^ 256) : (r * 2).toNat = r.toNat * 2 := by
    rw [mul2_toNat (by omega), Nat.mul_comm]

/-! ## AND/OR/ADD/SUB with zero -/

theorem uint256_land_zero_left (x : U256) : bitwiseAnd 0 x = 0 := u256_land_zero_left x

theorem uint256_land_zero_right (x : U256) : bitwiseAnd x 0 = 0 := u256_land_zero_right x

theorem uint256_lor_zero_left (x : U256) : bitwiseOr 0 x = x := by simp [bitwiseOr]

theorem uint256_lor_zero_right (x : U256) : bitwiseOr x 0 = x := u256_lor_zero x

theorem uint256_add_zero_right (x : U256) : x + 0 = x := by simp

theorem uint256_sub_zero_right (x : U256) : x - 0 = x := by simp

theorem nat_ceil32_le_ceil32 {a b : Nat} (h : a ≤ b) :
    (a + 31) / 32 ≤ (b + 31) / 32 :=
  Nat.div_le_div_right (Nat.add_le_add_right h 31)

theorem nat_ceil32_eq_div_of_mod_zero {n : Nat} (hmod : n % 32 = 0) :
    (n + 31) / 32 = n / 32 := by
  have hdiv := Nat.div_add_mod n 32
  omega

theorem u256_div_add31_toNat_of_lt_sign {x : U256} (hx : x.toNat < 2 ^ 255) :
    (div (x + 31) 32).toNat = (x.toNat + 31) / 32 := by
  rw [udiv_toNat, BitVec.toNat_add_of_lt (by rw [show (31 : U256).toNat = 31 from rfl]; omega),
    u256_32_toNat]
  rfl

theorem u256_div_add31_toNat_of_u64 {x : U256} (hx : x.toNat ≤ ABI.solcMaxU64) :
    (div (x + 31) 32).toNat = (x.toNat + 31) / 32 :=
  u256_div_add31_toNat_of_lt_sign (by unfold ABI.solcMaxU64 at hx; omega)

/-! ## Strided addresses -/

theorem u256_32_add_ofNat (n : Nat) :
    (32 : U256) + BitVec.ofNat 256 n = BitVec.ofNat 256 (n + 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, u256_32_toNat]
  omega

theorem u256_base_one_add_ofNat (base : U256) (i : Nat) :
    (1 : U256) + (base + BitVec.ofNat 256 i) = base + BitVec.ofNat 256 (i + 1) :=
  clearCursor_succ base i

theorem u256_add_left_cancel (a b c : U256) (h : a + b = a + c) : b = c :=
  by simpa using congrArg (· - a) h

theorem u256_base_ofNat_ne_of_ne {base : U256} {i j : Nat}
    (hi : i < 2 ^ 256) (hj : j < 2 ^ 256) (hne : i ≠ j) :
    base + BitVec.ofNat 256 i ≠ base + BitVec.ofNat 256 j := by
  intro h
  have hnat := congrArg BitVec.toNat (u256_add_left_cancel base _ _ h)
  rw [ulit_toNat' i hi, ulit_toNat' j hj] at hnat
  exact hne hnat

theorem u256_stride32_succ_ofNat (i : Nat) :
    (32 : U256) + BitVec.ofNat 256 (32 * (i + 1)) = BitVec.ofNat 256 (32 * (i + 2)) := by
  rw [u256_32_add_ofNat]
  exact congrArg (BitVec.ofNat 256) (by omega)

theorem longDataWordsLoopReadAddr_tail_toNat {len : U256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) (_hmod : len.toNat % 32 ≠ 0) :
    ((128 : U256) + BitVec.ofNat 256 (32 * (len.toNat / 32 + 1))).toNat =
      160 + 32 * (len.toNat / 32) := by
  unfold ABI.solcMaxU64 at hlenMax
  have hdiv := Nat.div_add_mod len.toNat 32
  rw [BitVec.toNat_add, ulit_toNat' _ (by omega), u256_128_toNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Long `bytes` data loops -/

theorem u256_lnot_31_toNat : (bitwiseNot (31 : U256)).toNat = 2 ^ 256 - 2 ^ 5 := lnot31_toNat

theorem nat_land_31_eq_mod_32 (n : Nat) : Nat.land n 31 = n % 32 :=
  nat_land_mask_eq_mod n 5

theorem u256_land_31_toNat (len : U256) : (bitwiseAnd len 31).toNat = len.toNat % 32 := by
  rw [uland_toNat, show (31 : U256).toNat = 31 from rfl]
  exact nat_land_31_eq_mod_32 _

theorem nat_land_high_mask5_eq_div_mul {n : Nat} (hn : n < 2 ^ 256) :
    Nat.land n (2 ^ 256 - 2 ^ 5) = (n / 32) * 32 :=
  natLandClearLow n 5 (by norm_num) hn

theorem longDataCutoff_toNat (len : U256) :
    (bitwiseAnd len (bitwiseNot 31)).toNat = (len.toNat / 32) * 32 := by
  rw [uland_toNat, u256_lnot_31_toNat]
  exact nat_land_high_mask5_eq_div_mul len.isLt

theorem longDataNoTail (len : U256) (hmod : len.toNat % 32 = 0) :
    lessThan (bitwiseAnd len (bitwiseNot 31)) len = 0 := by
  apply ult_zero
  rw [longDataCutoff_toNat]
  have hdiv := Nat.div_add_mod len.toNat 32
  omega

theorem longDataTail (len : U256) (hmod : len.toNat % 32 ≠ 0) :
    isZero (lessThan (bitwiseAnd len (bitwiseNot 31)) len) = 0 := by
  rw [ult_one (by rw [longDataCutoff_toNat]; have := Nat.div_add_mod len.toNat 32; omega)]
  decide

/-! ## Address-word masks over `Nat` -/

theorem divPow224_testBit (n i : Nat) (h224 : 224 ≤ i) :
    (n / 2 ^ 224).testBit (i - 224) = n.testBit i :=
  divPow_testBit n 224 i h224

theorem natLandClearLow224 (n : Nat) (hn : n < 2 ^ 256) :
    Nat.land n ((2 : Nat) ^ 256 - 2 ^ 224) = (n / 2 ^ 224) * 2 ^ 224 :=
  natLandClearLow n 224 (by norm_num) hn

set_option maxHeartbeats 1000000 in
theorem natLandClearMiddle112_224 (n : Nat) (hn : n < 2 ^ 256) :
    Nat.land n ((2 ^ 112 - 1) + (2 ^ 32 - 1) * 2 ^ 224) =
      n % 2 ^ 112 + (n / 2 ^ 224) * 2 ^ 224 := by
  have hlowLt : n % 2 ^ 112 < 2 ^ 224 := by
    exact lt_trans (Nat.mod_lt _ (by positivity : 0 < (2 : Nat) ^ 112)) (by norm_num)
  have hmaskLowLt : 2 ^ 112 - 1 < 2 ^ 224 := by norm_num
  have hmaskEq :
      Nat.lor (2 ^ 112 - 1) ((2 ^ 32 - 1) * 2 ^ 224) =
        (2 ^ 112 - 1) + (2 ^ 32 - 1) * 2 ^ 224 := by
    rw [nat_lor_shift_add (2 ^ 112 - 1) (2 ^ 32 - 1) 224 hmaskLowLt]
  have hrhsEq :
      Nat.lor (n % 2 ^ 112) ((n / 2 ^ 224) * 2 ^ 224) =
        n % 2 ^ 112 + (n / 2 ^ 224) * 2 ^ 224 := by
    rw [nat_lor_shift_add (n % 2 ^ 112) (n / 2 ^ 224) 224 hlowLt]
  rw [← hmaskEq, ← hrhsEq]
  apply Nat.eq_of_testBit_eq
  intro i
  change (n &&& ((2 ^ 112 - 1) ||| ((2 ^ 32 - 1) * 2 ^ 224))).testBit i =
    ((n % 2 ^ 112) ||| (n / 2 ^ 224 * 2 ^ 224)).testBit i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  rw [show (2 ^ 32 - 1) * 2 ^ 224 = (2 ^ 32 - 1) <<< 224 by
    rw [Nat.shiftLeft_eq]]
  rw [show n / 2 ^ 224 * 2 ^ 224 = (n / 2 ^ 224) <<< 224 by
    rw [Nat.shiftLeft_eq]]
  rw [testBit_shiftLeft, testBit_shiftLeft]
  by_cases hi112 : i < 112
  · have hi224 : i < 224 := by omega
    simp [hi112, hi224]
  · by_cases hi224 : i < 224
    · simp [hi112, hi224]
    · have h224le : 224 ≤ i := Nat.le_of_not_gt hi224
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hi256 : i < 256
      · have hsub32 : i - 224 < 32 := by omega
        rw [show decide (i - 224 < 32) = true by simp [hsub32]]
        rw [divPow_testBit n 224 i h224le]
        simp [hi112, hi224]
      · have hsub32 : ¬ (i - 224 < 32) := by omega
        rw [show decide (i - 224 < 32) = false by simp [hsub32]]
        have hnfalse : n.testBit i = false := by
          have hpow : n < 2 ^ i :=
            lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact Nat.testBit_lt_two_pow hpow
        rw [divPow_testBit n 224 i h224le, hnfalse]
        simp [hi112, hi224]

/-! ## Addresses: zero tests -/

theorem accountAddress_ofNat_zero_iff {w : U256} (hcanon : w.toNat < 2 ^ 160) :
    toAddressMasked w = toAddressMasked 0 ↔ w = 0 := by
  rw [toAddressMasked_eq_zero_iff, solcAddrMask_clean hcanon]

theorem maskedWord_ne_zero_of_canonical_ne_zero {w : U256}
    (hcanon : w.toNat < 2 ^ 160) (hnz : w ≠ 0) :
    bitwiseAnd solcAddrMask w ≠ 0 := by
  rw [solcAddrMask_clean_left hcanon]; exact hnz

theorem maskedWord_eq_zero_of_zero {w : U256} (hzero : w = 0) :
    bitwiseAnd solcAddrMask w = 0 := by
  rw [hzero]; exact u256_land_zero_right _

theorem accountAddress_ofNat_eq_zero_of_land_solcAddrMask_eq_zero {n : Nat}
    (hmask : bitwiseAnd (BitVec.ofNat 256 n) solcAddrMask = 0) :
    toAddressMasked (BitVec.ofNat 256 n) = toAddressMasked 0 :=
  (toAddressMasked_eq_zero_iff _).mpr hmask

theorem accountAddress_ofNat_ne_zero_of_land_solcAddrMask_ne_zero {n : Nat}
    (hmask : bitwiseAnd (BitVec.ofNat 256 n) solcAddrMask ≠ 0) :
    toAddressMasked (BitVec.ofNat 256 n) ≠ toAddressMasked 0 :=
  fun h => hmask ((toAddressMasked_eq_zero_iff _).mp h)

/-! ## Boolean cleanup -/

theorem boolCanonJump {word : U256} (hbool : word = 0 ∨ word = 1) :
    equal word (isZero (isZero word)) ≠ 0 := by
  rcases hbool with rfl | rfl <;> decide

theorem boolNoncanonJump {word : U256} (hnz : word ≠ 0) (hno : word ≠ 1) :
    equal word (isZero (isZero word)) = 0 := by
  rw [isZero_eq_zero_of_ne hnz, isZero_zero]
  exact uInt256_eq_zero_of_ne (fun h => hno (uInt256_eq_one_eq h))

/-! ## Calldata size guards -/

theorem decodeLenCheckOk_4_32_lt {sz : Nat} (hsz36 : 36 ≤ sz) (hsize : sz < 2 ^ 256) :
    lessThan (BitVec.ofNat 256 sz - 4) 32 = 0 :=
  solcDecodeLenCheckOkUnsigned (head := 4) (need := 32) (by simpa using hsz36) hsize

theorem decodeLenCheckOk_4_64_lt {sz : Nat} (hsz68 : 68 ≤ sz) (hsize : sz < 2 ^ 256) :
    lessThan (BitVec.ofNat 256 sz - 4) 64 = 0 :=
  solcDecodeLenCheckOkUnsigned (head := 4) (need := 64) (by simpa using hsz68) hsize

theorem decodeLenCheckOk_4_96_lt {sz : Nat} (hsz100 : 100 ≤ sz) (hsize : sz < 2 ^ 256) :
    lessThan (BitVec.ofNat 256 sz - 4) 96 = 0 :=
  solcDecodeLenCheckOkUnsigned (head := 4) (need := 96) (by simpa using hsz100) hsize

theorem calldataSizeGuardOk {n m : Nat} (hm : m ≤ n) (hsize : n < 2 ^ 256) :
    lessThan (BitVec.ofNat 256 n) (BitVec.ofNat 256 m) = 0 :=
  ult_zero (by rw [ulit_toNat' n hsize, ulit_toNat' m (by omega)]; exact hm)

theorem calldataSizeGuardShort {n m : Nat} (hsize : n < 2 ^ 256) (hmlt : m < 2 ^ 256)
    (hshort : n < m) :
    lessThan (BitVec.ofNat 256 n) (BitVec.ofNat 256 m) = 1 :=
  ult_one (by rw [ulit_toNat' n hsize, ulit_toNat' m hmlt]; exact hshort)

theorem calldataSizeGuard68 {n : Nat} (hsz68 : 68 ≤ n) (hsize : n < 2 ^ 256) :
    lessThan (BitVec.ofNat 256 n) 68 = 0 :=
  calldataSizeGuardOk (m := 68) hsz68 hsize

theorem calldataSizeGuard68_short {n : Nat} (hsize : n < 2 ^ 256) (hshort : n < 68) :
    lessThan (BitVec.ofNat 256 n) 68 = 1 :=
  calldataSizeGuardShort (m := 68) hsize (by norm_num) hshort

/-! ## Integer bounds and loops -/

theorem wordOfInt_toNat_lt_of_int_lt (rootK rootKLast : Int)
    (hroot : rootK > rootKLast) (hrootKSize : rootK.toNat < 2 ^ 256)
    (hrootKLastNonneg : 0 ≤ rootKLast) :
    (BitVec.ofNat 256 rootKLast.toNat).toNat < (BitVec.ofNat 256 rootK.toNat).toNat := by
  rw [ulit_toNat' _ (by omega), ulit_toNat' _ hrootKSize]
  omega

theorem wordOfInt_toNat_le_of_int_not_gt (rootK rootKLast : Int)
    (hroot : ¬ rootK > rootKLast) (hrootKSize : rootK.toNat < 2 ^ 256)
    (hrootKLastSize : rootKLast.toNat < 2 ^ 256) :
    (BitVec.ofNat 256 rootK.toNat).toNat ≤ (BitVec.ofNat 256 rootKLast.toNat).toNat := by
  rw [ulit_toNat' _ hrootKSize, ulit_toNat' _ hrootKLastSize]
  omega

theorem sqrtLoop_step_add_le_y_of_bounds (y x : Nat)
    (hy : 3 < y) (hxLow : 2 ≤ x) (hxHigh : x ≤ y / 2 + 1) :
    y / x + x ≤ y := by
  by_cases hx2 : x = 2
  · subst x
    omega
  · have hx3 : 3 ≤ x := by omega
    have hdiv3 : y / x ≤ y / 3 := Nat.div_le_div_left (a := y) hx3 (by norm_num)
    omega

theorem sqrtLoop_step_next_low_of_bounds (y x : Nat)
    (hy : 3 < y) (hxLow : 2 ≤ x) (hxHigh : x ≤ y / 2 + 1) :
    2 ≤ (y / x + x) / 2 := by
  by_cases hx2 : x = 2
  · subst x
    omega
  · have hxLeY : x ≤ y := by omega
    have hdivPos : 0 < y / x := Nat.div_pos hxLeY (by omega)
    omega

theorem sqrtLoop_step_next_high_of_bounds (y x : Nat)
    (hy : 3 < y) (hxLow : 2 ≤ x) (hxHigh : x ≤ y / 2 + 1) :
    (y / x + x) / 2 ≤ y / 2 + 1 := by
  have hsum := sqrtLoop_step_add_le_y_of_bounds y x hy hxLow hxHigh
  have hdiv : (y / x + x) / 2 ≤ y / 2 := Nat.div_le_div_right hsum
  omega

theorem intOfNat_toNat_ne_zero_of_u256_ne_zero (w : U256) (h : w ≠ 0) :
    Int.ofNat w.toNat ≠ 0 := by
  intro hzero
  exact h (uint256_toNat_eq_zero (Int.ofNat_eq_zero.mp hzero))

theorem uint256_mul_div_eq_zero_of_overflow {a b : U256} (hover : 2 ^ 256 ≤ a.toNat * b.toNat) :
    equal (div (a * b) b) a = 0 :=
  uInt256_eq_zero_of_ne (fun h => u256_mul_div_right_overflow_ne a b hover (uInt256_eq_one_eq h))

theorem nat_sub_mul_mod {r a M : Nat} (hr0 : 0 < r) (ha0 : 0 < a) (hprod : r * a < M) :
    (M - r) * a % M = M - r * a := by
  have hrleM : r ≤ M := by nlinarith
  have hmod : (M - r) * a = (a - 1) * M + (M - r * a) := by
    apply Nat.cast_injective (R := Int)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    rw [Nat.cast_sub hrleM, Nat.cast_sub (by omega : 1 ≤ a),
      Nat.cast_sub (le_of_lt hprod)]
    rw [Nat.cast_mul]
    ring
  rw [hmod, Nat.add_mod, Nat.mul_mod_left]
  simp [Nat.mod_eq_of_lt (by
    have hp : 0 < r * a := Nat.mul_pos hr0 ha0
    omega : M - r * a < M)]

/-! ## Shifts by 160 and by 1 -/

theorem u256_shiftRight160_zero_of_lt (w : U256) (h : w.toNat < 2 ^ 160) :
    bitwiseShr 160 w = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold bitwiseShr
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (160 : U256).toNat = 160 from rfl,
    Nat.shiftRight_eq_div_pow, u256_zero_toNat]
  exact Nat.div_eq_of_lt h

theorem u256_lt_addressModulus_of_shiftRight160_zero (w : U256) (h : bitwiseShr 160 w = 0) :
    w.toNat < 2 ^ 160 := by
  have hn := congrArg BitVec.toNat h
  unfold bitwiseShr at hn
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (160 : U256).toNat = 160 from rfl,
    Nat.shiftRight_eq_div_pow, u256_zero_toNat] at hn
  by_contra hnot
  have hpos : 0 < w.toNat / 2 ^ 160 := Nat.div_pos (by omega) (by positivity)
  omega

theorem shiftLeft1_ofNat_eq {n : Nat} (h : 2 * n < 2 ^ 256) :
    bitwiseShl 1 (BitVec.ofNat 256 n) = BitVec.ofNat 256 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold bitwiseShl
  rw [ite_eq_left (by decide), BitVec.toNat_shiftLeft, show (1 : U256).toNat = 1 from rfl,
    Nat.shiftLeft_eq, ulit_toNat' n (by omega), ulit_toNat' _ h]
  omega

end Reasoning.Theory
