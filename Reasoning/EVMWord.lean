import EVM.Types
import EthLib.Execution.Evm.Instructions.Arithmetic
import EthLib.Execution.Proofs.Evm.Instructions.Comparison
import EthLib.Execution.Evm.Instructions.Bitwise
import EthLib.Base.Proofs.Address
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# EVMWord — arithmetic facts for EVM 256-bit stack words

The EVM executes arithmetic and comparisons on 256-bit stack words, even when the Solidity source
type is narrower.  This file collects the facts about EthLib's words (`U256 = BitVec 256`) and the
word functions of its instructions (`add`, `lessThan`, `bitwiseAnd`, …) that bytecode traces use:
no-wrap `toNat` lemmas, unsigned and signed comparisons against literals, masks, and the bitwise
word-rounding behind solc's memory allocation.

Facts that Lean's `BitVec` library already states are not repeated: `BitVec.eq_of_toNat_eq`,
`BitVec.toNat_add`, `BitVec.toNat_add_of_lt`, `BitVec.toNat_sub_of_le`, `BitVec.toNat_mul`,
`BitVec.toNat_mul_of_lt`, `BitVec.toNat_and`, `BitVec.toNat_or`, `BitVec.toNat_not`,
`BitVec.add_comm`, `BitVec.add_assoc`, `BitVec.and_comm`, `BitVec.or_comm`, `BitVec.mul_comm`,
`BitVec.sub_self`, `BitVec.toNat_ofNat`.
-/

open EthLib.Base EthLib.Execution.Evm

namespace Reasoning.Theory

/-! ## Literals and no-wrap arithmetic -/

/-- A word built from a number below `2 ^ 256` gives that number back. -/
theorem ulit_toNat' (c : Nat) (h : c < 2 ^ 256) : (BitVec.ofNat 256 c).toNat = c := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- Any `n < 2^255` fits in an EVM word. -/
theorem lt_size_of_lt_sign {n : Nat} (h : n < 2 ^ 255) : n < 2 ^ 256 := by omega

theorem lt_size_of_lt256 {m : Nat} (h : m < 256) : m < 2 ^ 256 := by
  have : m < 2 ^ m := Nat.lt_two_pow_self
  have : 2 ^ m < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) h
  omega

theorem pow_lt_size {m : Nat} (h : m < 256) : (2 : Nat) ^ m < 2 ^ 256 :=
  Nat.pow_lt_pow_right (by decide) h

theorem ofNat_pow_toNat {m : Nat} (h : m < 256) : (BitVec.ofNat 256 (2 ^ m)).toNat = 2 ^ m :=
  ulit_toNat' _ (pow_lt_size h)

/-- The 32 bytes of a word, as a list. -/
theorem length_toBytesBE (w : U256) : (U256.toBeBytes w).toList.length = 32 := by simp

theorem u256_ofNat_toNat (a : U256) : BitVec.ofNat 256 a.toNat = a := by simp

/-- A word whose number is 0 is the zero word.  (Used to discharge `callvalue = 0` tests.) -/
theorem uint256_toNat_eq_zero {a : U256} (h : a.toNat = 0) : a = 0 :=
  BitVec.eq_of_toNat_eq (by simp [h])

theorem umin_ofNat_right_toNat_of_ge {c n : Nat}
    (hc : c < 2 ^ 256) (hlo : c ≤ n) (hhi : n < 2 ^ 256) :
    (min (BitVec.ofNat 256 c) (BitVec.ofNat 256 n)).toNat = c := by
  have : BitVec.ofNat 256 c ≤ BitVec.ofNat 256 n := by
    rw [BitVec.le_def, ulit_toNat' _ hc, ulit_toNat' _ hhi]; exact hlo
  simp only [BitVec.min_def]; rw [ite_eq_left this, ulit_toNat' _ hc]

theorem umin_ofNat_right_toNat_of_lt {c n : Nat}
    (hc : c < 2 ^ 256) (hn : n < c) (hhi : n < 2 ^ 256) :
    (min (BitVec.ofNat 256 c) (BitVec.ofNat 256 n)).toNat = n := by
  have : BitVec.ofNat 256 n ≤ BitVec.ofNat 256 c := by
    rw [BitVec.le_def, ulit_toNat' _ hc, ulit_toNat' _ hhi]; omega
  simp only [BitVec.min_def]
  rw [ite_eq_right (by rw [BitVec.le_def, ulit_toNat' _ hc, ulit_toNat' _ hhi]; omega),
    ulit_toNat' _ hhi]

theorem uadd_word_ofNat_toNat (word : U256) (n : Nat) (hfit : word.toNat + n < 2 ^ 256) :
    (word + BitVec.ofNat 256 n).toNat = word.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 256)]
  exact Nat.mod_eq_of_lt hfit

theorem uadd_ofNat_toNat {a b : Nat} (ha : a < 2 ^ 256) (hab : a + b < 2 ^ 256) :
    (BitVec.ofNat 256 a + BitVec.ofNat 256 b).toNat = a + b := by
  rw [uadd_word_ofNat_toNat _ _ (by rw [ulit_toNat' _ ha]; exact hab), ulit_toNat' _ ha]

theorem uadd3_ofNat_toNat {a b c : Nat}
    (ha : a < 2 ^ 256) (hab : a + b < 2 ^ 256) (habc : a + b + c < 2 ^ 256) :
    ((BitVec.ofNat 256 a + BitVec.ofNat 256 b) + BitVec.ofNat 256 c).toNat = a + b + c := by
  rw [uadd_word_ofNat_toNat _ _ (by rw [uadd_ofNat_toNat ha hab]; exact habc),
    uadd_ofNat_toNat ha hab]

theorem add1_toNat {i : U256} (h : i.toNat + 1 < 2 ^ 256) : (i + 1).toNat = i.toNat + 1 :=
  uadd_word_ofNat_toNat i 1 h

theorem uadd_lit32_toNat (a : U256) (h : a.toNat + 32 < 2 ^ 256) :
    ((32 : U256) + a).toNat = a.toNat + 32 := by
  rw [BitVec.add_comm]; exact uadd_word_ofNat_toNat a 32 h

theorem uadd_word_lit32_toNat (a : U256) (h : a.toNat + 32 < 2 ^ 256) :
    (a + (32 : U256)).toNat = a.toNat + 32 :=
  uadd_word_ofNat_toNat a 32 h

theorem setAddZero_toNat (w : U256) : (w + 0).toNat = w.toNat := by simp

theorem u256_one_add_ofNat (i : Nat) :
    (1 : U256) + BitVec.ofNat 256 i = BitVec.ofNat 256 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (1 : U256).toNat = 1 from rfl]
  omega


theorem u256_ofNat_toNat_add_eq_add_of_lt (a b : U256)
    (hfit : a.toNat + b.toNat < 2 ^ 256) :
    BitVec.ofNat 256 (a.toNat + b.toNat) = a + b := by
  apply BitVec.eq_of_toNat_eq
  rw [ulit_toNat' _ hfit, BitVec.toNat_add_of_lt hfit]

theorem u256_sub_eq_zero_iff_eq {a b : U256} : a - b = 0 ↔ a = b := by
  constructor
  · intro h; have := congrArg (· + b) h; simpa [BitVec.sub_add_cancel] using this
  · intro h; simp [h]

/-- SUB without underflow is the difference of the numbers. -/
theorem usub_toNat {a b : U256} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

/-- SUB with underflow wraps around `2 ^ 256`. -/
theorem usub_toNat_underflow {a b : U256} (h : a.toNat < b.toNat) :
    (a - b).toNat = 2 ^ 256 + a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have := b.isLt
  rw [show 2 ^ 256 - b.toNat + a.toNat = (2 ^ 256 + a.toNat - b.toNat) by omega]
  exact Nat.mod_eq_of_lt (by omega)

theorem u256_sub_ne_zero_of_ne {a b : U256} (h : a ≠ b) : a - b ≠ 0 := by
  intro h'; exact h (u256_sub_eq_zero_iff_eq.mp h')

theorem u256_zero_sub_ne_zero {w : U256} (h : w ≠ 0) : 0 - w ≠ 0 :=
  u256_sub_ne_zero_of_ne (Ne.symm h)


theorem usub_ofNat_word_toNat {n : Nat} {c : U256} (hc : c.toNat ≤ n) (hn : n < 2 ^ 256) :
    (BitVec.ofNat 256 n - c).toNat = n - c.toNat := by
  rw [usub_toNat (by rw [ulit_toNat' _ hn]; exact hc), ulit_toNat' _ hn]

theorem usub_ofNat_lit_toNat {n c : Nat} (hc : c ≤ n) (hn : n < 2 ^ 256) :
    (BitVec.ofNat 256 n - BitVec.ofNat 256 c).toNat = n - c := by
  rw [usub_ofNat_word_toNat (by rw [ulit_toNat' _ (by omega)]; exact hc) hn,
    ulit_toNat' _ (by omega)]

theorem uadd_word_usub_ofNat_word {n : Nat} {c : U256} :
    c + (BitVec.ofNat 256 n - c) = BitVec.ofNat 256 n := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem uadd_lit_usub_ofNat_lit {n c : Nat} :
    BitVec.ofNat 256 c + (BitVec.ofNat 256 n - BitVec.ofNat 256 c) = BitVec.ofNat 256 n := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem usub_uadd_lit_cancel_mod {base n : Nat} :
    (BitVec.ofNat 256 base + BitVec.ofNat 256 n) - BitVec.ofNat 256 base = BitVec.ofNat 256 n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem umul_toNat (a b : U256) (h : a.toNat * b.toNat < 2 ^ 256) :
    (a * b).toNat = a.toNat * b.toNat := BitVec.toNat_mul_of_lt h

theorem mul2_toNat {r : U256} (h : 2 * r.toNat < 2 ^ 256) : (r * 2).toNat = 2 * r.toNat := by
  rw [umul_toNat _ _ (by simp; omega)]; simp; omega

theorem u256_mul_two_ofNat (a : U256) : a * 2 = BitVec.ofNat 256 (a.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

/-! ## The word functions of the instructions -/

/-- ADD, SUB and MUL are the ring operations of `BitVec 256`; simp rewrites the steppers' word
    functions to them so the `BitVec` arithmetic facts apply. -/
@[simp] theorem add_eq_add (a b : U256) : add a b = a + b := rfl
@[simp] theorem sub_eq_sub (a b : U256) : sub a b = a - b := rfl
@[simp] theorem mul_eq_mul (a b : U256) : mul a b = a * b := rfl

/-- DIV is the quotient of the numbers, and 0 for a divisor of 0. -/
theorem udiv_toNat (a b : U256) : (div a b).toNat = a.toNat / b.toNat := by
  unfold div
  split
  · rename_i h; simp [h]
  · rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)

theorem u256_mul_div_right_eq_of_noOverflow (x y : U256) (hy : y ≠ 0)
    (h : x.toNat * y.toNat < 2 ^ 256) : div (x * y) y = x := by
  apply BitVec.eq_of_toNat_eq
  have hy' : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h0 | h0
    · exact absurd (uint256_toNat_eq_zero h0) hy
    · exact h0
  rw [udiv_toNat, umul_toNat _ _ h, Nat.mul_div_cancel _ hy']

theorem checkedMul_div_eq {a b : U256} (ha : a ≠ 0) (hb : b.toNat * a.toNat < 2 ^ 256) :
    div (b * a) a = b :=
  u256_mul_div_right_eq_of_noOverflow b a ha hb

theorem u256_mul_div_right_overflow_ne (x y : U256) (hover : 2 ^ 256 ≤ x.toNat * y.toNat) :
    div (x * y) y ≠ x := by
  intro hEq
  have hnat := congrArg BitVec.toNat hEq
  rw [udiv_toNat, BitVec.toNat_mul] at hnat
  have hlt : x.toNat * y.toNat % 2 ^ 256 < x.toNat * y.toNat :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hover
  have hle0 := Nat.mul_div_le (x.toNat * y.toNat % 2 ^ 256) y.toNat
  rw [hnat] at hle0
  have : x.toNat * y.toNat ≤ x.toNat * y.toNat % 2 ^ 256 := by
    simpa [Nat.mul_comm] using hle0
  omega

theorem u256_mul_div_overflow_ne (x y : U256) (hover : 2 ^ 256 ≤ x.toNat * y.toNat) :
    div (y * x) y ≠ x := by
  rw [BitVec.mul_comm]; exact u256_mul_div_right_overflow_ne x y hover

theorem u256_mul_zero (x : U256) : x * 0 = 0 := by simp

/-- `~x` as a number: `2^256 - 1 - x`. -/
theorem lnot_toNat_gen (x : U256) : (bitwiseNot x).toNat = 2 ^ 256 - 1 - x.toNat := by
  simp [bitwiseNot, BitVec.toNat_not]

theorem lnot31_toNat : (bitwiseNot (31 : U256)).toNat = 2 ^ 256 - 32 := by
  rw [lnot_toNat_gen]; rfl

/-- EXP of 256 to a byte count below 32 is `256 ^ e`. -/
theorem exp256_toNat (e : Nat) (he : e ≤ 31) :
    (exp (256 : U256) (BitVec.ofNat 256 e)).toNat = 256 ^ e := by
  interval_cases e <;> decide +kernel

/-- SHL by 5 of a count below `2 ^ 251` is multiplication by 32. -/
theorem ushl5_ofNat_toNat (n : Nat) (hn : n < 2 ^ 251) :
    (bitwiseShl (5 : U256) (BitVec.ofNat 256 n)).toNat = 32 * n := by
  simp only [bitwiseShl, show (5 : U256).toNat = 5 from rfl, show (5 : Nat) < 256 from by decide,
    ite_true, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem shiftLeft5_ofNat_eq {n : Nat} (h : 32 * n < 2 ^ 256) :
    bitwiseShl (5 : U256) (BitVec.ofNat 256 n) = BitVec.ofNat 256 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bitwiseShl, show (5 : U256).toNat = 5 from rfl, show (5 : Nat) < 256 from by decide,
    ite_true, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 256), Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Unsigned comparisons -/

theorem ult_one {a b : U256} (h : a.toNat < b.toNat) : lessThan a b = 1 := by
  simp [lessThan, h]

theorem ult_zero {a b : U256} (h : b.toNat ≤ a.toNat) : lessThan a b = 0 := by
  simp [lessThan, Nat.not_lt.mpr h]

theorem ugt_one {a b : U256} (h : b.toNat < a.toNat) : greaterThan a b = 1 := by
  simp [greaterThan, h]

theorem ugt_zero {a b : U256} (h : a.toNat ≤ b.toNat) : greaterThan a b = 0 := by
  simp [greaterThan, Nat.not_lt.mpr h]

/-- GT is boolean-valued, so if it is not `1` then it is `0`. -/
theorem ugt_eq_zero_of_ne_one {a b : U256} (h : ¬ greaterThan a b = 1) : greaterThan a b = 0 := by
  unfold greaterThan at *; split <;> simp_all

/-! ## Signed comparisons against literals -/

private theorem toSigned_of_lt {a : U256} (h : a.toNat < 2 ^ 255) : U256.toSigned a = a.toNat := by
  unfold U256.toSigned; rw [ite_eq_left h]

private theorem toSigned_of_ge {a : U256} (h : 2 ^ 255 ≤ a.toNat) :
    U256.toSigned a = (a.toNat : Int) - 2 ^ 256 := by
  unfold U256.toSigned; rw [ite_eq_right (by omega)]

theorem uslt_eq_zero_of_ne_one {a b : U256} (h : ¬ signedLessThan a b = 1) :
    signedLessThan a b = 0 := by
  unfold signedLessThan at *; split <;> simp_all

theorem slt_zero_low_high {a b : U256} (ha : a.toNat < 2 ^ 255) (hb : 2 ^ 255 ≤ b.toNat) :
    signedLessThan a b = 0 := by
  have := b.isLt
  simp only [signedLessThan, toSigned_of_lt ha, toSigned_of_ge hb]
  rw [ite_eq_right (by omega)]

theorem slt_lit_zero {a : U256} {m : Nat} (hm : m < 2 ^ 255) (hlo : m ≤ a.toNat)
    (hhi : a.toNat < 2 ^ 255) : signedLessThan a (BitVec.ofNat 256 m) = 0 := by
  have hm' : (BitVec.ofNat 256 m).toNat < 2 ^ 255 := by rw [ulit_toNat' _ (by omega)]; exact hm
  simp only [signedLessThan, toSigned_of_lt hhi, toSigned_of_lt hm', ulit_toNat' _ (by omega : m < 2 ^ 256)]
  rw [ite_eq_right (by omega)]

theorem slt_lit_one_low {a : U256} {m : Nat} (hm : m < 2 ^ 255) (hlo : a.toNat < m) :
    signedLessThan a (BitVec.ofNat 256 m) = 1 := by
  have hm' : (BitVec.ofNat 256 m).toNat < 2 ^ 255 := by rw [ulit_toNat' _ (by omega)]; exact hm
  simp only [signedLessThan, toSigned_of_lt (by omega : a.toNat < 2 ^ 255), toSigned_of_lt hm',
    ulit_toNat' _ (by omega : m < 2 ^ 256)]
  rw [ite_eq_left (by omega)]

theorem slt_lit_one_high {a : U256} {m : Nat} (hm : m < 2 ^ 255) (hhi : 2 ^ 255 ≤ a.toNat) :
    signedLessThan a (BitVec.ofNat 256 m) = 1 := by
  have := a.isLt
  have hm' : (BitVec.ofNat 256 m).toNat < 2 ^ 255 := by rw [ulit_toNat' _ (by omega)]; exact hm
  simp only [signedLessThan, toSigned_of_ge hhi, toSigned_of_lt hm']
  rw [ite_eq_left (by omega)]

theorem sgt_lit_one {a : U256} {m : Nat} (hm : m < 2 ^ 255) (hlo : m < a.toNat)
    (hhi : a.toNat < 2 ^ 255) : signedGreaterThan a (BitVec.ofNat 256 m) = 1 := by
  have hm' : (BitVec.ofNat 256 m).toNat < 2 ^ 255 := by rw [ulit_toNat' _ (by omega)]; exact hm
  simp only [signedGreaterThan, toSigned_of_lt hhi, toSigned_of_lt hm',
    ulit_toNat' _ (by omega : m < 2 ^ 256)]
  rw [ite_eq_left (by omega)]

theorem slt_ofNat_lit_zero {n m : Nat} (hm : m < 2 ^ 255) (hlo : m ≤ n) (hhi : n < 2 ^ 255) :
    signedLessThan (BitVec.ofNat 256 n) (BitVec.ofNat 256 m) = 0 :=
  slt_lit_zero hm (by rw [ulit_toNat' _ (by omega)]; exact hlo)
    (by rw [ulit_toNat' _ (by omega)]; exact hhi)

theorem slt_ofNat_lit_one_low {n m : Nat} (hm : m < 2 ^ 255) (hlo : n < m) :
    signedLessThan (BitVec.ofNat 256 n) (BitVec.ofNat 256 m) = 1 :=
  slt_lit_one_low hm (by rw [ulit_toNat' _ (by omega)]; exact hlo)

/-! ## Word equality -/

theorem isZero_eq_zero_of_ne {x : U256} (h : x ≠ 0) : isZero x = 0 := by
  unfold isZero; exact if_neg h

theorem isZero_zero : isZero (0 : U256) = 1 := by simp [isZero]

/-- EQ of a word with itself is `1`. -/
theorem uInt256_eq_self (a : U256) : equal a a = 1 := by simp [equal]

theorem uInt256_eq_zero_of_ne {a b : U256} (h : ¬ equal a b = 1) : equal a b = 0 := by
  unfold equal at *; split <;> simp_all

theorem uInt256_eq_one_eq {a b : U256} (h : equal a b = 1) : a = b :=
  (equal_eq_one_iff a b).mp h

theorem uInt256_eq_comm (a b : U256) : equal a b = equal b a := by
  unfold equal; by_cases h : a = b <;> simp [h, eq_comm]

/-! ## Natural-number bitwise facts -/

theorem nat_land_comm (a b : ℕ) : Nat.land a b = Nat.land b a := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (a &&& b).testBit i = (b &&& a).testBit i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

theorem nat_land_le_right (a b : ℕ) : Nat.land a b ≤ b := by
  refine Nat.le_of_testBit fun i hi => ?_
  change (a &&& b).testBit i = true at hi
  rw [Nat.testBit_and] at hi
  simp only [Bool.and_eq_true] at hi
  exact hi.2

theorem nat_lor_comm (a b : ℕ) : Nat.lor a b = Nat.lor b a := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (a ||| b).testBit i = (b ||| a).testBit i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

theorem nat_lor_shift_add (a b k : Nat) (ha : a < 2 ^ k) :
    Nat.lor a (b * 2 ^ k) = a + b * 2 ^ k := by
  induction k generalizing a b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst a
      simp
  | succ k ih =>
      have hdiv : Nat.div2 a < 2 ^ k := by
        rw [Nat.div2_val]
        apply Nat.div_lt_of_lt_mul
        rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring_nf]
        exact ha
      nth_rewrite 1 [← Nat.bit_bodd_div2 a]
      rw [show b * 2 ^ (k + 1) = Nat.bit false (b * 2 ^ k) by
        rw [Nat.bit_val, Bool.toNat_false, Nat.pow_succ]
        ring]
      change (Nat.bit (Nat.bodd a) (Nat.div2 a) ||| Nat.bit false (b * 2 ^ k)) =
        a + Nat.bit false (b * 2 ^ k)
      rw [Nat.lor_bit]
      rw [Bool.or_false]
      change Nat.bit (Nat.bodd a) (Nat.lor (Nat.div2 a) (b * 2 ^ k)) =
        a + Nat.bit false (b * 2 ^ k)
      rw [ih (Nat.div2 a) b hdiv]
      rw [Nat.bit_val, Nat.bit_val, Bool.toNat_false]
      have hdecomp : (Nat.bodd a).toNat + Nat.div2 a * 2 = a := by
        simpa [Nat.mul_comm] using Nat.bodd_add_div2 a
      omega

theorem nat_lor_packed_bool_address_high (a q : Nat) (ha : a < 2 ^ 160) :
    Nat.lor 1 (Nat.lor (a * 2 ^ 8) (q * 2 ^ 168)) =
      1 + a * 2 ^ 8 + q * 2 ^ 168 := by
  rw [nat_lor_shift_add (a * 2 ^ 8) q 168]
  · rw [show a * 2 ^ 8 + q * 2 ^ 168 = (a + q * 2 ^ 160) * 2 ^ 8 by ring]
    rw [nat_lor_shift_add 1 (a + q * 2 ^ 160) 8 (by norm_num)]
    ring
  · calc
      a * 2 ^ 8 < 2 ^ 160 * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right ha (by norm_num)
      _ = 2 ^ 168 := by norm_num [Nat.pow_add]

theorem testBit_shiftLeft (m k i : Nat) :
    (m <<< k).testBit i = if i < k then false else m.testBit (i - k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
      rw [← Nat.shiftLeft'_false (m := m) (n := k + 1)]
      change (Nat.bit false (Nat.shiftLeft' false m k)).testBit i = _
      cases i with
      | zero => simp
      | succ i =>
          rw [Nat.testBit_bit_succ]
          rw [Nat.shiftLeft'_false]
          rw [ih]
          by_cases hi : i + 1 < k + 1
          · have hik : i < k := by omega
            simp [hi, hik]
          · have hnk : ¬ i < k := by omega
            simp [hi, hnk, Nat.succ_sub_succ_eq_sub]

theorem divPow_testBit (n k i : Nat) (hk : k ≤ i) :
    (n / 2 ^ k).testBit (i - k) = n.testBit i := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul]
  rw [show 2 ^ k * 2 ^ (i - k) = 2 ^ i by
    rw [← Nat.pow_add]
    congr
    omega]

theorem nat_land_mask_eq_mod (n k : Nat) :
    Nat.land n (2 ^ k - 1) = n % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (n &&& (2 ^ k - 1)).testBit i = (n % 2 ^ k).testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · rw [decide_eq_true hi]
    simp
  · rw [decide_eq_false hi]
    simp

theorem natLandClearLow (n k : Nat) (hk : k ≤ 256) (hn : n < 2 ^ 256) :
    Nat.land n ((2 : Nat) ^ 256 - 2 ^ k) = (n / 2 ^ k) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (n &&& ((2 : Nat) ^ 256 - 2 ^ k)).testBit i =
    ((n / 2 ^ k) * 2 ^ k).testBit i
  rw [Nat.testBit_and]
  rw [show (2 : Nat) ^ 256 - 2 ^ k = (2 ^ (256 - k) - 1) <<< k by
    rw [Nat.shiftLeft_eq]
    rw [Nat.sub_mul]
    rw [one_mul]
    rw [show 2 ^ (256 - k) * 2 ^ k = (2 : Nat) ^ 256 by
      rw [← Nat.pow_add]
      congr
      omega]]
  rw [testBit_shiftLeft]
  rw [show (n / 2 ^ k) * 2 ^ k = (n / 2 ^ k) <<< k by rw [Nat.shiftLeft_eq]]
  rw [testBit_shiftLeft]
  by_cases hik : i < k
  · simp [hik]
  · simp [hik]
    have hki : k ≤ i := Nat.le_of_not_gt hik
    by_cases hi256 : i < 256
    · have hlt : i - k < 256 - k := by omega
      simp [hlt]
      exact (divPow_testBit n k i hki).symm
    · have hnlt : ¬ i - k < 256 - k := by omega
      simp [hnlt]
      change (n / 2 ^ k).testBit (i - k) = false
      have hq : n / 2 ^ k < 2 ^ (256 - k) := by
        apply Nat.div_lt_of_lt_mul
        rw [show 2 ^ k * 2 ^ (256 - k) = (2 : Nat) ^ 256 by
          rw [← Nat.pow_add]
          congr
          omega]
        exact hn
      have hpow : n / 2 ^ k < 2 ^ (i - k) := by
        exact lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.testBit_lt_two_pow hpow

theorem land_mask160 (n : ℕ) (h : n < 2 ^ 160) : Nat.land n (2 ^ 160 - 1) = n := by
  apply Nat.eq_of_testBit_eq; intro i
  show (n &&& (2 ^ 160 - 1)).testBit i = n.testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 160
  · rw [decide_eq_true hi, Bool.and_true]
  · rw [decide_eq_false hi, Bool.and_false]
    have : n < 2 ^ i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact (Nat.testBit_lt_two_pow this).symm

theorem nat_land_mask (m : ℕ) (h : m < 2 ^ 256) : m &&& (2 ^ 256 - 32) = 32 * (m / 32) := by
  have hmask : (2:ℕ) ^ 256 - 32 = (2 ^ 251 - 1) * 2 ^ 5 := by norm_num
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hmask, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    show 32 * (m / 32) = (m >>> 5) * 2 ^ 5 by rw [Nat.shiftRight_eq_div_pow]; ring,
    Nat.testBit_mul_two_pow, Nat.testBit_shiftRight]
  by_cases hi : 5 ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hi256 : i - 5 < 251
    · simp only [hi256, decide_true, Bool.and_true]
      rw [show 5 + (i - 5) = i by omega]
    · simp only [hi256, decide_false, Bool.and_false]
      have hb : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h
        (Nat.pow_le_pow_right (by norm_num) (by omega : (256:ℕ) ≤ i)))
      rw [show 5 + (i - 5) = i by omega, hb]
  · simp only [hi, decide_false, Bool.false_and, Bool.and_false]

theorem nat_lor_one_mod_two (n : Nat) : Nat.lor 1 n % 2 = 1 := by
  nth_rewrite 1 [show 1 = Nat.bit true 0 by rfl]
  nth_rewrite 1 [← Nat.bit_bodd_div2 n]
  change (Nat.bit true 0 ||| Nat.bit n.bodd n.div2) % 2 = 1
  rw [Nat.lor_bit]
  simp

theorem natLorLowMiddleHigh112_224 (low mid high : Nat)
    (hlow : low < 2 ^ 112) (hmid : mid < 2 ^ 112) :
    Nat.lor (mid * 2 ^ 112) (low + high * 2 ^ 224) =
      low + mid * 2 ^ 112 + high * 2 ^ 224 := by
  have hlow224 : low < 2 ^ 224 := lt_trans hlow (by norm_num)
  have hlowHigh : Nat.lor low (high * 2 ^ 224) = low + high * 2 ^ 224 := by
    exact nat_lor_shift_add low high 224 hlow224
  rw [← hlowHigh]
  rw [nat_lor_comm (mid * 2 ^ 112) (Nat.lor low (high * 2 ^ 224))]
  rw [show Nat.lor (Nat.lor low (high * 2 ^ 224)) (mid * 2 ^ 112) =
      Nat.lor low (Nat.lor (high * 2 ^ 224) (mid * 2 ^ 112)) from
    Nat.lor_assoc low (high * 2 ^ 224) (mid * 2 ^ 112)]
  rw [nat_lor_comm (high * 2 ^ 224) (mid * 2 ^ 112)]
  have hmidShift : mid * 2 ^ 112 < 2 ^ 224 := by
    calc
      mid * 2 ^ 112 < 2 ^ 112 * 2 ^ 112 :=
        Nat.mul_lt_mul_of_pos_right hmid (by positivity)
      _ = 2 ^ 224 := by rw [← Nat.pow_add]
  rw [nat_lor_shift_add (mid * 2 ^ 112) high 224 hmidShift]
  rw [show mid * 2 ^ 112 + high * 2 ^ 224 =
      (mid + high * 2 ^ 112) * 2 ^ 112 by ring]
  rw [nat_lor_shift_add low (mid + high * 2 ^ 112) 112 hlow]
  ring

/-! ## Masks on words -/

theorem u256_lor_toNat_exact (a b : U256) : (bitwiseOr a b).toNat = a.toNat ||| b.toNat :=
  BitVec.toNat_or a b

theorem u256_land_comm (a b : U256) : bitwiseAnd a b = bitwiseAnd b a := BitVec.and_comm a b

theorem uland_toNat (a b : U256) : (bitwiseAnd a b).toNat = a.toNat &&& b.toNat :=
  BitVec.toNat_and a b

theorem uInt256_land_one_toNat (a : U256) : (bitwiseAnd a 1).toNat = a.toNat % 2 := by
  rw [uland_toNat, show (1 : U256).toNat = 2 ^ 1 - 1 from rfl]
  exact nat_land_mask_eq_mod a.toNat 1

theorem u256_lor_zero (a : U256) : bitwiseOr a 0 = a := by simp [bitwiseOr]

theorem maskTwice (w mask : U256) :
    bitwiseAnd (bitwiseAnd w mask) mask = bitwiseAnd w mask := by
  simp [bitwiseAnd, BitVec.and_assoc]

theorem u256LandMaskToNatLtOfToNat {bits : Nat} (w mask : U256)
    (hmask : mask.toNat = 2 ^ bits - 1) : (bitwiseAnd w mask).toNat < EVM.twoPow bits := by
  rw [uland_toNat, hmask, show w.toNat &&& (2 ^ bits - 1) = _ from nat_land_mask_eq_mod _ _]
  exact Nat.mod_lt _ (by positivity)

theorem u256LandMaskCleanOfToNat {bits : Nat} (w mask : U256)
    (hmask : mask.toNat = 2 ^ bits - 1) (hcanon : w.toNat < EVM.twoPow bits) :
    bitwiseAnd w mask = w := by
  apply BitVec.eq_of_toNat_eq
  rw [uland_toNat, hmask, show w.toNat &&& (2 ^ bits - 1) = _ from nat_land_mask_eq_mod _ _]
  exact Nat.mod_eq_of_lt hcanon

theorem lowByte_bound (w : U256) : (bitwiseAnd w 255).toNat < EVM.twoPow 8 :=
  u256LandMaskToNatLtOfToNat (bits := 8) w 255 rfl

theorem lowByteClean {value : U256} (hc : value.toNat < 256) : bitwiseAnd value 255 = value :=
  u256LandMaskCleanOfToNat (bits := 8) value 255 rfl hc

theorem lowByteClean_iff (value : U256) : bitwiseAnd value 255 = value ↔ value.toNat < 256 :=
  ⟨fun h => h ▸ lowByte_bound value, lowByteClean⟩

theorem u256_land_high_mask_toNat (old : U256) (k : Nat) (hk : k ≤ 256) :
    (bitwiseAnd (BitVec.ofNat 256 ((2 : Nat) ^ 256 - 2 ^ k)) old).toNat =
      (old.toNat / 2 ^ k) * 2 ^ k := by
  rw [uland_toNat, ulit_toNat' _ (by have : 0 < (2 : Nat) ^ k := by positivity
                                     omega), Nat.and_comm]
  exact natLandClearLow old.toNat k hk old.isLt

theorem u256_land_high_mask_eq_self (w : U256) {k : Nat} (hk : k ≤ 256)
    (hlow : w.toNat % 2 ^ k = 0) :
    bitwiseAnd w (BitVec.ofNat 256 ((2 : Nat) ^ 256 - 2 ^ k)) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [show bitwiseAnd w _ = bitwiseAnd _ w from BitVec.and_comm _ _, u256_land_high_mask_toNat _ _ hk]
  have := Nat.div_add_mod w.toNat (2 ^ k)
  rw [hlow] at this
  rw [Nat.mul_comm]; omega

theorem u256_lor_one_ne_zero (x : U256) : bitwiseOr (1 : U256) x ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [u256_lor_toNat_exact] at this
  have h2 := nat_lor_one_mod_two x.toNat
  rw [show (1 : U256).toNat = 1 from rfl] at this
  change Nat.lor 1 x.toNat = 0 at this
  rw [this] at h2
  simp at h2

/-- The solc allocation word-rounding: `(x + 0x3f) & ~0x1f = x + 0x20` when `x` is a multiple of
    32 (here `x = 0x20 * length` is the dynamic-array data byte-size). -/
theorem alloc_round (x : U256) (n : Nat) (hx : x.toNat = 32 * n) (hxb : x.toNat + 63 < 2 ^ 256) :
    bitwiseAnd (bitwiseNot 31) (x + 63) = x + 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [uland_toNat, lnot31_toNat, show x + 63 = x + BitVec.ofNat 256 63 from rfl,
    show x + 32 = x + BitVec.ofNat 256 32 from rfl, uadd_word_ofNat_toNat x 63 hxb,
    uadd_word_ofNat_toNat x 32 (by omega), Nat.and_comm, nat_land_mask _ (by omega)]
  omega

/-! ## Addresses -/

/-- The address of a word is that of its number. -/
theorem accountAddress_ofUInt256_eq_ofNat_toNat (w : U256) :
    toAddressMasked w = toAddressMasked (BitVec.ofNat 256 w.toNat) := by
  simp

theorem accountAddress_roundtrip (a : Address) : toAddressMasked a.toU256 = a :=
  toAddressMasked_toU256 a

/-- Signed zero is the zero word: the value a value-free CALL forwards. -/
theorem wordOfInt_zero : U256.fromSigned 0 = (0 : U256) := by decide

def maxInt256 : Int := (2 : Int) ^ 255 - 1

end Reasoning.Theory
