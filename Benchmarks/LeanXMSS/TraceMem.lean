import Benchmarks.LeanXMSS.Swar
import Benchmarks.LeanXMSS.Dispatch

/-!
# Memory and calldata, byte by byte, for the EVM traces

Every memory fact of the traces is pointwise in `mb`: a block summary leaves the memory as a
nest of `ByteArray.write`s, `mb_wword`/`mb_wbyte1` resolve a read through each of them, and
`read_eq_bs` turns the 32-byte reads of the bytecode's `KECCAK256`s into the byte lists of the
model.  All of it is contract-independent: LIBRARY CANDIDATE: Reasoning.Memory.
-/

open Ethereum Ethereum.EVM Benchmarks.LeanXMSS.Model

namespace Benchmarks.LeanXMSS

theorem u256_toNat_lit (n : Nat) (h : n < 2 ^ 256) : (UInt256.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt (by unfold UInt256.size; omega)

theorem u256_zero_toNat' : (⟨0⟩ : UInt256).toNat = 0 := rfl
theorem u256_32_toNat' : (⟨32⟩ : UInt256).toNat = 32 := rfl

/-- `MSTORE` of `w` at `d`, read at `i`. -/
theorem mb_wword (w : UInt256) (dest : ByteArray) (d i : Nat) :
    mb (w.toByteArray.write 0 dest d 32) i =
      if d ≤ i ∧ i < d + 32 then UInt8.ofNat (wbyte w (i - d)) else mb dest i := by
  rw [mb_write _ _ _ _ _ _ (by simp)]
  split_ifs with h
  · rw [Nat.zero_add, mb_toByteArray, if_pos (by omega)]
  · rfl

/-- `MSTORE8` of `b` at `d`, read at `i`. -/
theorem mb_wbyte1 (b : UInt8) (dest : ByteArray) (d i : Nat) :
    mb ((⟨#[b]⟩ : ByteArray).write 0 dest d 1) i = if i = d then b else mb dest i := by
  rw [mb_write _ _ _ _ _ _ (by simp [ByteArray.size])]
  by_cases h : i = d
  · subst h; rw [if_pos (by omega), if_pos rfl, Nat.sub_self]; rfl
  · rw [if_neg (by omega), if_neg h]

theorem mb_bs (L : Bytes) (j : Nat) : mb (bs L) j = L.getD j 0 := by
  rw [mb_eq_getD, bs_toList]

/-- A read of `n` bytes at `a` is the list `L` when it agrees with `L` pointwise. -/
theorem read_eq_bs (m : ByteArray) (a n : Nat) (L : Bytes) (hl : L.length = n)
    (h : ∀ j < n, mb m (a + j) = L.getD j 0) : m.readWithPadding a n = bs L := by
  apply byteArray_ext_mb (by rw [readWithPadding_size, bs_size, hl])
  intro j hj
  rw [readWithPadding_size] at hj
  rw [mb_readWithPadding, if_pos hj, h j hj, mb_bs]

theorem getD_sl (C : Bytes) (s e j : Nat) :
    (sl C s e).getD j 0 = if j < e - s then C.getD (s + j) 0 else 0 := by
  unfold sl
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem getD_app (a b : Bytes) (j : Nat) :
    (a ++ b).getD j 0 = if j < a.length then a.getD j 0 else b.getD (j - a.length) 0 := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

theorem sl_length' (C : Bytes) (s e : Nat) (h : e ≤ C.length) : (sl C s e).length = e - s := by
  simp [sl]; omega

/-- A byte of a `CALLDATALOAD`ed word, as a calldata byte. -/
theorem u8_cdl (cd : ByteArray) (s t : Nat) (ht : t < 32) :
    UInt8.ofNat (wbyte (uInt256OfByteArray (cd.readBytes s 32)) t) = cd.toList.getD (s + t) 0 := by
  rw [wbyte_calldataload _ _ _ ht, UInt8.ofNat_toNat, mb_eq_getD]

theorem wbyte_shl (w : UInt256) (s k j : Nat) (hs : s = 8 * k) (hk : k < 32) (hj : j < 32) :
    wbyte (UInt256.shiftLeft w (UInt256.ofNat s)) j = if j + k < 32 then wbyte w (j + k) else 0 := by
  subst hs; exact wbyte_shiftLeft w k j hk hj

theorem wbyte_shr (w : UInt256) (s k j : Nat) (hs : s = 8 * k) (hk : k < 32) (hj : j < 32) :
    wbyte (UInt256.shiftRight w (UInt256.ofNat s)) j = if k ≤ j then wbyte w (j - k) else 0 := by
  subst hs; exact wbyte_shiftRight w k j hk hj

/-- Four disjoint bytes, `OR`ed: their little-endian sum. -/
theorem or4 (b0 b1 b2 b3 : Nat) (h0 : b0 < 2 ^ 8) (h1 : b1 < 2 ^ 8) (h2 : b2 < 2 ^ 8) :
    b0 ||| (b1 <<< 8 ||| (b2 <<< 16 ||| b3 <<< 24)) = b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 := by
  have e3 : b3 <<< 8 + b2 = b3 <<< 8 ||| b2 := Nat.shiftLeft_add_eq_or_of_lt h2 _
  have e2 : (b3 <<< 8 + b2) <<< 8 + b1 = (b3 <<< 8 + b2) <<< 8 ||| b1 := Nat.shiftLeft_add_eq_or_of_lt h1 _
  have e1 : ((b3 <<< 8 + b2) <<< 8 + b1) <<< 8 + b0 = ((b3 <<< 8 + b2) <<< 8 + b1) <<< 8 ||| b0 :=
    Nat.shiftLeft_add_eq_or_of_lt h0 _
  have hx : b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 = ((b3 <<< 8 + b2) <<< 8 + b1) <<< 8 + b0 := by
    simp only [Nat.shiftLeft_eq]; ring
  rw [hx, e1, e2, e3, Nat.shiftLeft_or_distrib, Nat.shiftLeft_or_distrib, Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or]
  cases b0.testBit i <;> cases (b1 <<< 8).testBit i <;> cases (b2 <<< (8 + 8)).testBit i <;>
    cases (b3 <<< (8 + (8 + 8))).testBit i <;> rfl

end Benchmarks.LeanXMSS
