import Reasoning.Reach

/-!
# Byte-level views of words and memory

Contract-independent facts, all `-- LIBRARY CANDIDATE: Reasoning.Memory`.

* `mb m i` is byte `i` of the byte array `m`, `0` past its end.  Memory reads pad with zeros and
  memory writes extend with zeros, so every memory fact is a pointwise fact about `mb`:
  `mb_write` (`MSTORE`, `MSTORE8`, `CALLDATACOPY`) and `readWithPadding_toList` (`KECCAK256`).
* `wbyte w j` is byte `j` (big-endian) of the word `w`: `toByteArray_mb`.
-/

open Ethereum Ethereum.EVM

/-- One-step evaluation equations for the Stele expressions of the LeanXMSS specification. -/
register_simp_attr leanxmss_ev

namespace Benchmarks.LeanXMSS

/-- Byte `i` of `m`, `0` past its end. LIBRARY CANDIDATE: Reasoning.Memory. -/
def mb (m : ByteArray) (i : Nat) : UInt8 := m.data.getD i 0

theorem mb_eq_getD (m : ByteArray) (i : Nat) : mb m i = m.toList.getD i 0 := by
  simp [mb, Reasoning.Theory.byteArray_toList_eq, Array.getD_eq_getD_getElem?]

theorem mb_of_size_le {m : ByteArray} {i : Nat} (h : m.size ≤ i) : mb m i = 0 := by
  simp [mb, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show m.data.size ≤ i from h)]

theorem mb_of_lt {m : ByteArray} {i : Nat} (h : i < m.size) : mb m i = m.data[i]'h := by
  simp only [mb, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < m.data.size from h),
    Option.getD_some]
  rfl

/-- **Pointwise `write`.**  Byte `i` after writing `len` bytes of `src` (from `so`) at `d`. -/
theorem mb_write (src dest : ByteArray) (so d len i : Nat) (hsrc : so + len ≤ src.size) :
    mb (src.write so dest d len) i =
      if d ≤ i ∧ i < d + len then mb src (so + (i - d)) else mb dest i := by
  by_cases hlen : len = 0
  · subst hlen; simp [ByteArray.write]
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ so ≥ src.size by omega)]
  simp only [show min len (src.size - so) = len by omega,
    show min dest.size (d + len) - (d + len) = 0 by omega]
  have hs : src.data.size = src.size := rfl
  have hd : dest.data.size = dest.size := rfl
  simp only [mb, Array.getD_eq_getD_getElem?, ByteArray.data_copySlice, ByteArray.data_append,
    Array.getElem?_append, Array.getElem?_extract, Array.size_extract, Array.size_append,
    ByteArray.zeroes, Array.size_replicate, Array.getElem?_replicate, hs, hd]
  have e1 : min d (dest.size + (d - dest.size)) = d := by omega
  have e2 : min len (src.size - so) = len := by omega
  have e3 : min (so + len) src.size - so = len := by omega
  simp only [e1, e2, e3, Nat.add_zero, Nat.sub_zero, Nat.min_self]
  split_ifs <;> first | omega | skip
  all_goals first
    | rfl
    | (rw [Nat.zero_add])
    | (rw [show d + len + (i - (d + len)) = i by omega])
    | (rw [Array.getElem?_eq_none (show dest.data.size ≤ i by omega)] <;> rfl)

theorem mb_append (a b : ByteArray) (j : Nat) :
    mb (a ++ b) j = if j < a.size then mb a j else mb b (j - a.size) := by
  simp only [mb, Array.getD_eq_getD_getElem?, ByteArray.data_append, Array.getElem?_append]
  by_cases h : j < a.size
  · rw [if_pos (show j < a.data.size from h), if_pos h]
  · rw [if_neg (show ¬ j < a.data.size from h), if_neg h]; rfl

theorem mb_extract (m : ByteArray) (a b j : Nat) :
    mb (m.extract a b) j = if j < b - a then mb m (a + j) else 0 := by
  simp only [mb, Array.getD_eq_getD_getElem?, ByteArray.data_extract, Array.getElem?_extract]
  by_cases h1 : j < min b m.data.size - a
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    split_ifs with h2
    · rw [Array.getElem?_eq_none (by omega)]
    · rfl

theorem mb_zeroes (n j : Nat) : mb (ByteArray.zeroes n) j = 0 := by
  simp only [mb, Array.getD_eq_getD_getElem?, ByteArray.zeroes, Array.getElem?_replicate]
  split_ifs <;> rfl

theorem mb_empty (j : Nat) : mb ByteArray.empty j = 0 := rfl

theorem readWithPadding_size (m : ByteArray) (a n : Nat) : (m.readWithPadding a n).size = n := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  split_ifs <;> simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray_zeroes_size,
    ByteArray.size_empty] <;> omega

/-- **Pointwise `readWithPadding`** (the `KECCAK256`/`MLOAD` read). -/
theorem mb_readWithPadding (m : ByteArray) (a n j : Nat) :
    mb (m.readWithPadding a n) j = if j < n then mb m (a + j) else 0 := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  split_ifs with h1 h2
  · rw [mb_append, mb_zeroes, if_neg (by simp)]
    exact (mb_of_size_le (by omega)).symm
  · rw [mb_append, mb_zeroes, if_neg (by simp)]
  · rw [mb_append, mb_zeroes, ByteArray.size_extract, mb_extract]
    split_ifs <;> first | rfl | omega | exact (mb_of_size_le (by omega)).symm
  · rw [mb_append, mb_zeroes, ByteArray.size_extract, mb_extract]
    split_ifs <;> first | rfl | omega

/-- Byte arrays agree when they have the same size and agree pointwise. -/
theorem byteArray_ext_mb {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ j, j < a.size → mb a j = mb b j) : a = b := by
  apply ByteArray.ext
  apply Array.ext hs
  intro j h1 h2
  have := h j h1
  rwa [mb_of_lt h1, mb_of_lt (show j < b.size from h2)] at this

/-! ## Bytes of a big-endian number -/

theorem fromBytes'_getElem (L : List UInt8) (j : Nat) (h : j < L.length) :
    (L[j]).toNat = fromBytes' L / 256 ^ j % 256 := by
  induction L generalizing j with
  | nil => simp at h
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hf : fromBytes' (b :: bs) = b.toNat + 256 * fromBytes' bs := rfl
    cases j with
    | zero =>
      rw [hf, List.getElem_cons_zero, pow_zero, Nat.div_one]
      omega
    | succ j =>
      rw [List.getElem_cons_succ, hf, ih j (by simpa using h), pow_succ, Nat.mul_comm (256 ^ j),
        ← Nat.div_div_eq_div_mul, show (b.toNat + 256 * fromBytes' bs) / 256 = fromBytes' bs by omega]

/-- Byte `j` of a byte array is digit `size - 1 - j` of its big-endian value. -/
theorem mb_toNat_bigEndian (b : ByteArray) (j : Nat) (h : j < b.size) :
    (mb b j).toNat = fromByteArrayBigEndian b / 256 ^ (b.size - 1 - j) % 256 := by
  have hl : b.toList.length = b.size := by simp [Reasoning.Theory.byteArray_toList_eq]
  rw [mb_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some, fromByteArrayBigEndian, fromBytesBigEndian, Function.comp_apply]
  rw [← fromBytes'_getElem b.toList.reverse (b.size - 1 - j) (by simp only [List.length_reverse]; omega),
    List.getElem_reverse]
  congr 2
  omega

/-- Byte `j` (big-endian, `0 ≤ j < 32`) of a word.  LIBRARY CANDIDATE: Reasoning.EVMWord. -/
def wbyte (w : UInt256) (j : Nat) : Nat := w.toNat / 256 ^ (31 - j) % 256

theorem wbyte_lt (w : UInt256) (j : Nat) : wbyte w j < 256 := Nat.mod_lt _ (by decide)

/-- **The bytes of `toByteArray`** (the `MSTORE`/`RETURN` encoding). -/
theorem mb_toByteArray (w : UInt256) (j : Nat) :
    mb w.toByteArray j = if j < 32 then UInt8.ofNat (wbyte w j) else 0 := by
  have hs := Reasoning.Theory.toByteArray_size w
  split_ifs with h
  · apply UInt8.toNat_inj.mp
    rw [mb_toNat_bigEndian _ _ (by omega), Reasoning.Theory.fromByteArrayBigEndian_toByteArray, hs,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (wbyte_lt w j)]
    rfl
  · exact mb_of_size_le (by omega)

/-! ## Word operations, bytewise -/

theorem digit_eq_mod_div (x a : Nat) : x / 256 ^ a % 256 = x % 256 ^ (a + 1) / 256 ^ a := by
  rw [pow_succ, Nat.mod_mul_right_div_self]

theorem shiftLeft_toNat (w : UInt256) (s : Nat) (hs : s < 256) :
    (UInt256.shiftLeft w (UInt256.ofNat s)).toNat = w.toNat * 2 ^ s % 2 ^ 256 := by
  have hs' : (UInt256.ofNat s).val.val = s := by
    show s % UInt256.size = s; exact Nat.mod_eq_of_lt (by unfold UInt256.size; omega)
  unfold UInt256.shiftLeft
  rw [if_neg (by simp only [ge_iff_le, Fin.le_def, hs']; simp [UInt256.size]; omega)]
  show (w.val <<< (UInt256.ofNat s).val).val = _
  rw [Fin.shiftLeft_val, hs', Nat.shiftLeft_eq]; rfl

theorem shiftRight_toNat (w : UInt256) (s : Nat) (hs : s < 256) :
    (UInt256.shiftRight w (UInt256.ofNat s)).toNat = w.toNat / 2 ^ s := by
  have hs' : (UInt256.ofNat s).val.val = s := by
    show s % UInt256.size = s; exact Nat.mod_eq_of_lt (by unfold UInt256.size; omega)
  unfold UInt256.shiftRight
  rw [if_neg (by simp only [ge_iff_le, Fin.le_def, hs']; simp [UInt256.size]; omega)]
  show (w.val >>> (UInt256.ofNat s).val).val = _
  rw [Fin.shiftRight_val, hs', Nat.shiftRight_eq_div_pow]; rfl

theorem toNat_lt_256pow (w : UInt256) : w.toNat < 256 ^ 32 := w.val.isLt

/-- Shifting left by `k` bytes moves byte `j + k` to byte `j`. -/
theorem wbyte_shiftLeft (w : UInt256) (k j : Nat) (hk : k < 32) (hj : j < 32) :
    wbyte (UInt256.shiftLeft w (UInt256.ofNat (8 * k))) j =
      if j + k < 32 then wbyte w (j + k) else 0 := by
  unfold wbyte
  rw [shiftLeft_toNat _ _ (by omega), show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [pow_mul]; rfl,
    show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num, digit_eq_mod_div,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (by omega))]
  split_ifs with h
  · have e1 : (256 : Nat) ^ (31 - j + 1) = 256 ^ (31 - (j + k) + 1) * 256 ^ k := by
      rw [← pow_add]; congr 1; omega
    have e2 : (256 : Nat) ^ (31 - j) = 256 ^ (31 - (j + k)) * 256 ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [digit_eq_mod_div, e1, e2, Nat.mul_mod_mul_right,
      Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  · rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 256 (by omega)) _), Nat.zero_div]

/-- Shifting right by `k` bytes moves byte `j - k` to byte `j`. -/
theorem wbyte_shiftRight (w : UInt256) (k j : Nat) (hk : k < 32) (hj : j < 32) :
    wbyte (UInt256.shiftRight w (UInt256.ofNat (8 * k))) j =
      if k ≤ j then wbyte w (j - k) else 0 := by
  unfold wbyte
  rw [shiftRight_toNat _ _ (by omega), show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [pow_mul]; rfl,
    Nat.div_div_eq_div_mul, ← pow_add]
  split_ifs with h
  · rw [show k + (31 - j) = 31 - (j - k) by omega]
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (toNat_lt_256pow w) (Nat.pow_le_pow_right (by decide)
      (by omega))), Nat.zero_mod]

theorem digit_lor (a b m : Nat) : (a ||| b) / 256 ^ m % 256 = (a / 256 ^ m % 256) ||| (b / 256 ^ m % 256) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or]
  cases decide (i < 8) <;> simp

theorem digit_land (a b m : Nat) : (a &&& b) / 256 ^ m % 256 = (a / 256 ^ m % 256) &&& (b / 256 ^ m % 256) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (i < 8) <;> simp

theorem wbyte_lor (a b : UInt256) (j : Nat) : wbyte (UInt256.lor a b) j = wbyte a j ||| wbyte b j := by
  unfold wbyte; rw [Reasoning.Theory.u256_lor_toNat_exact, digit_lor]

theorem wbyte_land (a b : UInt256) (j : Nat) : wbyte (UInt256.land a b) j = wbyte a j &&& wbyte b j := by
  unfold wbyte; rw [Reasoning.Theory.uland_toNat, digit_land]

theorem fromBytes'_lt (L : List UInt8) : fromBytes' L < 256 ^ L.length := by
  induction L with
  | nil => simp [fromBytes']
  | cons b bs ih =>
    have hf : fromBytes' (b :: bs) = b.toNat + 256 * fromBytes' bs := rfl
    have hb := b.toNat_lt
    rw [hf, List.length_cons, pow_succ]
    nlinarith

theorem fromByteArrayBigEndian_lt (b : ByteArray) : fromByteArrayBigEndian b < 256 ^ b.size := by
  have := fromBytes'_lt b.toList.reverse
  simpa [fromByteArrayBigEndian, fromBytesBigEndian, Reasoning.Theory.byteArray_toList_eq] using this

/-- The word a 32-byte array decodes to has the array's bytes. -/
theorem wbyte_ofNat_fromBE (b : ByteArray) (hb : b.size = 32) (j : Nat) (hj : j < 32) :
    wbyte (UInt256.ofNat (fromByteArrayBigEndian b)) j = (mb b j).toNat := by
  have hlt := fromByteArrayBigEndian_lt b
  rw [hb] at hlt
  rw [mb_toNat_bigEndian _ _ (by omega), hb]
  unfold wbyte
  rw [show (UInt256.ofNat (fromByteArrayBigEndian b)).toNat = fromByteArrayBigEndian b from
    Nat.mod_eq_of_lt (by unfold UInt256.size; norm_num at hlt ⊢; omega)]

theorem readBytes_eq (cd : ByteArray) (s n : Nat) :
    cd.readBytes s n = cd.extract s (s + n) ++ ByteArray.zeroes (n - (cd.extract s (s + n)).size) := by
  have hread : (if s < 2 ^ 64 && n < 2 ^ 64 then cd.copySlice s ByteArray.empty 0 n
      else (⟨⟨(cd.toList.drop s).take n⟩⟩ : ByteArray)) = cd.extract s (s + n) := by
    split
    · apply ByteArray.ext
      simp only [ByteArray.data_copySlice, ByteArray.data_extract]
      simp
    · apply ByteArray.ext
      simp only [ByteArray.data_extract]
      apply Array.ext'
      simp [Reasoning.Theory.byteArray_toList_eq, List.take_drop]
  unfold ByteArray.readBytes
  simp only [hread]

theorem readBytes_size (cd : ByteArray) (s n : Nat) : (cd.readBytes s n).size = n := by
  rw [readBytes_eq, ByteArray.size_append, ByteArray_zeroes_size, ByteArray.size_extract]
  omega

theorem mb_readBytes (cd : ByteArray) (s n j : Nat) :
    mb (cd.readBytes s n) j = if j < n then mb cd (s + j) else 0 := by
  rw [readBytes_eq, mb_append, mb_zeroes, mb_extract, ByteArray.size_extract]
  split_ifs <;> first | rfl | omega | exact (mb_of_size_le (by omega)).symm

/-- `CALLDATALOAD`: byte `j` of the loaded word is calldata byte `s + j`. -/
theorem wbyte_calldataload (cd : ByteArray) (s j : Nat) (hj : j < 32) :
    wbyte (uInt256OfByteArray (cd.readBytes s 32)) j = (mb cd (s + j)).toNat := by
  rw [Reasoning.Theory.uInt256OfByteArray_eq, wbyte_ofNat_fromBE _ (readBytes_size _ _ _) j hj,
    mb_readBytes, if_pos hj]

/-- `KECCAK256`: byte `j` of the hash word is byte `j` of the digest. -/
theorem wbyte_keccakWord (a n : UInt256) (m : ByteArray) (j : Nat) (hj : j < 32) :
    wbyte (Reasoning.Reach.keccakWord a n m) j =
      (mb (KEC (m.readWithPadding a.toNat n.toNat)) j).toNat := by
  unfold Reasoning.Reach.keccakWord
  exact wbyte_ofNat_fromBE _ (Reasoning.Theory.keccak_size _) j hj

/-- `BYTE k w` is byte `k` of `w`. -/
theorem byteAt_toNat (k : Nat) (w : UInt256) (hk : k < 32) :
    (UInt256.byteAt (UInt256.ofNat k) w).toNat = wbyte w k := by
  have hk' : (UInt256.ofNat k).toNat = k := Nat.mod_eq_of_lt (by unfold UInt256.size; omega)
  unfold UInt256.byteAt
  rw [if_neg (by
    intro h
    have : (⟨31⟩ : UInt256).val.val < (UInt256.ofNat k).val.val := h
    change 31 < (UInt256.ofNat k).toNat at this
    omega)]
  show (UInt256.land (UInt256.shiftRight w (UInt256.ofNat ((31 - (UInt256.ofNat k).toNat) * 8)))
    ⟨255⟩).toNat = _
  rw [Reasoning.Theory.uland_toNat, hk', shiftRight_toNat _ _ (by omega),
    show (⟨255⟩ : UInt256).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold wbyte
  rw [show (2 : Nat) ^ ((31 - k) * 8) = 256 ^ (31 - k) by rw [Nat.mul_comm, pow_mul]; rfl]

/-- A byte array is the list of its bytes. -/
theorem toList_eq_map_mb (b : ByteArray) : b.toList = (List.range b.size).map (mb b) := by
  apply List.ext_getElem
  · simp [Reasoning.Theory.byteArray_toList_eq]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [mb_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

theorem toByteArray_toList (w : UInt256) :
    w.toByteArray.toList = (List.range 32).map fun j => UInt8.ofNat (wbyte w j) := by
  rw [toList_eq_map_mb, Reasoning.Theory.toByteArray_size]
  apply List.map_congr_left
  intro j hj
  rw [mb_toByteArray, if_pos (List.mem_range.mp hj)]

theorem wbyte_ofNat (v j : Nat) (hv : v < 2 ^ 256) : wbyte (UInt256.ofNat v) j = v / 256 ^ (31 - j) % 256 := by
  unfold wbyte; rw [show (UInt256.ofNat v).toNat = v from Nat.mod_eq_of_lt hv]

end Benchmarks.LeanXMSS
