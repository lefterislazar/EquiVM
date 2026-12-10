import Benchmarks.LeanXMSS.TraceDigest

/-!
# The memory of the chain loop (pc 261–594)

Three 58-byte hash buffers `X` (`0x00`, position 2), `Y` (`0x50`, position 1), `Z` (`0xa0`,
position 0) hold `P ‖ A(0, e, i, pos)` followed by the value; the leaf buffer at `0xf0` holds
`P ‖ A(1, e, 0, 0)` followed by the chain ends.  `Inv P e E m` says the memory `m` has all of
it, with the ends `E` written so far, except the byte `i` of each hash buffer (set before each
hash) and its value.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Benchmarks.LeanXMSS.Model
open leanXmssVerifierBlocks

namespace Benchmarks.LeanXMSS

/-- The bytes of `P ‖ A(typ, e, w2, w3)`, piecewise. -/
theorem bufL_getD (P : Bytes) (hP : P.length = 18) (typ e w2 w3 o : Nat) (ho : o < 40) :
    (P ++ adrs typ e w2 w3).getD o 0 =
      if o < 18 then P.getD o 0 else if o < 27 then 0 else if o = 27 then UInt8.ofNat typ
      else if o < 32 then UInt8.ofNat (e / 256 ^ (31 - o))
      else if o < 36 then UInt8.ofNat (w2 / 256 ^ (35 - o)) else UInt8.ofNat (w3 / 256 ^ (39 - o)) := by
  unfold adrs
  simp only [getD_app, be_length, hP, List.length_append, Nat.reduceAdd]
  split_ifs <;> first | omega | rfl | (rw [getD_be _ _ _ (by omega)]; first | rfl | (congr 3; omega) | simp)

/-- The bytes of a small number. -/
theorem u8_small (w k : Nat) (hw : w < 256) : UInt8.ofNat (w / 256 ^ k) = if k = 0 then UInt8.ofNat w else 0 := by
  split_ifs with h
  · subst h; simp
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hw (by
      calc (256 : Nat) = 256 ^ 1 := by norm_num
        _ ≤ 256 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)))]; rfl

section
variable (P : Bytes) (e : Nat)

/-- What the chain loop keeps in memory, byte `o`, with the ends `E` written. -/
def expB (E : Bytes) (o : Nat) : UInt8 :=
  if o < 40 then (P ++ adrs 0 e 0 2).getD o 0
  else if o < 80 then 0
  else if o < 120 then (P ++ adrs 0 e 0 1).getD (o - 80) 0
  else if o < 160 then 0
  else if o < 200 then (P ++ adrs 0 e 0 0).getD (o - 160) 0
  else if o < 240 then 0
  else if o < 280 then (P ++ adrs 1 e 0 0).getD (o - 240) 0
  else E.getD (o - 280) 0

/-- The bytes the invariant covers, with `n` bytes of ends. -/
def prot (n o : Nat) : Prop :=
  (o < 40 ∧ o ≠ 35) ∨ (80 ≤ o ∧ o < 120 ∧ o ≠ 115) ∨ (160 ≤ o ∧ o < 200 ∧ o ≠ 195) ∨
    (240 ≤ o ∧ o < 280 + n)

def Inv (E : Bytes) (m : ByteArray) : Prop := ∀ o, prot E.length o → mb m o = expB P e E o

end

section
variable {P : Bytes} {e : Nat}

theorem inv_wword {E : Bytes} {m : ByteArray} (h : Inv P e E m) (w : UInt256) (d : Nat)
    (hd : ∀ o, d ≤ o → o < d + 32 → ¬ prot E.length o) : Inv P e E (w.toByteArray.write 0 m d 32) := by
  intro o ho
  rw [mb_wword, if_neg (fun hh => hd o hh.1 hh.2 ho), h o ho]

theorem inv_wbyte {E : Bytes} {m : ByteArray} (h : Inv P e E m) (b : UInt8) (d : Nat)
    (hd : ¬ prot E.length d) : Inv P e E ((⟨#[b]⟩ : ByteArray).write 0 m d 1) := by
  intro o ho
  rw [mb_wbyte1, if_neg (fun hh : o = d => hd (hh ▸ ho)), h o ho]

/-- A word whose top 18 bytes are a hash prefix. -/
theorem wtop_kec {a n : UInt256} {m : ByteArray} {L : Bytes}
    (h : m.readWithPadding a.toNat n.toNat = bs L) : wtop (keccakWord a n m) ((kec L).take 18) := by
  intro j hj
  rw [wbyte_keccakWord _ _ _ _ (by omega), h, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj,
    ← List.getD_eq_getElem?_getD, kec_getD]

theorem wtop_u8 {w : UInt256} {D : Bytes} (h : wtop w D) (j : Nat) (hj : j < 18) :
    UInt8.ofNat (wbyte w j) = D.getD j 0 := by
  rw [← h j hj, UInt8.ofNat_toNat]

/-- The byte `i` of a hash buffer is its only byte that depends on `i`. -/
theorem bufL_w2 (hP : P.length = 18) (typ e w3 i o : Nat) (ho : o < 40) (h35 : o ≠ 35) (hi : i < 256) :
    (P ++ adrs typ e 0 w3).getD o 0 = (P ++ adrs typ e i w3).getD o 0 := by
  rw [bufL_getD _ hP _ _ _ _ _ ho, bufL_getD _ hP _ _ _ _ _ ho]
  split_ifs <;> first | rfl | (rw [u8_small _ _ hi, if_neg (by omega)]; simp)

/-- **The read of a hash step** (`X`, `Y` or `Z`): `P ‖ A(0, e, i, pos) ‖ value`. -/
theorem read_hash {E : Bytes} {m : ByteArray} (h : Inv P e E m) (hP : P.length = 18) (B pos : Nat)
    (hB : (B = 0 ∧ pos = 2) ∨ (B = 80 ∧ pos = 1) ∨ (B = 160 ∧ pos = 0)) (i : Nat) (hi : i < 256)
    (v : UInt256) (vt : Bytes) (hv : wtop v vt) (hvl : vt.length = 18) :
    ((⟨#[UInt8.ofNat i]⟩ : ByteArray).write 0 (v.toByteArray.write 0 m (B + 40) 32) (B + 35) 1).readWithPadding
      B 58 = bs (P ++ adrs 0 e i pos ++ vt) := by
  apply read_eq_bs _ _ _ _ (by simp [adrs, be_length, hP, hvl])
  intro o ho
  rw [mb_wbyte1, mb_wword, getD_app, List.length_append, hP,
    show (adrs 0 e i pos).length = 22 by simp [adrs, be_length]]
  by_cases h35 : o = 35
  · subst h35
    rw [if_pos rfl, if_pos (by omega), bufL_getD _ hP _ _ _ _ _ (by omega)]
    simp
  · rw [if_neg (by omega)]
    by_cases h40 : 40 ≤ o
    · rw [if_pos (by omega), if_neg (by omega), show B + o - (B + 40) = o - 40 by omega,
        wtop_u8 hv _ (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), h (B + o) (by unfold prot; omega),
        ← bufL_w2 hP _ _ _ _ _ (by omega) h35 hi]
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [expB, Nat.zero_add]; rw [if_pos (by omega)]
      · simp only [expB]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 80 + o - 80 = o by omega]
      · simp only [expB]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), show 160 + o - 160 = o by omega]

theorem expB_append (E wt : Bytes) (o : Nat) (ho : o < 280 + E.length) :
    expB P e E o = expB P e (E ++ wt) o := by
  unfold expB
  split_ifs <;> first | rfl | (rw [getD_app, if_pos (by omega)])

/-- **The store of a chain end** at `0x118 + 18 n` (pc 341, 417, 493, 569). -/
theorem inv_store {E : Bytes} {m : ByteArray} (h : Inv P e E m) (n : Nat) (hE : E.length = 18 * n)
    (w : UInt256) (wt : Bytes) (hw : wtop w wt) (hwl : wt.length = 18) :
    Inv P e (E ++ wt) (w.toByteArray.write 0 m (280 + 18 * n) 32) := by
  intro o ho
  unfold prot at ho
  rw [List.length_append, hwl] at ho
  rw [mb_wword]
  split_ifs with hr
  · have hlt : o < 280 + 18 * n + 18 := by omega
    rw [wtop_u8 hw _ (by omega)]
    unfold expB
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), getD_app, if_neg (by omega), hE,
      show o - 280 - 18 * n = o - (280 + 18 * n) by omega]
  · rw [h o (by unfold prot; omega), expB_append _ _ _ (by omega)]

end

/-! ## The memory at the head of the loop -/

theorem div_big (e k : Nat) (he : e < 2 ^ 32) (hk : 4 ≤ k) : e / 256 ^ k = 0 :=
  Nat.div_eq_of_lt (lt_of_lt_of_le he (by
    calc (2 : Nat) ^ 32 = 256 ^ 4 := by norm_num
      _ ≤ 256 ^ k := Nat.pow_le_pow_right (by norm_num) hk))

theorem param_length (C : Bytes) (hl : C.length = 1966) : (param C).length = 18 := by
  simp [param, sl_length' _ _ _ (by omega : 36 ≤ C.length)]

theorem w0_byte (cd : ByteArray) (hl : cd.toList.length = 1966) (pos t : Nat) (ht : t < 32) :
    UInt8.ofNat (wbyte (UInt256.lor (UInt256.ofNat (leafIdx cd.toList))
      (UInt256.shiftLeft (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112))) t)
      = (param cd.toList ++ adrs 0 (leafIdx cd.toList) 0 pos).getD t 0 := by
  have he := leafIdx_lt cd.toList
  rw [wbyte_lor, wbyte_ofNat _ _ (leafIdx_lt256 _), wbyte_shl _ 112 14 t rfl (by norm_num) ht,
    bufL_getD _ (param_length _ hl) _ _ _ _ _ (by omega), show (UInt256.ofNat 4).toNat = 4 from rfl]
  by_cases h18 : t < 18
  · rw [if_pos (by omega), div_big _ _ he (by omega), if_pos h18, Nat.zero_mod, Nat.zero_or,
      u8_cdl _ _ _ (by omega)]
    unfold param
    rw [getD_sl, if_pos (by omega), show 4 + (t + 14) = 18 + t by omega]
  · rw [if_neg (by omega), if_neg h18, Nat.or_zero]
    by_cases h28 : t < 28
    · rw [div_big _ _ he (by omega), Nat.zero_mod]
      split_ifs <;> rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), u8_ofNat_mod]

theorem wleaf_byte (cd : ByteArray) (hl : cd.toList.length = 1966) (t : Nat) (ht : t < 32) :
    UInt8.ofNat (wbyte (UInt256.lor (UInt256.ofNat 4294967296) (UInt256.lor (UInt256.ofNat (leafIdx cd.toList))
      (UInt256.shiftLeft (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112)))) t)
      = (param cd.toList ++ adrs 1 (leafIdx cd.toList) 0 0).getD t 0 := by
  have h0 := w0_byte cd hl 0 t ht
  have k32 : ∀ t < 32, wbyte (UInt256.ofNat 4294967296) t = if t = 27 then 1 else 0 := by
    unfold wbyte; decide +kernel
  rw [wbyte_lor, k32 t ht]
  rw [bufL_getD _ (param_length _ hl) _ _ _ _ _ (by omega)] at h0 ⊢
  by_cases h27 : t = 27
  · subst h27
    simp only [if_true, show ¬ (27 < 18) by omega, show ¬ (27 < 27) by omega, if_false] at h0 ⊢
    have hb : wbyte (UInt256.lor (UInt256.ofNat (leafIdx cd.toList))
      (UInt256.shiftLeft (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112))) 27 = 0 := by
      rw [wbyte_lor, wbyte_ofNat _ _ (leafIdx_lt256 _), wbyte_shl _ 112 14 27 rfl (by norm_num) (by norm_num),
        div_big _ _ (leafIdx_lt _) (by norm_num), if_neg (by norm_num)]
      rfl
    rw [hb]; rfl
  · rw [if_neg h27, Nat.zero_or, h0]
    split_ifs <;> first | rfl | omega

theorem wconst_bytes : (∀ t < 8, UInt8.ofNat (wbyte (UInt256.shiftLeft (UInt256.ofNat 2) (UInt256.ofNat 192)) t)
      = if t = 7 then 2 else 0) ∧
    (∀ t < 8, UInt8.ofNat (wbyte (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 192)) t)
      = if t = 7 then 1 else 0) ∧
    (∀ t < 32, UInt8.ofNat (wbyte (⟨0⟩ : UInt256) t) = 0) := by
  unfold wbyte; decide +kernel

theorem buf_hi (P : Bytes) (hP : P.length = 18) (typ e pos t : Nat) (ht : t < 8) (hpos : pos < 256) :
    (P ++ adrs typ e 0 pos).getD (32 + t) 0 = if t = 7 then UInt8.ofNat pos else 0 := by
  rw [bufL_getD _ hP _ _ _ _ _ (by omega)]
  split_ifs <;> first | omega | (simp) | (rw [u8_small _ _ hpos]; split_ifs <;> first | omega | rfl)

theorem hi_byte (P : Bytes) (hP : P.length = 18) (typ e pos B o : Nat) (h1 : B + 32 ≤ o) (h2 : o < B + 40)
    (hpos : pos < 256) (w : UInt256)
    (hw : ∀ t < 8, UInt8.ofNat (wbyte w t) = if t = 7 then UInt8.ofNat pos else 0) :
    UInt8.ofNat (wbyte w (o - (B + 32))) = (P ++ adrs typ e 0 pos).getD (o - B) 0 := by
  have hb := buf_hi P hP typ e pos (o - (B + 32)) (by omega) hpos
  rw [show 32 + (o - (B + 32)) = o - B by omega] at hb
  rw [hb, hw _ (by omega)]

/-- **The invariant holds at the head of the loop**, with no ends written. -/
theorem inv_mem261 (ee : ExecutionEnv) (hsz : ee.calldata.size = 1966) :
    Inv (param ee.calldata.toList) (leafIdx ee.calldata.toList) [] (mem261 ee) := by
  have hl : ee.calldata.toList.length = 1966 := by simp [Reasoning.Theory.byteArray_toList_eq, hsz]
  have hP := param_length _ hl
  obtain ⟨c2, c1, c0⟩ := wconst_bytes
  intro o ho
  simp only [prot, List.length_nil, Nat.add_zero] at ho
  unfold mem261 leanXmssVerifier_block_210_memory
  simp only [mb_wword, u256_zero_toNat', show (UInt256.ofNat 32).toNat = 32 from rfl,
    show (UInt256.ofNat 80).toNat = 80 from rfl, show (UInt256.ofNat 112).toNat = 112 from rfl,
    show (UInt256.ofNat 160).toNat = 160 from rfl, show (UInt256.ofNat 192).toNat = 192 from rfl,
    show (UInt256.ofNat 240).toNat = 240 from rfl, show (UInt256.ofNat 272).toNat = 272 from rfl,
    Nat.zero_add, Nat.sub_zero]
  unfold expB
  rcases ho with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
  · by_cases h32 : o < 32
    · simp (disch := omega) only [if_pos, if_neg]; exact w0_byte _ hl _ _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 0 _ 2 0 o (by omega) (by omega) (by norm_num) _ (fun t ht => by rw [c2 t ht]; rfl)
  · by_cases h32 : o < 112
    · simp (disch := omega) only [if_pos, if_neg]; exact w0_byte _ hl _ _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 0 _ 1 80 o (by omega) (by omega) (by norm_num) _ (fun t ht => by rw [c1 t ht]; rfl)
  · by_cases h32 : o < 192
    · simp (disch := omega) only [if_pos, if_neg]; exact w0_byte _ hl _ _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 0 _ 0 160 o (by omega) (by omega) (by norm_num) _ (fun t ht => by
        rw [c0 t (by omega)]; split_ifs <;> rfl)
  · by_cases h32 : o < 272
    · simp (disch := omega) only [if_pos, if_neg]; exact wleaf_byte _ hl _ (by omega)
    · simp (disch := omega) only [if_pos, if_neg]
      exact hi_byte _ hP 1 _ 0 240 o (by omega) (by omega) (by norm_num) _ (fun t ht => by
        rw [c0 t (by omega)]; split_ifs <;> rfl)

end Benchmarks.LeanXMSS
