import Benchmarks.LeanXMSS.TracePass

/-!
# The EVM trace, part 4: the leaf, the authentication path and the final check (pc 595–698)

* `read_leaf`: the leaf hash of pc 595 reads `P ‖ A(1, e, 0, 0) ‖ ends`.
* `path_read`: each of the 32 rounds of pc 616 reads `P ‖ A(2, 0, lvl + 1, e >> lvl + 1) ‖ children`;
  bytes `0 .. 31` (`Hdr`) are written once, by pc 595.
* `shr_xor_zero_iff`: the test of pc 678 compares the top 18 bytes of two words.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Benchmarks.LeanXMSS.Model
open leanXmssVerifierBlocks

namespace Benchmarks.LeanXMSS

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem uxor_toNat (a b : UInt256) : (UInt256.xor a b).toNat = a.toNat ^^^ b.toNat := by
  show (a.val.val ^^^ b.val.val) % UInt256.size = _
  apply Nat.mod_eq_of_lt
  have ha : a.val.val < 2 ^ 256 := a.val.isLt
  have hb : b.val.val < 2 ^ 256 := b.val.isLt
  exact Nat.xor_lt_two_pow ha hb

-- LIBRARY CANDIDATE: Reasoning.Memory (base-256 extensionality)
theorem nat_ext256 : ∀ (k X Y : Nat), X < 256 ^ k → Y < 256 ^ k →
    (∀ j < k, X / 256 ^ j % 256 = Y / 256 ^ j % 256) → X = Y
  | 0, X, Y, hX, hY, _ => by simp at hX hY; omega
  | k + 1, X, Y, hX, hY, h => by
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    rw [pow_succ] at hX hY
    have ih := nat_ext256 k (X / 256) (Y / 256) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hX))
      (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hY))
      (fun j hj => by
        have hh := h (j + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hh)
    omega

theorem wbyte_top (w : UInt256) (j : Nat) (hj : j < 18) :
    wbyte w j = w.toNat / 2 ^ 112 / 256 ^ (17 - j) % 256 := by
  unfold wbyte
  rw [Nat.div_div_eq_div_mul, show 31 - j = 14 + (17 - j) by omega, pow_add,
    show (256 : Nat) ^ 14 = 2 ^ 112 by norm_num]

theorem top_lt (w : UInt256) : w.toNat / 2 ^ 112 < 256 ^ 18 :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le (toNat_lt_256pow w) (by norm_num))

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
/-- Two words agree on their top 18 bytes. -/
theorem top_eq_iff {a b : UInt256} {A B : Bytes} (ha : wtop a A) (hb : wtop b B) (hA : A.length = 18)
    (hB : B.length = 18) : a.toNat / 2 ^ 112 = b.toNat / 2 ^ 112 ↔ A = B := by
  constructor
  · intro h
    apply List.ext_getElem (by rw [hA, hB])
    intro j h1 h2
    have hj : j < 18 := by omega
    have e : A.getD j 0 = B.getD j 0 := by
      apply UInt8.toNat_inj.mp
      rw [ha j hj, hb j hj, wbyte_top _ _ hj, wbyte_top _ _ hj, h]
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
  · rintro rfl
    apply nat_ext256 18 _ _ (top_lt a) (top_lt b)
    intro j hj
    have e1 := wbyte_top a (17 - j) (by omega)
    have e2 := wbyte_top b (17 - j) (by omega)
    rw [show 17 - (17 - j) = j by omega] at e1 e2
    rw [← e1, ← e2, ← ha _ (by omega), ← hb _ (by omega)]

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem shr_xor_zero_iff {a b : UInt256} {A B : Bytes} (ha : wtop a A) (hb : wtop b B)
    (hA : A.length = 18) (hB : B.length = 18) :
    UInt256.shiftRight (UInt256.xor a b) (UInt256.ofNat 112) = UInt256.ofNat 0 ↔ A = B := by
  rw [← top_eq_iff ha hb hA hB]
  have key : (UInt256.shiftRight (UInt256.xor a b) (UInt256.ofNat 112)).toNat =
      a.toNat / 2 ^ 112 ^^^ b.toNat / 2 ^ 112 := by
    rw [shiftRight_toNat _ _ (by norm_num), uxor_toNat, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  constructor
  · intro h
    have h' := congrArg UInt256.toNat h
    rw [key, u256_toNat_lit _ (by norm_num)] at h'
    exact Nat.xor_eq_zero_iff.mp h'
  · intro h
    apply u256_inj
    rw [key, h, Nat.xor_self, u256_toNat_lit _ (by norm_num)]


/-! ## The leaf -/

theorem read_leaf {P : Bytes} {e : Nat} {E : Bytes} {m : ByteArray} (h : Inv P e E m) (hP : P.length = 18)
    (hE : E.length = 1296) : m.readWithPadding 240 1336 = bs (P ++ adrs 1 e 0 0 ++ E) := by
  apply read_eq_bs _ _ _ _ (by simp [adrs, be_length, hP, hE])
  intro o ho
  rw [h (240 + o) (by unfold prot; omega), getD_app, List.length_append, hP,
    show (adrs 1 e 0 0).length = 22 by simp [adrs, be_length]]
  unfold expB
  simp (disch := omega) only [if_neg]
  by_cases h40 : o < 40
  · rw [if_pos (by omega), if_pos (by omega), show 240 + o - 240 = o by omega]
  · rw [if_neg (by omega), if_neg (by omega), show 240 + o - 280 = o - (18 + 22) by omega]

/-! ## The authentication path -/

/-- Bytes `0 .. 31` of the path buffer: `P ‖ A(2, 0, ·, ·)` up to its key pair. -/
def Hdr (P : Bytes) (m : ByteArray) : Prop := ∀ o < 32, mb m o = (P ++ adrs 2 0 0 0).getD o 0

/-- The sibling at level `lvl`. -/
abbrev pathSib (C : Bytes) (lvl : Nat) : Bytes := sl C (1390 + 18 * lvl) (1390 + 18 * lvl + 18)

theorem hdr595 (ee : ExecutionEnv) (hsz : ee.calldata.size = 1966) (mem : ByteArray) :
    Hdr (param ee.calldata.toList) (leanXmssVerifier_block_595_memory (mem := mem) (x4 := pW ee)) := by
  have hl := calldata_len ee hsz
  have k33 : ∀ t < 32, wbyte (UInt256.ofNat 8589934592) t = if t = 27 then 2 else 0 := by
    unfold wbyte; decide +kernel
  intro t ht
  unfold leanXmssVerifier_block_595_memory
  rw [mb_wword, u256_zero_toNat', if_pos (by omega), Nat.sub_zero, wbyte_lor, k33 t ht,
    wbyte_shl _ 112 14 t rfl (by norm_num) ht, bufL_getD _ (param_length _ hl) _ _ _ _ _ (by omega),
    show (UInt256.ofNat 4).toNat = 4 from rfl]
  by_cases h18 : t < 18
  · rw [if_neg (by omega), if_pos (by omega), if_pos h18, Nat.zero_or, u8_cdl _ _ _ (by omega)]
    unfold param
    rw [getD_sl, if_pos (by omega), show 4 + (t + 14) = 18 + t by omega]
  · rw [if_neg (show ¬ t + 14 < 32 by omega), if_neg h18, Nat.or_zero]
    by_cases h27 : t = 27
    · subst h27; rfl
    · rw [if_neg h27]
      split_ifs <;> first | rfl | omega | simp

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem mul_lit (a b : Nat) (ha : a < 10000) (hb : b < 10000) (h : a * b < 10000) :
    UInt256.mul (UInt256.ofNat a) (UInt256.ofNat b) = UInt256.ofNat (a * b) := by
  apply u256_inj
  change (UInt256.ofNat a * UInt256.ofNat b).toNat = _
  rw [umul_toNat _ _ (by rw [lit_toNat _ ha, lit_toNat _ hb]; exact lt_size _ h),
    lit_toNat _ ha, lit_toNat _ hb, lit_toNat _ h]

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem shr1_lit (n : Nat) (hn : n < 2 ^ 32) :
    UInt256.shiftRight (UInt256.ofNat n) (UInt256.ofNat 1) = UInt256.ofNat (n / 2) := by
  apply u256_inj
  have h1 : n < 2 ^ 256 := lt_of_lt_of_le hn (by norm_num)
  rw [shiftRight_toNat _ _ (by norm_num), u256_toNat_lit _ h1, u256_toNat_lit _ (by omega), pow_one]

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem land1_lit (n : Nat) (hn : n < 2 ^ 32) :
    UInt256.land (UInt256.ofNat 1) (UInt256.ofNat n) = UInt256.ofNat (n % 2) := by
  apply u256_inj
  have h1 : n < 2 ^ 256 := lt_of_lt_of_le hn (by norm_num)
  rw [uland_toNat, u256_toNat_lit _ h1, u256_toNat_lit _ (by norm_num),
    u256_toNat_lit _ (by omega), Nat.one_and_eq_mod_two]

/-- The bytes `32 .. 39` of the path buffer: `BE_4(a) ‖ BE_4(b)`. -/
theorem w1_byte (P : Bytes) (hP : P.length = 18) (a b t : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (ht : t < 8) :
    UInt8.ofNat (wbyte (UInt256.lor (UInt256.shiftLeft (UInt256.ofNat a) (UInt256.ofNat 224))
      (UInt256.shiftLeft (UInt256.ofNat b) (UInt256.ofNat 192))) t) = (P ++ adrs 2 0 a b).getD (32 + t) 0 := by
  have ha' : a < 2 ^ 256 := lt_of_lt_of_le ha (by norm_num)
  have hb' : b < 2 ^ 256 := lt_of_lt_of_le hb (by norm_num)
  rw [wbyte_lor, wbyte_shl _ 224 28 t rfl (by norm_num) (by omega),
    wbyte_shl _ 192 24 t rfl (by norm_num) (by omega),
    bufL_getD _ hP _ _ _ _ _ (by omega), wbyte_ofNat _ _ ha', wbyte_ofNat _ _ hb']
  by_cases h4 : t < 4
  · simp (disch := omega) only [if_pos, if_neg]
    rw [show 31 - (t + 24) = 7 - t by omega, div_big _ _ hb (by omega), Nat.zero_mod, Nat.or_zero,
      u8_ofNat_mod, show 31 - (t + 28) = 35 - (32 + t) by omega]
  · simp (disch := omega) only [if_pos, if_neg]
    rw [Nat.zero_or, show 31 - (t + 24) = 39 - (32 + t) by omega, u8_ofNat_mod]

/-- Children of a node: the sibling goes left when the index is odd. -/
abbrev kids (n : Nat) (node sib : Bytes) : Bytes := if n % 2 = 1 then sib ++ node else node ++ sib

/-- **The read of a path round** (pc 616) and the header it keeps. -/
theorem path_read (ee : ExecutionEnv) (hsz : ee.calldata.size = 1966) {P : Bytes} (hP : P.length = 18)
    {m : ByteArray} (hm : Hdr P m) (lvl n : Nat) (hlvl : lvl < 32) (hn : n < 2 ^ 32) (node : UInt256)
    (nt : Bytes) (hv : wtop node nt) (hvl : nt.length = 18) :
    (leanXmssVerifier_block_616_taken_memory (ee := ee) (mem := m) (x0 := UInt256.ofNat (lvl + 1))
        (x1 := UInt256.ofNat n) (x2 := node)).readWithPadding 0 76 =
      bs (P ++ adrs 2 0 (lvl + 1) (n / 2) ++ kids n nt (pathSib ee.calldata.toList lvl)) ∧
    Hdr P (leanXmssVerifier_block_616_taken_memory (ee := ee) (mem := m) (x0 := UInt256.ofNat (lvl + 1))
        (x1 := UInt256.ofNat n) (x2 := node)) := by
  have hl := calldata_len ee hsz
  have hA : (UInt256.ofNat 1372 + UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat (lvl + 1))).toNat =
      1390 + 18 * lvl := by
    rw [mul_lit _ _ (by omega) (by omega) (by omega), add_lit _ _ (by omega), lit_toNat _ (by omega)]; ring
  have hsrc : 1390 + 18 * lvl + 18 ≤ ee.calldata.size := by omega
  have hw1 : ∀ t < 8, UInt8.ofNat (wbyte (UInt256.lor (UInt256.shiftLeft (UInt256.ofNat (lvl + 1)) (UInt256.ofNat 224))
      (UInt256.shiftLeft (UInt256.shiftRight (UInt256.ofNat n) (UInt256.ofNat 1)) (UInt256.ofNat 192))) t) =
      (P ++ adrs 2 0 (lvl + 1) (n / 2)).getD (32 + t) 0 := by
    intro t ht; rw [shr1_lit _ hn]; exact w1_byte P hP _ _ t (by omega) (by omega) ht
  have hlen : (adrs 2 0 (lvl + 1) (n / 2)).length = 22 := by simp [adrs, be_length]
  have hsl : (pathSib ee.calldata.toList lvl).length = 18 := by
    rw [sl_length' _ _ _ (by omega)]; omega
  have hsib : ∀ j < 18, mb ee.calldata (1390 + 18 * lvl + j) = (pathSib ee.calldata.toList lvl).getD j 0 := by
    intro j hj; rw [getD_sl, if_pos (by omega), mb_eq_getD]
  have hhdr : ∀ o < 32, (P ++ adrs 2 0 (lvl + 1) (n / 2)).getD o 0 = (P ++ adrs 2 0 0 0).getD o 0 := by
    intro o ho
    rw [bufL_getD _ hP _ _ _ _ _ (by omega), bufL_getD _ hP _ _ _ _ _ (by omega)]
    split_ifs <;> rfl
  unfold leanXmssVerifier_block_616_taken_memory
  rw [land1_lit _ hn]
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · rw [hpar, show (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 0))).toNat = 40
        from rfl, show (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 0))).toNat = 58
        from rfl, hA, show (UInt256.ofNat 32).toNat = 32 from rfl, show (UInt256.ofNat 18).toNat = 18 from rfl]
    refine ⟨?_, ?_⟩
    · apply read_eq_bs _ _ _ _ (by simp [hP, hlen, hvl, hsl, kids, hpar])
      intro o ho
      simp only [kids, hpar, show ¬ (0 : Nat) = 1 by omega, if_false]
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword, Nat.zero_add,
        ← List.append_assoc, getD_app, List.length_append, List.length_append, hP, hlen, hvl, getD_app,
        List.length_append, hP, hlen]
      by_cases h58 : 58 ≤ o
      · simp (disch := omega) only [if_pos, if_neg]
        rw [hsib _ (by omega)]
      · by_cases h40 : 40 ≤ o
        · simp (disch := omega) only [if_pos, if_neg]
          rw [wtop_u8 hv _ (by omega)]
        · by_cases h32 : 32 ≤ o
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hw1 (o - 32) (by omega), show 32 + (o - 32) = o by omega]
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hm o (by omega), hhdr o (by omega)]
    · intro o ho
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword]
      simp (disch := omega) only [if_neg]
      exact hm o ho
  · rw [hpar, show (UInt256.xor (UInt256.ofNat 40) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 1))).toNat = 58
        from rfl, show (UInt256.xor (UInt256.ofNat 58) (UInt256.mul (UInt256.ofNat 18) (UInt256.ofNat 1))).toNat = 40
        from rfl, hA, show (UInt256.ofNat 32).toNat = 32 from rfl, show (UInt256.ofNat 18).toNat = 18 from rfl]
    refine ⟨?_, ?_⟩
    · apply read_eq_bs _ _ _ _ (by simp [hP, hlen, hvl, hsl, kids, hpar])
      intro o ho
      simp only [kids, hpar, if_true]
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword, Nat.zero_add,
        ← List.append_assoc, getD_app, List.length_append, List.length_append, hP, hlen, hsl, getD_app,
        List.length_append, hP, hlen]
      by_cases h58 : 58 ≤ o
      · simp (disch := omega) only [if_pos, if_neg]
        rw [wtop_u8 hv _ (by omega)]
      · by_cases h40 : 40 ≤ o
        · simp (disch := omega) only [if_pos, if_neg]
          rw [hsib _ (by omega)]
        · by_cases h32 : 32 ≤ o
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hw1 (o - 32) (by omega), show 32 + (o - 32) = o by omega]
          · simp (disch := omega) only [if_pos, if_neg]
            rw [hm o (by omega), hhdr o (by omega)]
    · intro o ho
      rw [mb_write _ _ _ _ _ _ hsrc, mb_wword, mb_wword]
      simp (disch := omega) only [if_neg]
      exact hm o ho

theorem fold_length (P : Bytes) (e : Nat) (node path : Bytes) (hn : node.length = 18) (k : Nat) :
    (fold P e node path k).length = 18 := by
  cases k with
  | zero => exact hn
  | succ k => exact th_length _ _ _

theorem theLeaf_length (C : Bytes) : (theLeaf C).length = 18 := th_length _ _ _

/-- The step of `fold` as the read of `path_read`. -/
theorem fold_succ_eq (C : Bytes) (lvl : Nat) (hlvl : lvl < 32) :
    fold (param C) (leafIdx C) (theLeaf C) (sl C 1390 1966) (lvl + 1) =
      (kec (param C ++ adrs 2 0 (lvl + 1) (leafIdx C / 2 ^ lvl / 2) ++
        kids (leafIdx C / 2 ^ lvl) (fold (param C) (leafIdx C) (theLeaf C) (sl C 1390 1966) lvl)
          (pathSib C lvl))).take 18 := by
  rw [fold, parent, th, Nat.div_div_eq_div_mul, ← pow_succ, sl_sl _ _ _ _ _ (by omega) (by omega),
    show 1390 + (18 * lvl + 18) = 1390 + 18 * lvl + 18 by ring]

theorem ret_one (mem : ByteArray) :
    ((UInt256.ofNat 1).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding
      (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat = bs (be 32 1) := by
  rw [u256_zero_toNat', show (UInt256.ofNat 32).toNat = 32 from rfl]
  apply read_eq_bs _ _ _ _ (be_length _ _)
  intro j hj
  rw [mb_wword, if_pos (by omega), Nat.zero_add, Nat.sub_zero, getD_be _ _ _ hj, wbyte_ofNat _ _ (by norm_num),
    u8_ofNat_mod]

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- The authentication path (pc 616), after `lvl` of its 32 rounds. -/
theorem path_loop (hsz : ee.calldata.size = 1966) {m0 : ByteArray} {node0 : UInt256}
    (hm0 : Hdr (cP ee) m0) (hn0 : wtop node0 (theLeaf ee.calldata.toList))
    (h0 : Reach fork ee g s0 σ 616 [UInt256.ofNat 1, eW ee, node0] m0) (lvl : Nat) (hlvl : lvl ≤ 32) :
    (lvl < 32 → ∃ m node, Hdr (cP ee) m ∧
      wtop node (fold (cP ee) (cE ee) (theLeaf ee.calldata.toList) (sl ee.calldata.toList 1390 1966) lvl) ∧
      Reach fork ee g s0 σ 616 [UInt256.ofNat (lvl + 1), UInt256.ofNat (cE ee / 2 ^ lvl), node] m) ∧
    (lvl = 32 → ∃ m node, wtop node (reached ee.calldata.toList) ∧
      Reach fork ee g s0 σ 678 [UInt256.ofNat 33, UInt256.ofNat (cE ee / 2 ^ 32), node] m) := by
  have hl := calldata_len ee hsz
  have hP : (cP ee).length = 18 := param_length _ hl
  have he := leafIdx_lt ee.calldata.toList
  induction lvl with
  | zero =>
    refine ⟨fun _ => ⟨m0, node0, hm0, hn0, ?_⟩, fun h => by omega⟩
    simpa only [Nat.zero_add, pow_zero, Nat.div_one] using h0
  | succ lvl ih =>
    obtain ⟨m, node, hm, hw, aw, k, C0, h⟩ := (ih (by omega)).1 (by omega)
    have hn : cE ee / 2 ^ lvl < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) he
    obtain ⟨pr, hdr⟩ := path_read ee hsz hP hm lvl _ (by omega) hn node _ hw
      (fold_length _ _ _ _ (theLeaf_length _) _)
    have hk := wtop_kec (a := (⟨0⟩ : UInt256)) (n := UInt256.ofNat 76) pr
    rw [← fold_succ_eq _ lvl (by omega)] at hk
    have e1 : UInt256.ofNat 1 + UInt256.ofNat (lvl + 1) = UInt256.ofNat (lvl + 1 + 1) := by
      rw [add_lit _ _ (by omega)]; congr 1; ring
    have e2 : UInt256.shiftRight (UInt256.ofNat (cE ee / 2 ^ lvl)) (UInt256.ofNat 1) =
        UInt256.ofNat (cE ee / 2 ^ (lvl + 1)) := by
      rw [shr1_lit _ hn, Nat.div_div_eq_div_mul, ← pow_succ]
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hc : UInt256.xor (UInt256.ofNat 33) (UInt256.ofNat 1 + UInt256.ofNat (lvl + 1)) ≠ UInt256.ofNat 0 := by
        intro hx
        have hh := congrArg UInt256.toNat (u256_xor_eq_zero hx)
        rw [e1, lit_toNat _ (by omega), lit_toNat _ (by omega)] at hh; omega
      obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_616_taken_packed (by simp) hc h
      have hst : leanXmssVerifier_block_616_taken_stack (ee := ee) (mem := m) (x0 := UInt256.ofNat (lvl + 1))
          (x1 := UInt256.ofNat (cE ee / 2 ^ lvl)) (x2 := node) (R := []) =
          [UInt256.ofNat (lvl + 1 + 1), UInt256.ofNat (cE ee / 2 ^ (lvl + 1)),
            keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (leanXmssVerifier_block_616_taken_memory (ee := ee)
              (mem := m) (x0 := UInt256.ofNat (lvl + 1)) (x1 := UInt256.ofNat (cE ee / 2 ^ lvl)) (x2 := node))] := by
        unfold leanXmssVerifier_block_616_taken_stack
        simp only [List.cons.injEq]
        exact ⟨e1, e2, rfl, trivial⟩
      rw [hst] at h'
      exact ⟨_, _, hdr, hk, aw', k', C', h'⟩
    · obtain rfl : lvl = 31 := by omega
      have hc : UInt256.xor (UInt256.ofNat 33) (UInt256.ofNat 1 + UInt256.ofNat (31 + 1)) = UInt256.ofNat 0 := by
        rw [e1]; exact u256_xor_self _
      obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_616_fallthrough_packed (by simp) hc h
      have hst : leanXmssVerifier_block_616_fallthrough_stack (ee := ee) (mem := m) (x0 := UInt256.ofNat (31 + 1))
          (x1 := UInt256.ofNat (cE ee / 2 ^ 31)) (x2 := node) (R := []) =
          [UInt256.ofNat 33, UInt256.ofNat (cE ee / 2 ^ 32),
            keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 76) (leanXmssVerifier_block_616_taken_memory (ee := ee)
              (mem := m) (x0 := UInt256.ofNat (31 + 1)) (x1 := UInt256.ofNat (cE ee / 2 ^ 31)) (x2 := node))] := by
        unfold leanXmssVerifier_block_616_fallthrough_stack
        simp only [List.cons.injEq]
        exact ⟨e1, e2, rfl, trivial⟩
      rw [hst] at h'
      exact ⟨_, _, hk, aw', k', C', h'⟩

/-- **The tail of the trace**, from the end of the chain loop (pc 595): accept when the path
reaches the root of the key, revert otherwise. -/
theorem trace_tail (hsz : ee.calldata.size = 1966) {m : ByteArray}
    (hm : Inv (cP ee) (cE ee) (cEnds ee 72) m)
    (hr : Reach fork ee g s0 σ 595 [UInt256.ofNat 72, UInt256.ofNat 1296, kwD ee, eW ee, pW ee] m) :
    (reached ee.calldata.toList = pkRoot ee.calldata.toList →
      ∃ mem, RDret fork leanXmssVerifierBytecode g s0 σ
        (((UInt256.ofNat 1).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32).readWithPadding
          (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) ∧
    (reached ee.calldata.toList ≠ pkRoot ee.calldata.toList → RDrev fork leanXmssVerifierBytecode g s0) := by
  have hl := calldata_len ee hsz
  have hP : (cP ee).length = 18 := param_length _ hl
  obtain ⟨aw, k, C0, h⟩ := hr
  obtain ⟨aw1, k1, C1, h1⟩ := leanXmssVerifier_block_595_packed (by simp) h
  unfold leanXmssVerifier_block_595_stack at h1
  have hleaf : wtop (keccakWord (UInt256.ofNat 240) (UInt256.ofNat 1336) m) (theLeaf ee.calldata.toList) :=
    wtop_kec (by rw [lit_toNat _ (by norm_num), lit_toNat _ (by norm_num)]
                 exact read_leaf hm hP (ends_length _ _ _ _ (cV_len ee hsz) 72 le_rfl))
  obtain ⟨m', node, hw, aw2, k2, C2, h2⟩ :=
    (path_loop hsz (hdr595 ee hsz m) hleaf ⟨aw1, k1, C1, h1⟩ 32 le_rfl).2 rfl
  have hroot : wtop (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32))
      (pkRoot ee.calldata.toList) := wtop_cdlw ee 0
  have hiff := shr_xor_zero_iff hroot hw (sl_length' _ _ _ (by omega)) (th_length _ _ _)
  refine ⟨fun hacc => ?_, fun hrej => ?_⟩
  · obtain ⟨aw3, k3, C3, h3⟩ := leanXmssVerifier_block_678_fallthrough_packed (by simp) (hiff.mpr hacc.symm) h2
    exact ⟨_, leanXmssVerifier_block_690 (by simp [leanXmssVerifier_block_678_fallthrough_stack]) h3⟩
  · obtain ⟨aw3, k3, C3, h3⟩ := leanXmssVerifier_block_678_taken_packed (by simp)
      (fun hc => hrej (hiff.mp hc).symm) h2
    exact leanXmssVerifier_block_698 (by simp [leanXmssVerifier_block_678_taken_stack]) h3

end

end Benchmarks.LeanXMSS
