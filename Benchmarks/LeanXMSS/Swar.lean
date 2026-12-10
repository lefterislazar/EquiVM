import Benchmarks.LeanXMSS.Model

/-!
# The codeword check of the bytecode (pc 123–209)

The bytecode sums the 72 two-bit digits of the 18-byte digest in parallel (SWAR): pairs of digits
under `0x33…33`, nibbles under `0x0f…0f`, then the product by `0x01…01` puts the sum of the 18
bytes in byte 14 of the word.  `codeword_iff` proves that this byte is `147` exactly when
`digitSum` of the digest is `147`.

All of it is contract-independent arithmetic on little-endian byte lists (`ofB`).
-- LIBRARY CANDIDATE: Reasoning.WordArithmetic (SWAR byte sums)
-/

namespace Benchmarks.LeanXMSS.Swar

open Ethereum Benchmarks.LeanXMSS Benchmarks.LeanXMSS.Model

/-- The little-endian value of a list of bytes. -/
def ofB : List Nat → Nat
  | [] => 0
  | n :: ns => n + 256 * ofB ns

theorem land_split (a c X Y : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * X) &&& (c + 256 * Y) = (a &&& c) + 256 * (X &&& Y) := by
  have h1 : a + 256 * X = X <<< 8 ||| a := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using ha)]; simp [Nat.shiftLeft_eq]; ring
  have h2 : c + 256 * Y = Y <<< 8 ||| c := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hc)]; simp [Nat.shiftLeft_eq]; ring
  have h3 : (a &&& c) + 256 * (X &&& Y) = (X &&& Y) <<< 8 ||| (a &&& c) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by
      have := Nat.and_le_left (n := a) (m := c); simp; omega)]; simp [Nat.shiftLeft_eq]; ring
  rw [h1, h2, h3]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : 8 ≤ i
  · have ta : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
      calc (256:Nat) = 2^8 := by norm_num
        _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi))
    have tc : c.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
      calc (256:Nat) = 2^8 := by norm_num
        _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi))
    simp [ta, tc, hi]
  · simp [hi]


theorem ofB_lt (ns : List Nat) (h : ∀ n ∈ ns, n < 256) : ofB ns < 256 ^ ns.length := by
  induction ns with
  | nil => simp [ofB]
  | cons n ns ih =>
    have hn := h n (by simp)
    have := ih (fun m hm => h m (by simp [hm]))
    simp only [ofB, List.length_cons, pow_succ]; nlinarith

/-- A number below `256^k` is its `k` little-endian bytes. -/
theorem ofB_bytes (k N : Nat) (h : N < 256 ^ k) :
    ofB ((List.range k).map fun b => N / 256 ^ b % 256) = N := by
  induction k generalizing N with
  | zero => simp at h; simp [ofB, h]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [ofB, pow_zero, Nat.div_one]
    have e : ((fun b => N / 256 ^ b % 256) ∘ Nat.succ) = fun b => (N / 256) / 256 ^ b % 256 := by
      funext b; simp [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [e, ih (N / 256) (by rw [pow_succ] at h; omega)]
    omega

theorem ofB_land (ns : List Nat) (m : Nat) (hm : m < 256) (h : ∀ n ∈ ns, n < 256) :
    ofB ns &&& ofB (List.replicate ns.length m) = ofB (ns.map (· &&& m)) := by
  induction ns with
  | nil => simp [ofB]
  | cons n ns ih =>
    simp only [List.length_cons, List.replicate_succ, ofB, List.map_cons]
    rw [land_split _ _ _ _ (h n (by simp)) hm, ih (fun x hx => h x (by simp [hx]))]

theorem shr2_split (n X : Nat) : (n + 256 * X) >>> 2 = (n / 4 + 64 * (X % 4)) + 256 * (X >>> 2) := by
  simp only [Nat.shiftRight_eq_div_pow]; omega

theorem shr4_split (n X : Nat) : (n + 256 * X) >>> 4 = (n / 16 + 16 * (X % 16)) + 256 * (X >>> 4) := by
  simp only [Nat.shiftRight_eq_div_pow]; omega

theorem fin_shr2 : ∀ n < 256, ∀ r < 4, (n / 4 + 64 * r) &&& 0x33 = (n >>> 2) &&& 0x33 := by decide +kernel

theorem ofB_shr2_land (ns : List Nat) (h : ∀ n ∈ ns, n < 256) :
    (ofB ns >>> 2) &&& ofB (List.replicate ns.length 0x33) = ofB (ns.map fun n => (n >>> 2) &&& 0x33) := by
  induction ns with
  | nil => simp [ofB]
  | cons n ns ih =>
    have hn := h n (by simp)
    simp only [List.length_cons, List.replicate_succ, ofB, List.map_cons]
    rw [shr2_split, land_split _ _ _ _ (by omega) (by norm_num), ih (fun x hx => h x (by simp [hx])),
      fin_shr2 n hn _ (Nat.mod_lt _ (by norm_num))]

theorem ofB_add (ns : List Nat) (f g : Nat → Nat) (h : ∀ n ∈ ns, f n + g n < 256) :
    ofB (ns.map f) + ofB (ns.map g) = ofB (ns.map fun n => f n + g n) := by
  induction ns with
  | nil => simp [ofB]
  | cons n ns ih =>
    simp only [ofB, List.map_cons]
    have := ih (fun x hx => h x (by simp [hx])); omega

def nib (a : Nat) : Prop := a < 256 ∧ a / 16 ≤ 6 ∧ a % 16 ≤ 6

theorem fin_nib : ∀ a < 256, ∀ r < 7, a / 16 ≤ 6 → a % 16 ≤ 6 →
    (a / 16 + a + 16 * r) &&& 0x0f = a / 16 + a % 16 := by decide +kernel

theorem ofB_mod16 (as : List Nat) (h : ∀ a ∈ as, nib a) : ofB as % 16 ≤ 6 := by
  cases as with
  | nil => simp [ofB]
  | cons a as => have := h a (by simp); simp only [ofB, nib] at *; omega

theorem ofB_fold (as : List Nat) (h : ∀ a ∈ as, nib a) :
    ((ofB as >>> 4) + ofB as) &&& ofB (List.replicate as.length 0x0f) =
      ofB (as.map fun a => a / 16 + a % 16) := by
  induction as with
  | nil => simp [ofB]
  | cons a as ih =>
    have ha := h a (by simp)
    have hr := ofB_mod16 as (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.replicate_succ, ofB, List.map_cons]
    unfold nib at ha
    rw [shr4_split, show a / 16 + 16 * (ofB as % 16) + 256 * (ofB as >>> 4) + (a + 256 * ofB as) =
      (a / 16 + a + 16 * (ofB as % 16)) + 256 * ((ofB as >>> 4) + ofB as) by ring,
      land_split _ _ _ _ (by omega) (by norm_num), ih (fun x hx => h x (by simp [hx])),
      fin_nib a ha.1 _ (by omega) ha.2.1 ha.2.2]


def ones (k : Nat) : Nat := ofB (List.replicate k 1)

theorem ones_succ' (k : Nat) : ones (k + 1) = ones k + 256 ^ k := by
  induction k with
  | zero => simp [ones, ofB]
  | succ k ih =>
    simp only [ones, List.replicate_succ, ofB] at ih ⊢
    rw [pow_succ]; linarith

/-- Running sums from `c`. -/
def pre (c : Nat) : List Nat → List Nat
  | [] => []
  | s :: ss => (c + s) :: pre (c + s) ss

theorem mod_split (a Y m : Nat) (ha : a < 256) (hm : 0 < m) :
    (a + 256 * Y) % (256 * m) = a + 256 * (Y % m) := by
  have hd := Nat.div_add_mod Y m
  have hr := Nat.mod_lt Y hm
  rw [show a + 256 * Y = (a + 256 * (Y % m)) + (256 * m) * (Y / m) by
    conv_lhs => rw [← hd]
    ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]

theorem mul_ones_step (a X k : Nat) (ha : a < 256) :
    (a + 256 * X) * ones (k + 1) % 256 ^ (k + 1) = a + 256 * ((a + X) * ones k % 256 ^ k) := by
  have e1 : ones (k + 1) = 1 + 256 * ones k := by simp [ones, List.replicate_succ, ofB]
  have e2 : (a + 256 * X) * ones (k + 1) = a + 256 * ((a + X) * ones k + X * 256 ^ k) := by
    rw [e1]; have := ones_succ' k; rw [e1] at this
    nlinarith [this]
  rw [e2, pow_succ, Nat.mul_comm (256 ^ k) 256, mod_split _ _ _ ha (by positivity),
    Nat.add_mul_mod_self_right]

theorem pre_mul (ss : List Nat) (c : Nat) (h : ∀ t ∈ pre c ss, t < 256) :
    (c + ofB ss) * ones ss.length % 256 ^ ss.length = ofB (pre c ss) := by
  induction ss generalizing c with
  | nil => simp [ones, ofB, pre]
  | cons s ss ih =>
    have h0 := h (c + s) (by simp [pre])
    simp only [List.length_cons, ofB, pre]
    rw [show c + (s + 256 * ofB ss) = (c + s) + 256 * ofB ss by ring, mul_ones_step _ _ _ h0,
      ih (c + s) (fun t ht => h t (by simp [pre, ht]))]

theorem ofB_digit (ts : List Nat) (h : ∀ t ∈ ts, t < 256) (b : Nat) :
    ofB ts / 256 ^ b % 256 = ts.getD b 0 := by
  induction ts generalizing b with
  | nil => simp [ofB]
  | cons t ts ih =>
    have ht := h t (by simp)
    cases b with
    | zero => simp [ofB]; omega
    | succ b =>
      simp only [ofB, List.getD_cons_succ]
      rw [← ih (fun x hx => h x (by simp [hx])) b, pow_succ, Nat.mul_comm (256 ^ b) 256,
        ← Nat.div_div_eq_div_mul, show (t + 256 * ofB ts) / 256 = ofB ts by omega]

theorem pre_last (ss : List Nat) (c : Nat) (hs : ss ≠ []) :
    (pre c ss).getD (ss.length - 1) 0 = c + ss.sum := by
  induction ss generalizing c with
  | nil => simp at hs
  | cons s ss ih =>
    cases ss with
    | nil => simp [pre]
    | cons s' ss' =>
      simp only [pre, List.length_cons, List.sum_cons] at ih ⊢
      rw [show ss'.length + 1 + 1 - 1 = (ss'.length + 1 - 1) + 1 by omega, List.getD_cons_succ]
      have := ih (c + s) (by simp)
      rw [this]; ring

theorem pre_le (ss : List Nat) (c : Nat) : ∀ t ∈ pre c ss, t ≤ c + ss.sum := by
  induction ss generalizing c with
  | nil => simp [pre]
  | cons s ss ih =>
    intro t ht
    simp only [pre, List.mem_cons, List.sum_cons] at ht ⊢
    rcases ht with rfl | ht
    · omega
    · have := ih (c + s) t ht; omega

/-- **Byte `k-1` of `ofB ss · 0x0101…01` is the sum of the bytes** when it fits a byte. -/
theorem mul_ones_top (ss : List Nat) (hs : ss ≠ []) (hsum : ss.sum < 256) :
    ofB ss * ones ss.length % 256 ^ ss.length / 256 ^ (ss.length - 1) % 256 = ss.sum := by
  have hpre : ∀ t ∈ pre 0 ss, t < 256 := fun t ht => by have := pre_le ss 0 t ht; omega
  have := pre_mul ss 0 hpre
  rw [Nat.zero_add] at this
  rw [this, ofB_digit _ hpre, pre_last _ _ hs, Nat.zero_add]


theorem mul_ones_top' (ss : List Nat) (hs : ss ≠ []) (hsum : ss.sum < 256) :
    ofB ss * ones ss.length / 256 ^ (ss.length - 1) % 256 = ss.sum := by
  have hn : ss.length - 1 + 1 = ss.length := by
    have := List.length_pos_of_ne_nil hs; omega
  have h : ofB ss * ones ss.length % 256 ^ ss.length / 256 ^ (ss.length - 1) < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', hn]
    exact Nat.mod_lt _ (by positivity)
  rw [← mul_ones_top ss hs hsum, Nat.mod_eq_of_lt h, digit_eq_mod_div, hn]

/-! ## The per-byte functions of the check -/

/-- Pairs of digits: the bytewise value of `(x & 0x33…) + ((x >> 2) & 0x33…)`. -/
def pairs (n : Nat) : Nat := (n &&& 0x33) + ((n >>> 2) &&& 0x33)
/-- The four digits of a byte, summed: the bytewise value after the nibble fold. -/
def quad (n : Nat) : Nat := pairs n / 16 + pairs n % 16
/-- The digit sum of a byte, as `digit` reads it. -/
def ds (n : Nat) : Nat := n / 2 ^ 6 % 4 + n / 2 ^ 4 % 4 + n / 2 ^ 2 % 4 + n / 2 ^ 0 % 4

theorem fin_pairs : ∀ n < 256, nib (pairs n) := by unfold nib pairs; decide +kernel
theorem fin_quad : ∀ n < 256, quad n = ds n ∧ quad n ≤ 12 := by unfold quad pairs ds; decide +kernel
theorem fin_pairs_lt : ∀ n < 256, (n &&& 0x33) + ((n >>> 2) &&& 0x33) < 256 := by decide +kernel

theorem listSum_eq_finset (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem sum_range_four (f : Nat → Nat) (m : Nat) :
    ((List.range (4 * m)).map f).sum =
      ((List.range m).map fun j => f (4 * j) + f (4 * j + 1) + f (4 * j + 2) + f (4 * j + 3)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by ring, List.range_add, List.map_append, List.sum_append, ih]
    simp [List.range_succ]; ring

/-- `digitSum` byte by byte. -/
theorem digitSum_eq (D : Bytes) :
    digitSum D = ((List.range 18).map fun j => ds (D.getD j 0).toNat).sum := by
  unfold digitSum
  rw [show 72 = 4 * 18 by rfl, sum_range_four]
  congr 1

/-! ## The check on the word -/

theorem fin_quad_le : ∀ n < 256, quad n ≤ 12 := fun n h => (fin_quad n h).2

theorem ofNat_toNat_of_lt' (c : Nat) (h : c < 2 ^ 256) : (UInt256.ofNat c).toNat = c :=
  Nat.mod_eq_of_lt (by unfold UInt256.size; omega)

theorem k33 : (UInt256.ofNat 4460149039706124628307143654529672301196083).toNat =
    ofB (List.replicate 18 0x33) := by
  rw [ofNat_toNat_of_lt' _ (by norm_num)]; simp [ofB]
theorem k0f : (UInt256.ofNat 1311808541090036655384454016038138912116495).toNat =
    ofB (List.replicate 18 0x0f) := by
  rw [ofNat_toNat_of_lt' _ (by norm_num)]; simp [ofB]
theorem k01 : (UInt256.ofNat 87453902739335777025630267735875927474433).toNat = ones 18 := by
  rw [ofNat_toNat_of_lt' _ (by norm_num)]; simp [ones, ofB]

/-- The bytes of the top 18 bytes of `w`, little-endian. -/
def topBytes (w : UInt256) : List Nat := (List.range 18).map fun b => w.toNat / 2 ^ 112 / 256 ^ b % 256

theorem topBytes_lt (w : UInt256) : ∀ n ∈ topBytes w, n < 256 := by
  intro n hn; simp only [topBytes, List.mem_map] at hn; obtain ⟨b, -, rfl⟩ := hn; omega

theorem topBytes_len (w : UInt256) : (topBytes w).length = 18 := by simp [topBytes]

theorem ofB_topBytes (w : UInt256) : ofB (topBytes w) = w.toNat / 2 ^ 112 :=
  ofB_bytes 18 _ (by have := toNat_lt_256pow w; omega)

theorem sum_topBytes (w : UInt256) :
    ((topBytes w).map quad).sum = ((List.range 18).map fun j => ds (wbyte w j)).sum := by
  simp only [topBytes, List.map_map]
  rw [listSum_eq_finset, listSum_eq_finset, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  simp only [Function.comp, wbyte]
  rw [(fin_quad _ (by omega)).1, Nat.div_div_eq_div_mul,
    show (2 : Nat) ^ 112 = 256 ^ 14 by norm_num, ← pow_add]
  rw [show 14 + (18 - 1 - j) = 31 - j by omega]

/-- **The codeword check**: byte 14 of the bytecode's word is the digit sum of the top 18 bytes. -/
theorem codeword_byte (w : UInt256) :
    (UInt256.byteAt (UInt256.ofNat 14) (UInt256.mul (UInt256.ofNat 87453902739335777025630267735875927474433) (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 2)))))))).toNat =
      ((List.range 18).map fun j => ds (wbyte w j)).sum := by
  have hlt := topBytes_lt w
  have hsize : (256 : Nat) ^ 18 < UInt256.size := by unfold UInt256.size; norm_num
  -- the pairs
  have hA : ((UInt256.land (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 2)))).toNat
      = ofB ((topBytes w).map pairs) := by
    have h1 := ofB_land (topBytes w) 0x33 (by norm_num) hlt
    have h2 := ofB_shr2_land (topBytes w) hlt
    rw [topBytes_len] at h1 h2
    rw [Reasoning.Theory.uadd_toNat, Reasoning.Theory.uland_toNat, Reasoning.Theory.uland_toNat,
      shiftRight_toNat _ _ (by norm_num), shiftRight_toNat _ _ (by norm_num),
      shiftRight_toNat _ _ (by norm_num), k33, ← ofB_topBytes, h1,
      Nat.land_comm (ofB (List.replicate 18 0x33)), ← Nat.shiftRight_eq_div_pow, h2,
      ofB_add _ _ _ (fun n hn => fin_pairs_lt n (hlt n hn))]
    apply Nat.mod_eq_of_lt
    refine lt_trans (lt_of_lt_of_le (ofB_lt _ ?_) ?_) hsize
    · intro a ha; simp only [List.mem_map] at ha; obtain ⟨n, hn, rfl⟩ := ha
      exact fin_pairs_lt n (hlt n hn)
    · simp [topBytes_len]
  have hnib : ∀ a ∈ (topBytes w).map pairs, nib a := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨n, hn, rfl⟩ := ha; exact fin_pairs n (hlt n hn)
  have hq : ∀ q ∈ (topBytes w).map quad, q ≤ 12 := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨n, hn, rfl⟩ := ha; exact fin_quad_le n (hlt n hn)
  have hB : (UInt256.land (UInt256.ofNat 1311808541090036655384454016038138912116495) ((UInt256.shiftRight ((UInt256.land (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 2)))) (UInt256.ofNat 4)) + ((UInt256.land (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 4460149039706124628307143654529672301196083)) + (UInt256.land (UInt256.ofNat 4460149039706124628307143654529672301196083) (UInt256.shiftRight (UInt256.shiftRight w (UInt256.ofNat 112)) (UInt256.ofNat 2)))))).toNat
      = ofB ((topBytes w).map quad) := by
    rw [Reasoning.Theory.uland_toNat, Reasoning.Theory.uadd_toNat, shiftRight_toNat _ _ (by norm_num),
      hA, k0f, Nat.land_comm]
    have hAl : ofB ((topBytes w).map pairs) / 2 ^ 4 + ofB ((topBytes w).map pairs) < UInt256.size := by
      have := ofB_lt ((topBytes w).map pairs) (fun a ha => (hnib a ha).1)
      simp only [List.length_map, topBytes_len] at this
      have h2 : 2 * 256 ^ 18 < UInt256.size := by unfold UInt256.size; norm_num
      omega
    rw [Nat.mod_eq_of_lt hAl, ← Nat.shiftRight_eq_div_pow,
      show 18 = ((topBytes w).map pairs).length by simp [topBytes_len], ofB_fold _ hnib, List.map_map]
    rfl
  rw [byteAt_toNat _ _ (by norm_num), wbyte, Reasoning.Theory.u256_mul_toNat, hB, k01,
    show UInt256.size = 256 ^ 32 by rfl, show 31 - 14 = 17 by rfl, digit_eq_mod_div,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (by norm_num)), ← digit_eq_mod_div, Nat.mul_comm,
    show 18 = ((topBytes w).map quad).length by simp [topBytes_len],
    show 17 = ((topBytes w).map quad).length - 1 by simp [topBytes_len],
    mul_ones_top' _ (by simp [topBytes]) ?_, List.length_map, topBytes_len, sum_topBytes]
  · have := List.sum_le_card_nsmul _ 12 hq
    simp [topBytes_len] at this; omega

end Benchmarks.LeanXMSS.Swar
