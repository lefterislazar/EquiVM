import Benchmarks.LeanXMSS.TraceBlocks

/-!
# The EVM trace, part 3: the 18 passes of the chain loop (pc 261–594)

A pass `p` walks the chains `4p .. 4p + 3`; its digits are the four of byte `p` of the digest.
`pass` runs one pass from pc 261 to the store of its last end (pc 569), `loop` all 18.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Benchmarks.LeanXMSS.Model
open leanXmssVerifierBlocks

namespace Benchmarks.LeanXMSS

/-- Digit `j` (from the top) of the byte `d`. -/
def dq (d j : Nat) : Nat := d / 2 ^ (6 - 2 * j) % 4

theorem dt3 : ∀ d < 256, ∀ j < 4, ((64 >>> (2 * j)) &&& (d &&& d / 2) ≠ 0 ↔ dq d j = 3) := by
  decide +kernel
theorem dt2 : ∀ d < 256, ∀ j < 4, (dq d j ≠ 3 → ((128 >>> (2 * j)) &&& d ≠ 0 ↔ dq d j = 2)) := by
  decide +kernel
theorem dt1 : ∀ d < 256, ∀ j < 4,
    (dq d j ≠ 3 → dq d j ≠ 2 → ((64 >>> (2 * j)) &&& d ≠ 0 ↔ dq d j = 1)) := by
  decide +kernel

theorem dq_lt (d j : Nat) : dq d j < 4 := Nat.mod_lt _ (by norm_num)

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
variable {P : Bytes} {e : Nat} {E : Bytes}

/-- **A chain** of a pass: digit 3 goes straight to the end, another digit is walked. -/
theorem chain_full {pT2 pT1 pZ pY pX pE : Nat} (j : Nat) (hj : j < 4)
    (hT2 : TestBlock fork ee g s0 σ pT2 pX pT1 (128 >>> (2 * j)))
    (hT1 : TestBlock fork ee g s0 σ pT1 pY pZ (64 >>> (2 * j)))
    (hZ : HashBlock fork ee g s0 σ pZ pY 160) (hY : HashBlock fork ee g s0 σ pY pX 80)
    (hX : HashBlock fork ee g s0 σ pX pE 0)
    (hP : P.length = 18) (d : UInt256) (hd : d.toNat < 256) (i : Nat) (hi : i < 256)
    (R : List UInt256) (hR : R.length ≤ 15) (v : UInt256) (vt : Bytes) (hv : wtop v vt)
    (hvl : vt.length = 18) (m : ByteArray) (hm : Inv P e E m)
    (hhead : (dq d.toNat j = 3 → Reach fork ee g s0 σ pE (v :: UInt256.ofNat i :: d :: R) m) ∧
      (dq d.toNat j ≠ 3 → Reach fork ee g s0 σ pT2 (v :: UInt256.ofNat i :: d :: R) m)) :
    ∃ w m', Reach fork ee g s0 σ pE (w :: UInt256.ofNat i :: d :: R) m' ∧ Inv P e E m' ∧
      wtop w (chainFrom P e i (dq d.toNat j) vt) := by
  by_cases h3 : dq d.toNat j = 3
  · refine ⟨v, m, hhead.1 h3, hm, ?_⟩
    rw [h3, chainFrom_three]; exact hv
  · have hq := dq_lt d.toNat j
    exact chain_core hT2 hT1 hZ hY hX (by have := Nat.shiftRight_le 128 (2 * j); omega)
      (by have := Nat.shiftRight_le 64 (2 * j); omega) hP (dq d.toNat j) (by omega) d
      (dt2 _ hd j hj h3) (fun h2 => dt1 _ hd j hj h3 h2) i hi R hR v vt hv hvl m hm (hhead.2 h3)

end

/-! ## The model side of a pass -/

-- LIBRARY CANDIDATE: Benchmarks.LeanXMSS.Model (list slices)
theorem sl_sl (C : Bytes) (a b c d : Nat) (h : a + d ≤ b) (hcd : c ≤ d) :
    sl (sl C a b) c d = sl C (a + c) (a + d) := by
  unfold sl
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega

theorem chainFrom_length (P : Bytes) (e i q : Nat) (v : Bytes) (hv : v.length = 18) :
    (chainFrom P e i q v).length = 18 := by
  by_cases hq : q < 3
  · rw [chainFrom_lt _ _ _ _ _ hq]; exact chainFrom_length P e i (q + 1) _ (th_length _ _ _)
  · rw [chainFrom]; simp [hq, hv]
termination_by 3 - q

theorem ends_length (P : Bytes) (e : Nat) (D V : Bytes) (hV : V.length = 1296) (n : Nat) (hn : n ≤ 72) :
    (ends P e D V n).length = 18 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ends, List.length_append, ih (by omega), chainFrom_length]
    · ring
    · rw [sl_length' _ _ _ (by omega)]; omega

theorem wtop_cdlw (ee : ExecutionEnv) (s : Nat) : wtop (cdlw ee s) (sl ee.calldata.toList s (s + 18)) := by
  intro j hj
  rw [wbyte_calldataload _ _ _ (by omega), getD_sl, if_pos (by omega), mb_eq_getD]

theorem digit_four (D : Bytes) (p j : Nat) (hj : j < 4) :
    digit D (4 * p + j) = dq (D.getD p 0).toNat j := by
  unfold digit dq
  rw [show (4 * p + j) / 4 = p by omega, show (4 * p + j) % 4 = j by omega]

section
variable {P : Bytes} {e : Nat} {D V : Bytes}

/-- The store of the end of chain `n`. -/
theorem inv_next {m : ByteArray} (hV : V.length = 1296) (n : Nat) (hn : n < 72)
    (hm : Inv P e (ends P e D V n) m) (w : UInt256)
    (hw : wtop w (chainFrom P e n (digit D n) (sl V (18 * n) (18 * n + 18)))) :
    Inv P e (ends P e D V (n + 1)) (w.toByteArray.write 0 m (280 + 18 * n) 32) := by
  rw [ends]
  exact inv_store hm n (ends_length _ _ _ _ hV n (by omega)) w _ hw
    (chainFrom_length _ _ _ _ _ (by rw [sl_length' _ _ _ (by omega)]; omega))

end

/-! ## One pass -/

abbrev cP (ee : ExecutionEnv) : Bytes := param ee.calldata.toList
abbrev cE (ee : ExecutionEnv) : Nat := leafIdx ee.calldata.toList
abbrev cD (ee : ExecutionEnv) : Bytes := dig ee.calldata.toList
abbrev cV (ee : ExecutionEnv) : Bytes := sl ee.calldata.toList 94 1390
abbrev cEnds (ee : ExecutionEnv) (n : Nat) : Bytes := ends (cP ee) (cE ee) (cD ee) (cV ee) n
/-- The end of chain `n`. -/
abbrev cEnd (ee : ExecutionEnv) (n : Nat) : Bytes :=
  chainFrom (cP ee) (cE ee) n (digit (cD ee) n) (sl (cV ee) (18 * n) (18 * n + 18))

theorem shr_four (p : Nat) (hp : p < 100) :
    UInt256.shiftRight (UInt256.ofNat (4 * p)) (UInt256.ofNat 2) = UInt256.ofNat p := by
  apply u256_inj
  rw [shiftRight_toNat _ _ (by norm_num), lit_toNat _ (by omega), lit_toNat _ (by omega)]; omega

theorem th_toNat (d : UInt256) :
    (UInt256.land d (UInt256.shiftRight d (UInt256.ofNat 1))).toNat = d.toNat &&& d.toNat / 2 := by
  rw [uland_toNat, shiftRight_toNat _ _ (by norm_num)]; rfl

theorem calldata_len (ee : ExecutionEnv) (hsz : ee.calldata.size = 1966) : ee.calldata.toList.length = 1966 := by
  simp [Reasoning.Theory.byteArray_toList_eq, hsz]

theorem cV_len (ee : ExecutionEnv) (hsz : ee.calldata.size = 1966) : (cV ee).length = 1296 := by
  rw [sl_length' _ _ _ (by rw [calldata_len ee hsz]; omega)]

theorem hv_chain (ee : ExecutionEnv) (n : Nat) (hn : n < 72) :
    wtop (cdlw ee (94 + 18 * n)) (sl (cV ee) (18 * n) (18 * n + 18)) := by
  rw [sl_sl _ _ _ _ _ (by omega) (by omega), show 94 + (18 * n + 18) = 94 + 18 * n + 18 by ring]
  exact wtop_cdlw ee _

theorem hvl_chain (ee : ExecutionEnv) (hsz : ee.calldata.size = 1966) (n : Nat) (hn : n < 72) :
    (sl (cV ee) (18 * n) (18 * n + 18)).length = 18 := by
  rw [sl_length' _ _ _ (by rw [cV_len ee hsz]; omega)]; omega


section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- **A head and the chain after it**: store end `n`, then chain `n + 1` (digit `j` of the byte). -/
theorem next_chain (hsz : ee.calldata.size = 1966) {pcIn pT2 pT1 pZ pY pX pE off ld : Nat}
    (j : Nat) (hj : j < 4) (hH : HeadBlock fork ee g s0 σ pcIn pE pT2 (64 >>> (2 * j)) off ld)
    (hT2 : TestBlock fork ee g s0 σ pT2 pX pT1 (128 >>> (2 * j)))
    (hT1 : TestBlock fork ee g s0 σ pT1 pY pZ (64 >>> (2 * j)))
    (hZ : HashBlock fork ee g s0 σ pZ pY 160) (hY : HashBlock fork ee g s0 σ pY pX 80)
    (hX : HashBlock fork ee g s0 σ pX pE 0)
    (n ptr : Nat) (hn : n + 1 < 72) (hp : ptr < 2000) (hoff : off + ptr = 280 + 18 * n)
    (hld : ld + ptr = 94 + 18 * (n + 1)) (d th : UInt256) (hdl : d.toNat < 256)
    (hdig : digit (cD ee) (n + 1) = dq d.toNat j)
    (h3 : UInt256.land (UInt256.ofNat (64 >>> (2 * j))) th ≠ UInt256.ofNat 0 ↔ dq d.toNat j = 3)
    (R : List UInt256) (hR : R.length ≤ 3) (w : UInt256) (m : ByteArray)
    (hm : Inv (cP ee) (cE ee) (cEnds ee n) m) (hw : wtop w (cEnd ee n))
    (hr : Reach fork ee g s0 σ pcIn (w :: UInt256.ofNat n :: d :: th :: UInt256.ofNat ptr :: R) m) :
    ∃ w' m', Reach fork ee g s0 σ pE (w' :: UInt256.ofNat (n + 1) :: d :: th :: UInt256.ofNat ptr :: R) m' ∧
      Inv (cP ee) (cE ee) (cEnds ee (n + 1)) m' ∧ wtop w' (cEnd ee (n + 1)) := by
  have hl := calldata_len ee hsz
  have hP : (cP ee).length = 18 := param_length _ hl
  have hV := cV_len ee hsz
  have hm' := inv_next hV n (by omega) hm w hw
  obtain ⟨ht, hf⟩ := hH w n d th ptr R m (by omega) (by omega) hp hr
  rw [hoff, hld] at ht hf
  obtain ⟨w', m', r', i', t'⟩ := chain_full (E := cEnds ee (n + 1)) j hj hT2 hT1 hZ hY hX hP d hdl (n + 1)
    (by omega) (th :: UInt256.ofNat ptr :: R) (by simp; omega) _ _ (hv_chain ee _ (by omega))
    (hvl_chain ee hsz _ (by omega)) _ hm'
    ⟨fun hq => ht (h3.mpr hq), fun hq => hf (by by_contra hc; exact hq (h3.mp hc))⟩
  rw [← hdig] at t'
  exact ⟨w', m', r', i', t'⟩

end

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- **One pass** of the chain loop, from pc 261 to the store of its last end (pc 569). -/
theorem pass (hsz : ee.calldata.size = 1966) (p : Nat) (hp : p < 18) (m : ByteArray)
    (hm : Inv (cP ee) (cE ee) (cEnds ee (4 * p)) m)
    (hr : Reach fork ee g s0 σ 261 [UInt256.ofNat (4 * p), UInt256.ofNat (72 * p), kwD ee, eW ee, pW ee] m) :
    ∃ w d th m', Reach fork ee g s0 σ 569
        (w :: UInt256.ofNat (4 * p + 3) :: d :: th :: UInt256.ofNat (72 * p) :: [kwD ee, eW ee, pW ee]) m' ∧
      Inv (cP ee) (cE ee) (cEnds ee (4 * p + 3)) m' ∧ wtop w (cEnd ee (4 * p + 3)) := by
  have hl := calldata_len ee hsz
  have hP : (cP ee).length = 18 := param_length _ hl
  have hV := cV_len ee hsz
  have hkw : wtop (kwD ee) (cD ee) := wtop_digest ee _ hsz
  obtain ⟨aw, k, C0, h⟩ := hr
  set d := UInt256.byteAt (UInt256.shiftRight (UInt256.ofNat (4 * p)) (UInt256.ofNat 2)) (kwD ee) with hd_def
  set th := UInt256.land d (UInt256.shiftRight d (UInt256.ofNat 1)) with hth_def
  have hdN : d.toNat = ((cD ee).getD p 0).toNat := by
    rw [hd_def, shr_four p (by omega), byteAt_toNat _ _ (by omega), hkw p hp]
  have hdl : d.toNat < 256 := by rw [hdN]; exact UInt8.toNat_lt _
  have hdig : ∀ j < 4, digit (cD ee) (4 * p + j) = dq d.toNat j := fun j hj => by
    rw [digit_four _ _ _ hj, hdN]
  have hthree : ∀ j < 4, (UInt256.land (UInt256.ofNat (64 >>> (2 * j))) th ≠ UInt256.ofNat 0 ↔
      dq d.toNat j = 3) := by
    intro j hj
    rw [land_ne_zero_iff _ (by have := Nat.shiftRight_le 64 (2 * j); omega), th_toNat]
    exact dt3 _ hdl j hj
  have hthree' : ∀ j < 4, (UInt256.land (UInt256.ofNat (64 >>> (2 * j))) th = UInt256.ofNat 0 ↔
      dq d.toNat j ≠ 3) := by
    intro j hj; have hh := hthree j hj; constructor
    · intro h0 h3; exact hh.mpr h3 h0
    · intro h3; by_contra hc; exact h3 (hh.mp hc)
  -- chain 0: the head is block 261
  have hh0 : (dq d.toNat 0 = 3 → Reach fork ee g s0 σ 341 (cdlw ee (94 + 18 * (4 * p)) :: UInt256.ofNat (4 * p) ::
        d :: th :: UInt256.ofNat (72 * p) :: [kwD ee, eW ee, pW ee]) m) ∧
      (dq d.toNat 0 ≠ 3 → Reach fork ee g s0 σ 288 (cdlw ee (94 + 18 * (4 * p)) :: UInt256.ofNat (4 * p) ::
        d :: th :: UInt256.ofNat (72 * p) :: [kwD ee, eW ee, pW ee]) m) := by
    have e1 : (UInt256.ofNat 94 + UInt256.ofNat (72 * p)).toNat = 94 + 18 * (4 * p) := by
      rw [add_lit _ _ (by omega), lit_toNat _ (by omega)]; ring
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨aw', k', C', h'⟩ :=
        leanXmssVerifier_block_261_taken_packed (by simp) ((hthree 0 (by norm_num)).mpr h3) h
      unfold leanXmssVerifier_block_261_taken_stack at h'
      rw [e1] at h'
      exact ⟨aw', k', C', h'⟩
    · obtain ⟨aw', k', C', h'⟩ :=
        leanXmssVerifier_block_261_fallthrough_packed (by simp) ((hthree' 0 (by norm_num)).mpr h3) h
      unfold leanXmssVerifier_block_261_fallthrough_stack at h'
      rw [e1] at h'
      exact ⟨aw', k', C', h'⟩
  obtain ⟨w0, m0, r0, i0, t0⟩ := chain_full (E := cEnds ee (4 * p)) 0 (by norm_num) tb288 tb296 hb304 hb316 hb329
    hP d hdl (4 * p) (by omega) _ (by simp) _ _ (hv_chain ee _ (by omega)) (hvl_chain ee hsz _ (by omega))
    m hm hh0
  rw [← hdig 0 (by norm_num), Nat.add_zero] at t0
  obtain ⟨w1, m1, r1, i1, t1⟩ := next_chain hsz 1 (by norm_num) hd341 tb364 tb372 hb380 hb392 hb405
    (4 * p) (72 * p) (by omega) (by omega) (by omega) (by omega) d th hdl (hdig 1 (by norm_num))
    (hthree 1 (by norm_num)) _ (by simp) w0 m0 i0 t0 r0
  obtain ⟨w2, m2, r2, i2, t2⟩ := next_chain hsz 2 (by norm_num) hd417 tb440 tb448 hb456 hb468 hb481
    (4 * p + 1) (72 * p) (by omega) (by omega) (by omega) (by omega) d th hdl (hdig 2 (by norm_num))
    (hthree 2 (by norm_num)) _ (by simp) w1 m1 i1 t1 r1
  obtain ⟨w3, m3, r3, i3, t3⟩ := next_chain hsz 3 (by norm_num) hd493 tb516 tb524 hb532 hb544 hb557
    (4 * p + 2) (72 * p) (by omega) (by omega) (by omega) (by omega) d th hdl (hdig 3 (by norm_num))
    (hthree 3 (by norm_num)) _ (by simp) w2 m2 i2 t2 r2
  exact ⟨w3, d, th, m3, r3, i3, t3⟩

end

/-! ## The loop -/

theorem cEnds_zero (ee : ExecutionEnv) : cEnds ee 0 = [] := rfl

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

/-- The passes `0 .. p - 1` of the chain loop: pc 261 at pass `p < 18`, or pc 595 after the last. -/
theorem loop (hsz : ee.calldata.size = 1966)
    (h0 : Reach fork ee g s0 σ 261 [UInt256.ofNat 0, UInt256.ofNat 0, kwD ee, eW ee, pW ee] (mem261 ee))
    (p : Nat) (hp : p ≤ 18) :
    (p < 18 → ∃ m, Inv (cP ee) (cE ee) (cEnds ee (4 * p)) m ∧
      Reach fork ee g s0 σ 261 [UInt256.ofNat (4 * p), UInt256.ofNat (72 * p), kwD ee, eW ee, pW ee] m) ∧
    (p = 18 → ∃ m, Inv (cP ee) (cE ee) (cEnds ee 72) m ∧
      Reach fork ee g s0 σ 595 [UInt256.ofNat 72, UInt256.ofNat 1296, kwD ee, eW ee, pW ee] m) := by
  induction p with
  | zero => exact ⟨fun _ => ⟨mem261 ee, inv_mem261 ee hsz, h0⟩, fun h => by omega⟩
  | succ p ih =>
    obtain ⟨m, hm, hr⟩ := (ih (by omega)).1 (by omega)
    obtain ⟨w, d, th, m', ⟨aw, k, C, h⟩, hi, hw⟩ := pass hsz p (by omega) m hm hr
    have hV := cV_len ee hsz
    have hinv := inv_next hV (4 * p + 3) (by omega) hi w hw
    have e1 : UInt256.ofNat 1 + UInt256.ofNat (4 * p + 3) = UInt256.ofNat (4 * (p + 1)) := by
      rw [add_lit _ _ (by omega)]; congr 1; ring
    have e2 : UInt256.ofNat 72 + UInt256.ofNat (72 * p) = UInt256.ofNat (72 * (p + 1)) := by
      rw [add_lit _ _ (by omega)]; congr 1; ring
    have e3 : (UInt256.ofNat 334 + UInt256.ofNat (72 * p)).toNat = 280 + 18 * (4 * p + 3) := by
      rw [add_lit _ _ (by omega), lit_toNat _ (by omega)]; ring
    have hE : 4 * p + 3 + 1 = 4 * (p + 1) := by ring
    rw [hE] at hinv
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hc : UInt256.xor (UInt256.ofNat 72) (UInt256.ofNat 1 + UInt256.ofNat (4 * p + 3)) ≠ UInt256.ofNat 0 := by
        intro hx
        have hh := congrArg UInt256.toNat (u256_xor_eq_zero hx)
        rw [e1, lit_toNat _ (by omega), lit_toNat _ (by omega)] at hh; omega
      obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_569_taken_packed (by simp) hc h
      unfold leanXmssVerifier_block_569_taken_stack leanXmssVerifier_block_569_taken_memory at h'
      rw [e1, e2, e3] at h'
      exact ⟨_, hinv, aw', k', C', h'⟩
    · obtain rfl : p = 17 := by omega
      have hc : UInt256.xor (UInt256.ofNat 72) (UInt256.ofNat 1 + UInt256.ofNat (4 * 17 + 3)) = UInt256.ofNat 0 := by
        rw [e1]; exact u256_xor_self _
      obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_569_fallthrough_packed (by simp) hc h
      unfold leanXmssVerifier_block_569_fallthrough_stack leanXmssVerifier_block_569_fallthrough_memory at h'
      rw [e1, e2, e3] at h'
      exact ⟨_, hinv, aw', k', C', h'⟩

end

end Benchmarks.LeanXMSS
