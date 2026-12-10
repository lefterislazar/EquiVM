import Benchmarks.LeanXMSS.TraceBuf

/-!
# The EVM trace, part 2: one chain (pc 261–594)

A chain is walked from its digit `q` to position 3: `Z` (position 0), `Y` (1), `X` (2), one
`KECCAK256` each (`hash_mem`).  `walk` runs the hash blocks of one chain from the block of
position `q` to the end of the chain; `chain_core` adds the digit tests.  The four chains of a
pass have their own copies of these blocks, so both lemmas take the blocks as hypotheses and
`TracePass.lean` instantiates them with the block summaries.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Benchmarks.LeanXMSS.Model
open leanXmssVerifierBlocks

namespace Benchmarks.LeanXMSS

variable {fork : Ethereum.Fork}

theorem chainFrom_three (P : Bytes) (e i : Nat) (v : Bytes) : chainFrom P e i 3 v = v := by
  rw [chainFrom]; simp

theorem chainFrom_lt (P : Bytes) (e i q : Nat) (v : Bytes) (hq : q < 3) :
    chainFrom P e i q v = chainFrom P e i (q + 1) (th P (adrs 0 e i q) v) := by
  rw [chainFrom]; simp [hq]

theorem th_length (P a v : Bytes) : (th P a v).length = 18 := by simp [th]

/-- The memory after the writes of a hash step at buffer `B`. -/
abbrev hmem (m : ByteArray) (v x : UInt256) (B : Nat) : ByteArray :=
  (⟨#[UInt8.ofNat x.toNat]⟩ : ByteArray).write 0 (v.toByteArray.write 0 m (B + 40) 32) (B + 35) 1

/-- **A hash step**: the invariant is kept, and the hash is `Th(P, A(0, e, i, pos), value)`. -/
theorem hash_mem {P : Bytes} {e : Nat} {E : Bytes} {m : ByteArray} (h : Inv P e E m) (hP : P.length = 18)
    (B pos : Nat) (hB : (B = 0 ∧ pos = 2) ∨ (B = 80 ∧ pos = 1) ∨ (B = 160 ∧ pos = 0))
    (i : Nat) (hi : i < 256) (v : UInt256) (vt : Bytes) (hv : wtop v vt) (hvl : vt.length = 18) :
    Inv P e E (hmem m v (UInt256.ofNat i) B) ∧
      wtop (keccakWord (UInt256.ofNat B) (UInt256.ofNat 58) (hmem m v (UInt256.ofNat i) B))
        (th P (adrs 0 e i pos) vt) := by
  have hiN : (UInt256.ofNat i).toNat = i := u256_toNat_lit _ (by omega)
  refine ⟨?_, ?_⟩
  · refine inv_wbyte (inv_wword h _ _ ?_) _ _ ?_
    · intro o h1 h2; unfold prot; omega
    · unfold prot; omega
  · unfold hmem
    rw [hiN]
    exact wtop_kec (by
      rw [u256_toNat_lit _ (by omega), show (UInt256.ofNat 58).toNat = 58 from rfl]
      exact read_hash h hP B pos hB i hi v vt hv hvl)

section
variable (fork : Ethereum.Fork) (ee : ExecutionEnv) (g : Sat256) (s0 : State) (σ : AccountMap)

/-- A cursor at `pc`, with any gas counters and active words. -/
def Reach (pc : Nat) (stk : List UInt256) (m : ByteArray) : Prop :=
  ∃ aw k C, RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat pc) stk m aw ByteArray.empty σ k C

/-- A hash block from `pcIn` to `pcOut` on the buffer at `B`. -/
def HashBlock (pcIn pcOut B : Nat) : Prop :=
  ∀ (v x : UInt256) (R : List UInt256) (m : ByteArray), R.length ≤ 16 →
    Reach fork ee g s0 σ pcIn (v :: x :: R) m →
    Reach fork ee g s0 σ pcOut (keccakWord (UInt256.ofNat B) (UInt256.ofNat 58) (hmem m v x B) :: x :: R)
      (hmem m v x B)

end

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
variable {P : Bytes} {e : Nat} {E : Bytes}

/-- The hash path of a chain from position `q < 3`, from the block of position `q` to the end. -/
theorem walk {pZ pY pX pE : Nat} (hZ : HashBlock fork ee g s0 σ pZ pY 160)
    (hY : HashBlock fork ee g s0 σ pY pX 80) (hX : HashBlock fork ee g s0 σ pX pE 0)
    (hP : P.length = 18) (q : Nat) (hq : q < 3) (i : Nat) (hi : i < 256) (R : List UInt256)
    (hR : R.length ≤ 16) (v : UInt256) (vt : Bytes) (hv : wtop v vt) (hvl : vt.length = 18)
    (m : ByteArray) (hm : Inv P e E m)
    (hr : Reach fork ee g s0 σ (if q = 0 then pZ else if q = 1 then pY else pX) (v :: UInt256.ofNat i :: R) m) :
    ∃ w m', Reach fork ee g s0 σ pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
      wtop w (chainFrom P e i q vt) := by
  -- the step at `X` (position 2)
  have sX : ∀ v vt m, wtop v vt → vt.length = 18 → Inv P e E m →
      Reach fork ee g s0 σ pX (v :: UInt256.ofNat i :: R) m →
      ∃ w m', Reach fork ee g s0 σ pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
        wtop w (chainFrom P e i 2 vt) := by
    intro v vt m hv hvl hm hr
    obtain ⟨h1, h2⟩ := hash_mem hm hP 0 2 (by omega) i hi v vt hv hvl
    refine ⟨_, _, hX v _ R m hR hr, h1, ?_⟩
    rw [chainFrom_lt _ _ _ _ _ (by omega), chainFrom_three]; exact h2
  have sY : ∀ v vt m, wtop v vt → vt.length = 18 → Inv P e E m →
      Reach fork ee g s0 σ pY (v :: UInt256.ofNat i :: R) m →
      ∃ w m', Reach fork ee g s0 σ pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
        wtop w (chainFrom P e i 1 vt) := by
    intro v vt m hv hvl hm hr
    obtain ⟨h1, h2⟩ := hash_mem hm hP 80 1 (by omega) i hi v vt hv hvl
    rw [chainFrom_lt _ _ _ _ _ (by omega)]
    exact sX _ _ _ h2 (th_length _ _ _) h1 (hY v _ R m hR hr)
  have sZ : ∀ v vt m, wtop v vt → vt.length = 18 → Inv P e E m →
      Reach fork ee g s0 σ pZ (v :: UInt256.ofNat i :: R) m →
      ∃ w m', Reach fork ee g s0 σ pE (w :: UInt256.ofNat i :: R) m' ∧ Inv P e E m' ∧
        wtop w (chainFrom P e i 0 vt) := by
    intro v vt m hv hvl hm hr
    obtain ⟨h1, h2⟩ := hash_mem hm hP 160 0 (by omega) i hi v vt hv hvl
    rw [chainFrom_lt _ _ _ _ _ (by omega)]
    exact sY _ _ _ h2 (th_length _ _ _) h1 (hZ v _ R m hR hr)
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · exact sZ v vt m hv hvl hm (by simpa using hr)
  · exact sY v vt m hv hvl hm (by simpa using hr)
  · exact sX v vt m hv hvl hm (by simpa using hr)

end

section
variable (fork : Ethereum.Fork) (ee : ExecutionEnv) (g : Sat256) (s0 : State) (σ : AccountMap)

/-- A test block from `pcIn`: to `pcT` when `c & x2 ≠ 0`, else to `pcF`. -/
def TestBlock (pcIn pcT pcF c : Nat) : Prop :=
  ∀ (x0 x1 x2 : UInt256) (R : List UInt256) (m : ByteArray), R.length ≤ 16 →
    Reach fork ee g s0 σ pcIn (x0 :: x1 :: x2 :: R) m →
    (UInt256.land (UInt256.ofNat c) x2 ≠ UInt256.ofNat 0 → Reach fork ee g s0 σ pcT (x0 :: x1 :: x2 :: R) m) ∧
    (UInt256.land (UInt256.ofNat c) x2 = UInt256.ofNat 0 → Reach fork ee g s0 σ pcF (x0 :: x1 :: x2 :: R) m)

end

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem land_ne_zero_iff (c : Nat) (hc : c < 256) (x : UInt256) :
    UInt256.land (UInt256.ofNat c) x ≠ UInt256.ofNat 0 ↔ c &&& x.toNat ≠ 0 := by
  constructor
  · intro h h0; apply h; apply u256_inj
    rw [uland_toNat, u256_toNat_lit _ (by omega), h0]; rfl
  · intro h h0; apply h
    have hh := congrArg UInt256.toNat h0
    rwa [uland_toNat, u256_toNat_lit _ (by omega)] at hh

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}
variable {P : Bytes} {e : Nat} {E : Bytes}

/-- **A chain whose digit is not 3**: the two digit tests, then the walk from the digit. -/
theorem chain_core {pT2 pT1 pZ pY pX pE c2 c1 : Nat}
    (hT2 : TestBlock fork ee g s0 σ pT2 pX pT1 c2) (hT1 : TestBlock fork ee g s0 σ pT1 pY pZ c1)
    (hZ : HashBlock fork ee g s0 σ pZ pY 160) (hY : HashBlock fork ee g s0 σ pY pX 80)
    (hX : HashBlock fork ee g s0 σ pX pE 0) (hc2 : c2 < 256) (hc1 : c1 < 256)
    (hP : P.length = 18) (q : Nat) (hq : q < 3) (d : UInt256)
    (hd2 : c2 &&& d.toNat ≠ 0 ↔ q = 2) (hd1 : q ≠ 2 → (c1 &&& d.toNat ≠ 0 ↔ q = 1))
    (i : Nat) (hi : i < 256) (R : List UInt256) (hR : R.length ≤ 15) (v : UInt256) (vt : Bytes)
    (hv : wtop v vt) (hvl : vt.length = 18) (m : ByteArray) (hm : Inv P e E m)
    (hr : Reach fork ee g s0 σ pT2 (v :: UInt256.ofNat i :: d :: R) m) :
    ∃ w m', Reach fork ee g s0 σ pE (w :: UInt256.ofNat i :: d :: R) m' ∧ Inv P e E m' ∧
      wtop w (chainFrom P e i q vt) := by
  have hR' : (d :: R).length ≤ 16 := by simp; omega
  have go := walk hZ hY hX hP q hq i hi (d :: R) hR' v vt hv hvl m hm
  obtain ⟨t2, f2⟩ := hT2 v (UInt256.ofNat i) d R m (by omega) hr
  by_cases h2 : q = 2
  · refine go ?_
    rw [if_neg (by omega), if_neg (by omega)]
    exact t2 ((land_ne_zero_iff _ hc2 _).mpr (hd2.mpr h2))
  · have r1 := f2 (by
      by_contra hc; exact h2 (hd2.mp ((land_ne_zero_iff _ hc2 _).mp hc)))
    obtain ⟨t1, f1⟩ := hT1 v (UInt256.ofNat i) d R m (by omega) r1
    by_cases h1 : q = 1
    · refine go ?_
      rw [if_neg (by omega), if_pos h1]
      exact t1 ((land_ne_zero_iff _ hc1 _).mpr ((hd1 h2).mpr h1))
    · refine go ?_
      rw [if_pos (by omega)]
      exact f1 (by by_contra hc; exact h1 ((hd1 h2).mp ((land_ne_zero_iff _ hc1 _).mp hc)))

end

end Benchmarks.LeanXMSS
