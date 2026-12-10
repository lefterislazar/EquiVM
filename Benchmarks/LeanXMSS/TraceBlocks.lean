import Benchmarks.LeanXMSS.TraceChain

/-!
# The blocks of the chain loop, in the shapes of `TraceChain.lean`

Each hash block of the loop is a `HashBlock`, each digit test a `TestBlock`, each chain head
(store the previous end, load the next value, test for digit 3) a `HeadBlock`: the block
summaries, with their stacks and memories unfolded and their constants normalised.
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Benchmarks.LeanXMSS.Model
open leanXmssVerifierBlocks

namespace Benchmarks.LeanXMSS

theorem lt_size (n : Nat) (h : n < 10000) : n < UInt256.size :=
  lt_of_lt_of_le h (by unfold UInt256.size; norm_num)

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem add_lit (a b : Nat) (h : a + b < 10000) :
    UInt256.ofNat a + UInt256.ofNat b = UInt256.ofNat (a + b) := by
  apply u256_inj
  rw [uadd_toNat, u256_toNat_lit _ (lt_size _ (by omega)), u256_toNat_lit _ (lt_size _ (by omega)),
    u256_toNat_lit _ (lt_size _ h), Nat.mod_eq_of_lt (lt_size _ h)]

-- LIBRARY CANDIDATE: Reasoning.Theory (EVMWord)
theorem lit_toNat (a : Nat) (h : a < 10000) : (UInt256.ofNat a).toNat = a := u256_toNat_lit _ (lt_size _ h)

/-- A calldata word. -/
abbrev cdlw (ee : ExecutionEnv) (s : Nat) : UInt256 := uInt256OfByteArray (ee.calldata.readBytes s 32)

section
variable (fork : Ethereum.Fork) (ee : ExecutionEnv) (g : Sat256) (s0 : State) (σ : AccountMap)

/-- A chain head from `pcIn`: store the end `w` at `off + ptr`, load the value at `ld + ptr`, count,
and go to `pcT` when the next digit is 3, else to `pcF`. -/
def HeadBlock (pcIn pcT pcF c3 off ld : Nat) : Prop :=
  ∀ (w : UInt256) (i : Nat) (d th : UInt256) (ptr : Nat) (R : List UInt256) (m : ByteArray),
    R.length ≤ 16 → i < 100 → ptr < 2000 →
    Reach fork ee g s0 σ pcIn (w :: UInt256.ofNat i :: d :: th :: UInt256.ofNat ptr :: R) m →
    (UInt256.land (UInt256.ofNat c3) th ≠ UInt256.ofNat 0 →
      Reach fork ee g s0 σ pcT (cdlw ee (ld + ptr) :: UInt256.ofNat (i + 1) :: d :: th :: UInt256.ofNat ptr :: R)
        (w.toByteArray.write 0 m (off + ptr) 32)) ∧
    (UInt256.land (UInt256.ofNat c3) th = UInt256.ofNat 0 →
      Reach fork ee g s0 σ pcF (cdlw ee (ld + ptr) :: UInt256.ofNat (i + 1) :: d :: th :: UInt256.ofNat ptr :: R)
        (w.toByteArray.write 0 m (off + ptr) 32))

end

section
variable {fork : Ethereum.Fork} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

theorem hb304 : HashBlock fork ee g s0 σ 304 316 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_304_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb316 : HashBlock fork ee g s0 σ 316 329 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_316_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb329 : HashBlock fork ee g s0 σ 329 341 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_329_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb380 : HashBlock fork ee g s0 σ 380 392 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_380_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb392 : HashBlock fork ee g s0 σ 392 405 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_392_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb405 : HashBlock fork ee g s0 σ 405 417 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_405_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb456 : HashBlock fork ee g s0 σ 456 468 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_456_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb468 : HashBlock fork ee g s0 σ 468 481 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_468_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb481 : HashBlock fork ee g s0 σ 481 493 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_481_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb532 : HashBlock fork ee g s0 σ 532 544 160 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_532_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb544 : HashBlock fork ee g s0 σ 544 557 80 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_544_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem hb557 : HashBlock fork ee g s0 σ 557 569 0 := by
  rintro v x R m hR ⟨aw, k, C, h⟩
  obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_557_packed (by simp; omega) h
  exact ⟨aw', k', C', h'⟩

theorem tb288 : TestBlock fork ee g s0 σ 288 329 296 128 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_288_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_288_fallthrough_packed (by simp; omega) hc h⟩

theorem tb296 : TestBlock fork ee g s0 σ 296 316 304 64 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_296_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_296_fallthrough_packed (by simp; omega) hc h⟩

theorem tb364 : TestBlock fork ee g s0 σ 364 405 372 32 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_364_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_364_fallthrough_packed (by simp; omega) hc h⟩

theorem tb372 : TestBlock fork ee g s0 σ 372 392 380 16 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_372_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_372_fallthrough_packed (by simp; omega) hc h⟩

theorem tb440 : TestBlock fork ee g s0 σ 440 481 448 8 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_440_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_440_fallthrough_packed (by simp; omega) hc h⟩

theorem tb448 : TestBlock fork ee g s0 σ 448 468 456 4 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_448_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_448_fallthrough_packed (by simp; omega) hc h⟩

theorem tb516 : TestBlock fork ee g s0 σ 516 557 524 2 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_516_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_516_fallthrough_packed (by simp; omega) hc h⟩

theorem tb524 : TestBlock fork ee g s0 σ 524 544 532 1 := by
  rintro x0 x1 x2 R m hR ⟨aw, k, C, h⟩
  exact ⟨fun hc => leanXmssVerifier_block_524_taken_packed (by simp; omega) hc h,
    fun hc => leanXmssVerifier_block_524_fallthrough_packed (by simp; omega) hc h⟩

theorem hd341 : HeadBlock fork ee g s0 σ 341 417 364 16 280 112 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 112 + UInt256.ofNat ptr = UInt256.ofNat (112 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 280 + UInt256.ofNat ptr = UInt256.ofNat (280 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_341_taken_packed (by simp; omega) hc h
    unfold leanXmssVerifier_block_341_taken_stack leanXmssVerifier_block_341_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_341_fallthrough_packed (by simp; omega) hc h
    unfold leanXmssVerifier_block_341_fallthrough_stack leanXmssVerifier_block_341_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

theorem hd417 : HeadBlock fork ee g s0 σ 417 493 440 4 298 130 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 130 + UInt256.ofNat ptr = UInt256.ofNat (130 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 298 + UInt256.ofNat ptr = UInt256.ofNat (298 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_417_taken_packed (by simp; omega) hc h
    unfold leanXmssVerifier_block_417_taken_stack leanXmssVerifier_block_417_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_417_fallthrough_packed (by simp; omega) hc h
    unfold leanXmssVerifier_block_417_fallthrough_stack leanXmssVerifier_block_417_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

theorem hd493 : HeadBlock fork ee g s0 σ 493 569 516 1 316 148 := by
  rintro w i d th ptr R m hR hi hp ⟨aw, k, C, h⟩
  have e1 : UInt256.ofNat 148 + UInt256.ofNat ptr = UInt256.ofNat (148 + ptr) := add_lit _ _ (by omega)
  have e2 : UInt256.ofNat 1 + UInt256.ofNat i = UInt256.ofNat (i + 1) := by
    rw [add_lit _ _ (by omega), Nat.add_comm]
  have e3 : UInt256.ofNat 316 + UInt256.ofNat ptr = UInt256.ofNat (316 + ptr) := add_lit _ _ (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_493_taken_packed (by simp; omega) hc h
    unfold leanXmssVerifier_block_493_taken_stack leanXmssVerifier_block_493_taken_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩
  · obtain ⟨aw', k', C', h'⟩ := leanXmssVerifier_block_493_fallthrough_packed (by simp; omega) hc h
    unfold leanXmssVerifier_block_493_fallthrough_stack leanXmssVerifier_block_493_fallthrough_memory at h'
    rw [e1, e2, e3, lit_toNat _ (by omega), lit_toNat _ (by omega)] at h'
    exact ⟨aw', k', C', h'⟩

end

end Benchmarks.LeanXMSS
