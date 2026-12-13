import Examples.StringStoreLite.Runs

/-!
# StringStoreLite — `clearCurrent()` on the bytecode

`string memory copy = current; delete current; return bytes(copy).length;`.  solc decodes the
header of slot 0 (pc 293 → 869), allocates the copy (pc 307), copies a short value's packed word or
a long value's data words into memory (pc 366, or the copy loop at pc 397), reloads the length
(pc 426), decodes the header again (pc 453 → 869), zeroes slot 0 (pc 465), clears a long value's
data words (the loop at pc 513) and returns the length.  The copy itself is never read back: only
its length word (at `0x80`) and the free pointer (at `0x40`) matter, so the memory invariant
`CMem` tracks just those.  Static mode halts at the `SSTORE` of pc 465 (hand-stepped: the
generated summary covers only the non-static `SSTORE`).
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.StringStoreLite.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Header facts -/

theorem hdrLen_lt (h : U256) : (hdrLen h).toNat < 2 ^ 255 := by
  unfold hdrLen
  split
  · rw [uland_toNat]
    have := Nat.and_le_right (n := (div h 2).toNat) (m := (127 : U256).toNat)
    have h127 : (127 : U256).toNat = 127 := rfl
    omega
  · rw [udiv_toNat, show (2 : U256).toNat = 2 from rfl]
    have := h.isLt
    omega

theorem decodeHeader_lt {h : U256} {n : Nat} (hd : solidityDecodeBytesLengthHeader h = .ok n) :
    n < 2 ^ 255 := by
  rw [decodeHeader_eq] at hd
  split at hd
  · cases hd
  · cases hd; exact hdrLen_lt h

/-- A well-formed header is packed (flag `0`) exactly when its length is short. -/
theorem decodeHeader_packed {s : SlotMap} {base : U256} {n : Nat}
    (hd : solidityDecodeBytesLengthHeader (s.load base) = .ok n) :
    checkBytesPacked base s = decide (n < 32) := by
  obtain ⟨hv, hn⟩ := decodeHeader_ok hd
  have hnL : n = (hdrLen (s.load base)).toNat := by
    rw [← hn]; exact (ulit_toNat' n (by have := decodeHeader_lt hd; omega)).symm
  unfold hdrValid at hv
  by_cases hf : bitwiseAnd (s.load base) 1 = 0
  · rw [checkBytesPacked_of_load_land_one_zero rfl hf]
    rw [hf] at hv
    have := solidityShortBytesValid_lt32 hv
    simp [hnL, this]
  · rw [checkBytesPacked_of_load_land_one_ne_zero rfl hf]
    have := ult_ne_zero_toNat_lt (solidityBytesLongValid_gt31 hf hv)
    simp only [show (31 : U256).toNat = 31 from rfl] at this
    simp [hnL]; omega

/-! ## The memory invariant -/

/-- What `clearCurrent()` keeps of memory: word-aligned, the free pointer past the copy at `0x40`,
    the copy's length `N` at `0x80`. -/
structure CMem (mem : ByteArray) (N : U256) : Prop where
  mod : mem.size % 32 = 0
  fp : Holds mem 64 (wordBytes (solcBytesReturnFreePtr N))
  len : Holds mem 128 (wordBytes N)

theorem CMem.write {mem : ByteArray} {N : U256} (h : CMem mem N) {a : U256}
    (ha : 160 ≤ a.toNat ∨ a.toNat + 32 ≤ 64) (w : U256) : CMem (writeWord mem a w) N :=
  ⟨size_writeWord_mod h.mod a w,
    h.fp.writeWord h.mod w (by rw [size_wordBytes]; omega),
    h.len.writeWord h.mod w (by rw [size_wordBytes]; omega)⟩

theorem cmem_init (N : U256) : CMem (solcBytesReturnLengthMem N) N :=
  ⟨solcBytesReturnLengthMem_mod N, solcBytesReturnLengthMem_holds64 N,
    solcBytesReturnLengthMem_holds128 N⟩

theorem freePtr_toNat {N : U256} (hN : N.toNat < 2 ^ 255) :
    (solcBytesReturnFreePtr N).toNat = 160 + (31 + N.toNat) / 32 * 32 := by
  unfold solcBytesReturnFreePtr solcBytesReturnAllocSize
  have h31 : (31 + N).toNat = 31 + N.toNat := by
    rw [BitVec.toNat_add, show (31 : U256).toNat = 31 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hd : (div (31 + N) 32).toNat = (31 + N.toNat) / 32 := by
    rw [udiv_toNat, h31, u256_32_toNat]
  have hm : (div (31 + N) 32 * 32).toNat = (31 + N.toNat) / 32 * 32 := by
    rw [BitVec.toNat_mul, hd, u256_32_toNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_add, hm, u256_32_toNat,
    show (128 : U256).toNat = 128 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem CMem.retMem {mem : ByteArray} {N : U256} (h : CMem mem N) (hN : N.toNat < 2 ^ 255) :
    RetMem mem (solcBytesReturnFreePtr N) :=
  ⟨h.mod, h.fp, by rw [freePtr_toNat hN]; omega, by rw [freePtr_toNat hN]; omega⟩

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {rdata : ByteArray} {st : TransactionState}
include hF

/-! ## The copy into memory -/

/-- The copy loop (pc 397, a do-while): `j` words copied, `v` more to go after the current one. -/
theorem copyLoop {N endA : U256} {R : List U256} (hR : R.length + 10 ≤ 1024)
    (hN : N.toNat < 2 ^ 255) (hend : endA.toNat = 160 + N.toNat) :
    ∀ v (a : U256 × U256 × ByteArray),
      (∃ j, a.1.toNat = 160 + 32 * j ∧ v + j + 1 = (N.toNat + 31) / 32 ∧ CMem a.2.2 N) → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 397 (a.1 :: a.2.1 :: endA :: R) a.2.2 rdata st C →
      ∃ (y0 y1 : U256) (m' : ByteArray) (C' : Nat), CMem m' N ∧
        RD fork stringStoreLiteBytecode msg g e0 417 (y0 :: y1 :: endA :: R) m' rdata st C' := by
  intro v a hinv C h
  have hexit : ∀ a : U256 × U256 × ByteArray,
      (∃ j, a.1.toNat = 160 + 32 * j ∧ 0 + j + 1 = (N.toNat + 31) / 32 ∧ CMem a.2.2 N) → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 397 (a.1 :: a.2.1 :: endA :: R) a.2.2 rdata st C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 417
        (((32 : U256) + a.1) :: ((1 : U256) + a.2.1) :: endA :: R)
        (writeWord a.2.2 a.1 (st.getStorage msg.currentTarget (U256.toBeBytes a.2.1))) rdata st C' := by
    rintro ⟨dst, slot, m⟩ ⟨j, hdst, hj, hm⟩ C h
    obtain ⟨_, -, r⟩ := ssl_block_397_fallthrough hF (by simp; omega) (by
      apply ugt_zero
      rw [hend, BitVec.toNat_add, u256_32_toNat, hdst, Nat.mod_eq_of_lt (by omega)]
      omega) h
    exact ⟨_, r⟩
  have hbody : ∀ v (a : U256 × U256 × ByteArray),
      (∃ j, a.1.toNat = 160 + 32 * j ∧ (v + 1) + j + 1 = (N.toNat + 31) / 32 ∧ CMem a.2.2 N) → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 397 (a.1 :: a.2.1 :: endA :: R) a.2.2 rdata st C →
      ∃ (a' : U256 × U256 × ByteArray) (C' : Nat),
        (∃ j, a'.1.toNat = 160 + 32 * j ∧ v + j + 1 = (N.toNat + 31) / 32 ∧ CMem a'.2.2 N) ∧
        RD fork stringStoreLiteBytecode msg g e0 397 (a'.1 :: a'.2.1 :: endA :: R) a'.2.2 rdata st
          C' := by
    rintro v ⟨dst, slot, m⟩ ⟨j, hdst, hj, hm⟩ C h
    dsimp only at hdst hm h
    obtain ⟨_, -, r⟩ := ssl_block_397_taken hF (by simp; omega) (by
      rw [ugt_one]
      · decide
      rw [hend, BitVec.toNat_add, u256_32_toNat, hdst, Nat.mod_eq_of_lt (by omega)]
      omega) h
    refine ⟨((32 : U256) + dst, (1 : U256) + slot,
      writeWord m dst (st.getStorage msg.currentTarget (U256.toBeBytes slot))), _,
      ⟨j + 1, ?_, by omega, hm.write (by omega) _⟩, r⟩
    show ((32 : U256) + dst).toNat = _
    rw [BitVec.toNat_add, u256_32_toNat, hdst, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨a', C', ⟨j, hdst, hj, hm⟩, r⟩ := RD.whileLoopGen (α := U256 × U256 × ByteArray) 397 417
    (fun v a => ∃ j, a.1.toNat = 160 + 32 * j ∧ v + j + 1 = (N.toNat + 31) / 32 ∧ CMem a.2.2 N)
    (fun a => a.1 :: a.2.1 :: endA :: R) (fun a => a.2.2) (fun _ => rdata) (fun _ => st)
    (fun a => ((32 : U256) + a.1) :: ((1 : U256) + a.2.1) :: endA :: R)
    (fun a => writeWord a.2.2 a.1 (st.getStorage msg.currentTarget (U256.toBeBytes a.2.1)))
    (fun _ => rdata) (fun _ => st) hexit hbody v a hinv C h
  exact ⟨_, _, _, C', hm.write (by omega) _, r⟩

/-- From the length check (pc 351) to the reload of the length (pc 426): the copy is made and
    memory keeps `CMem`. -/
theorem clearCopy {N : U256} {mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 16 ≤ 1024) (hN : N.toNat < 2 ^ 255) (hm : CMem mem N)
    (h : RD fork stringStoreLiteBytecode msg g e0 351
      (N :: 0 :: ((32 : U256) + 128) :: N :: 0 :: 128 :: R) mem rdata st C) :
    ∃ (y0 y1 y2 : U256) (m' : ByteArray) (C' : Nat), CMem m' N ∧
      RD fork stringStoreLiteBytecode msg g e0 426 (y0 :: y1 :: y2 :: N :: 0 :: 128 :: R) m'
        rdata st C' := by
  by_cases h0 : N = 0
  · exact ⟨_, _, _, _, _, hm, ssl_block_351_taken hF (by simp; omega) (by rw [h0, isZero_zero]; decide) h⟩
  have r358 := ssl_block_351_fallthrough hF (by simp; omega) (isZero_eq_zero_of_ne h0) h
  by_cases hs : N.toNat < 32
  · obtain ⟨_, -, r⟩ := ssl_block_366 hF (by simp; omega)
      (ssl_block_358_fallthrough hF (by simp; omega) (u256_gt31_eq_zero_of_lt32 hs) r358)
    exact ⟨_, _, _, _, _, hm.write (by decide) _, r⟩
  · have r385 := ssl_block_358_taken hF (by simp; omega)
      (by rw [ult_one (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]; decide) r358
    have r397 := ssl_block_385 hF (by simp; omega) (holds_writeWord hm.mod 0 0)
      (size_wordBytes _) r385
    have hN0 : N.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by simpa using h'))
    obtain ⟨y0, y1, m', C', hm', r⟩ := copyLoop hF (R := N :: 0 :: 128 :: R) (by simp; omega) hN
      (endA := (32 + 128 : U256) + N)
      (by rw [BitVec.toNat_add]; simp only [show ((32 : U256) + 128).toNat = 160 from rfl]
          rw [Nat.mod_eq_of_lt (by omega)])
      ((N.toNat + 31) / 32 - 1) ((32 : U256) + 128, _, writeWord mem 0 0)
      ⟨0, rfl, by omega, hm.write (by decide) _⟩ _ r397
    exact ⟨_, _, _, _, _, hm', ssl_block_417 hF (by simp; omega) r⟩

/-! ## Clearing slot 0 and the data words -/

/-- The data-word clearing loop (pc 513): `j` words cleared from `base`. -/
theorem clearLoop {cnt base : U256} {mem : ByteArray} {R : List U256} (hR : R.length + 16 ≤ 1024)
    (hstatic : msg.isStatic = false) (τ0 : TransactionState) :
    ∀ v j C, j + v = cnt.toNat →
      RD fork stringStoreLiteBytecode msg g e0 513 (BitVec.ofNat 256 j :: cnt :: base :: R) mem
        rdata (clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j) C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 535
        (BitVec.ofNat 256 cnt.toNat :: cnt :: base :: R) mem rdata
        (clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) cnt.toNat) C' := by
  intro v j C hj h
  have hcnt := cnt.isLt
  have hexit : ∀ j, j + 0 = cnt.toNat → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 513 (BitVec.ofNat 256 j :: cnt :: base :: R) mem
        rdata (clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j) C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 535 (BitVec.ofNat 256 j :: cnt :: base :: R)
        mem rdata (clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j) C' := by
    intro j hj C h
    exact ⟨_, ssl_block_513_taken hF (by simp; omega)
      (by rw [ugt_zero (by rw [ulit_toNat' _ (by omega)]; omega), isZero_zero]; decide) h⟩
  have hbody : ∀ v j, j + (v + 1) = cnt.toNat → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 513 (BitVec.ofNat 256 j :: cnt :: base :: R) mem
        rdata (clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j) C →
      ∃ j' C', j' + v = cnt.toNat ∧ RD fork stringStoreLiteBytecode msg g e0 513
        (BitVec.ofNat 256 j' :: cnt :: base :: R) mem rdata
        (clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j') C' := by
    intro v j hj C h
    have r522 := ssl_block_513_fallthrough hF (by simp; omega)
      (by rw [ugt_one (by rw [ulit_toNat' _ (by omega)]; omega)]; decide) h
    obtain ⟨_, -, r⟩ := ssl_block_522 hF (by simp; omega) hstatic r522
    simp only [ssl_block_522_stack, u256_one_add_ofNat] at r
    have e := clearDataWordsForwardFrom_succ_last (base := base) (owner := msg.currentTarget)
      (τ := τ0) 0 j
    rw [Nat.zero_add] at e
    rw [BitVec.add_comm, ← e] at r
    exact ⟨j + 1, _, by omega, r⟩
  obtain ⟨a', C', ha', r⟩ := RD.whileLoopGen (α := Nat) 513 535 (fun v j => j + v = cnt.toNat)
    (fun j => BitVec.ofNat 256 j :: cnt :: base :: R) (fun _ => mem) (fun _ => rdata)
    (fun j => clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j)
    (fun j => BitVec.ofNat 256 j :: cnt :: base :: R) (fun _ => mem) (fun _ => rdata)
    (fun j => clearDataWordsForwardFrom msg.currentTarget τ0 base (BitVec.ofNat 256 0) j)
    hexit hbody v j hj C h
  simp only [Nat.add_zero] at ha'
  subst ha'
  exact ⟨C', r⟩

variable {state : TransactionState}

/-- The header word of slot 0. -/
abbrev hdr0 (st : TransactionState) (msg : Message fork) : U256 :=
  st.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))

/-- The state `clearCurrent()` leaves: slot 0 zeroed, then (for a long value) its data words. -/
def clearFinal (msg : Message fork) (st : TransactionState) (n : Nat) : TransactionState :=
  if n < 32 then sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) 0
  else clearDataWordsForwardFrom msg.currentTarget
    (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256)) 0)
    (keccak (wordBytes 0)) (BitVec.ofNat 256 0) ((n + 31) / 32)

/-- From the reload of the length (pc 426): the second header decode, the `SSTORE` of slot 0, the
    data-word clearing, and the return of the length. -/
theorem clearTail {n : Nat} {y0 y1 y2 sel : U256} {mem : ByteArray} {C : Nat}
    (hstatic : msg.isStatic = false) (hm : CMem mem (BitVec.ofNat 256 n))
    (hd : solidityDecodeBytesLengthHeader (hdr0 st msg) = .ok n)
    (h : RD fork stringStoreLiteBytecode msg g e0 426
      (y0 :: y1 :: y2 :: BitVec.ofNat 256 n :: 0 :: 128 :: 0 :: 0 :: 153 :: [sel]) mem rdata st C) :
    RDret fork msg e0 (clearFinal msg st n) (wordBytes (BitVec.ofNat 256 n)) := by
  have hn := decodeHeader_lt hd
  have hNn : (BitVec.ofNat 256 n).toNat = n := ulit_toNat' n (by omega)
  have hN : (BitVec.ofNat 256 n).toNat < 2 ^ 255 := by omega
  have r453 := ssl_block_426 hF (by simp) hm.len h
  obtain ⟨_, -, r869⟩ := ssl_block_453 hF (by simp) r453
  obtain ⟨_, r465⟩ := lenRoutine_ok hF (by simp) (by jump_dest) hd r869
  by_cases hs : n < 32
  · obtain ⟨_, -, r477⟩ := ssl_block_465_fallthrough hF (by simp) hstatic
      (u256_gt31_eq_zero_of_lt32 (by omega)) r465
    have r449 := ssl_block_509 hF (by jump_dest) (ssl_block_477 hF (by simp) r477)
    have r153 := ssl_block_449 hF (by jump_dest) r449
    rw [clearFinal, ite_eq_left hs]
    exact ret153 hF (by simp) (hm.retMem hN) r153
  · have r483 := ssl_block_465_taken hF (by simp) hstatic
      (by rw [ult_one (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]; decide) r465
    obtain ⟨_, -, r483⟩ := r483
    have r511 := ssl_block_483 hF (by simp) (holds_writeWord hm.mod 0 0) (size_wordBytes _) r483
    have r513 := ssl_block_511 hF (by simp) r511
    have hcnt : (div ((31 : U256) + BitVec.ofNat 256 n) 32).toNat = (n + 31) / 32 := by
      rw [udiv_toNat, BitVec.toNat_add, hNn, show (31 : U256).toNat = 31 from rfl,
        Nat.mod_eq_of_lt (by omega), u256_32_toNat, Nat.add_comm]
    obtain ⟨_, r535⟩ := clearLoop hF (by simp) hstatic _ ((n + 31) / 32) 0 _ (by rw [hcnt]; omega) r513
    have r508 := ssl_block_535 hF (by jump_dest) r535
    have r449 := ssl_block_509 hF (by jump_dest) (ssl_block_508 hF r508)
    have r153 := ssl_block_449 hF (by jump_dest) r449
    rw [clearFinal, ite_eq_right hs, ← hcnt]
    exact ret153 hF (by simp) ((hm.write (by decide) 0).retMem hN) r153

/-- Static mode: the `SSTORE` of slot 0 (pc 468) halts. -/
theorem clearTailStatic {n : Nat} {y0 y1 y2 sel : U256} {mem : ByteArray} {C : Nat}
    (hstatic : msg.isStatic = true) (hm : CMem mem (BitVec.ofNat 256 n))
    (hd : solidityDecodeBytesLengthHeader (hdr0 st msg) = .ok n)
    (h : RD fork stringStoreLiteBytecode msg g e0 426
      (y0 :: y1 :: y2 :: BitVec.ofNat 256 n :: 0 :: 128 :: 0 :: 0 :: 153 :: [sel]) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r453 := ssl_block_426 hF (by simp) hm.len h
  obtain ⟨_, -, r869⟩ := ssl_block_453 hF (by simp) r453
  obtain ⟨_, r465⟩ := lenRoutine_ok hF (by simp) (by jump_dest) hd r869
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 465) rfl
  have r1 := r465.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by simp)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by simp)
  have d3 := d2.next 1 rfl
  exact r3.sstoreStatic d3.head hstatic

/-! ## The whole call -/

variable {substate : Substate}

/-- `clearCurrent()` from the dispatcher to the reload of the length (pc 426). -/
theorem sslX_clearTo426 (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) = true) {n : Nat}
    (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .ok n) :
    ∃ (y0 y1 y2 : U256) (m' : ByteArray) (C' : Nat), CMem m' (BitVec.ofNat 256 n) ∧
      RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 426
        (y0 :: y1 :: y2 :: BitVec.ofNat 256 n :: 0 :: 128 :: 0 :: 0 :: 153 :: [solcSelectorWord msg])
        m' .empty state C' := by
  have hn := decodeHeader_lt hd
  obtain ⟨_, h⟩ := sslX_dispClearCurrent hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize h0 h2 hm
  obtain ⟨_, -, r869⟩ := ssl_block_293 hF (by simp) (ssl_block_145 hF (by simp) h)
  obtain ⟨_, r307⟩ := lenRoutine_ok hF (by simp) (by jump_dest) hd r869
  obtain ⟨_, -, r869'⟩ := ssl_block_307 hF (by simp) solcFreePtrMem_holds64 r307
  obtain ⟨_, r351⟩ := lenRoutine_ok hF (by simp) (by jump_dest) hd r869'
  exact clearCopy hF (by simp) (by rw [ulit_toNat' _ (by omega)]; omega)
    (cmem_init (BitVec.ofNat 256 n)) r351

/-- `clearCurrent()` on a malformed header: the first decode panics. -/
theorem sslX_clearCurrent_rev (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) = true)
    (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .revert) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := sslX_dispClearCurrent hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize h0 h2 hm
  obtain ⟨_, -, r869⟩ := ssl_block_293 hF (by simp) (ssl_block_145 hF (by simp) h)
  exact lenRoutine_rev hF (by simp) hd r869

/-- `clearCurrent()` on a well-formed header: returns the length, leaving `clearFinal`. -/
theorem sslX_clearCurrent_ok (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) = true)
    (hstatic : msg.isStatic = false) {n : Nat}
    (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .ok n) :
    RDret fork msg (startFrame msg state substate g) (clearFinal msg state n)
      (wordBytes (BitVec.ofNat 256 n)) := by
  obtain ⟨_, _, _, _, _, hm', r⟩ := sslX_clearTo426 hF (substate := substate) hcode hg hwv hsz
    hsize h0 h2 hm hd
  exact clearTail hF hstatic hm' hd r

/-- `clearCurrent()` in static mode on a well-formed header: the `SSTORE` halts. -/
theorem sslX_clearCurrent_static (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) = true)
    (hstatic : msg.isStatic = true) {n : Nat}
    (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .ok n) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, _, _, _, _, hm', r⟩ := sslX_clearTo426 hF (substate := substate) hcode hg hwv hsz
    hsize h0 h2 hm hd
  exact clearTailStatic hF hstatic hm' hd r

end Runs

end StringStoreLite
