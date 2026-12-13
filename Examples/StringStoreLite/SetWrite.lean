import Examples.StringStoreLite.SetClean

/-!
# StringStoreLite — `set(string)`: the storage write

From the cleanup (pc 1394) on: the stale-word clearing (`SetClean`), then

* a short new value (pc 1405 → 1423): its packed word — the first payload word, masked to the
  length, or-ed with `2 * len` — stored at slot 0 (pc 1446);
* a long new value (pc 1405 → 1454): the loop at pc 1470 stores the whole data words (pc 1479),
  a partial last word is masked and stored (pc 1516 → 1532), and the header `2 * len + 1` is stored
  at slot 0 (pc 1536);

and the length is returned (pc 1549 → 261 → 93).  In static mode the first `SSTORE` halts: the
first stale-word store (pc 1125), else that of pc 1448 (short) or pc 1484 (long); the generated
summaries cover only non-static `SSTORE`s, so these are hand-stepped.
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.StringStoreLite.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Words -/

theorem SMem.retMem {mem : ByteArray} {L : U256} {pay : ByteArray} (h : SMem mem L pay)
    (hL : L.toNat < 2 ^ 255) : RetMem mem (solcBytesReturnFreePtr L) :=
  ⟨h.mod, h.fp, by rw [freePtr_toNat hL]; omega, by rw [freePtr_toNat hL]; omega⟩

/-- A word read across the end of a buffer: the bytes there, then zeros. -/
theorem loadWord_padded (pay : ByteArray) {k r : Nat} (hsize : pay.size = 32 * k + r)
    (hr : r ≤ 32) :
    loadWord pay (32 * k) 32 = BitVec.ofNat 256 (ByteOrder.ofBE (bufferRead pay (32 * k) r ++
      List.replicate (32 - (bufferRead pay (32 * k) r).length) 0)) := by
  unfold loadWord
  rw [bufferRead_length]
  congr 2
  have := bufferRead_add pay (32 * k) r (32 - r)
  rw [Nat.add_sub_cancel' hr] at this
  rw [this, bufferRead_of_size_le (start := 32 * k + r) (32 - r) (by omega)]

/-- The last, partial data word is unchanged by solc's tail mask. -/
theorem tailMask_eq {pay : ByteArray} {L : U256} {k : Nat}
    (hsize : pay.size = 32 * k + L.toNat % 32) :
    longDataTailMaskedWord (loadWord pay (32 * k) 32) L = loadWord pay (32 * k) 32 :=
  longDataTailMaskedWord_padded (bytes := bufferRead pay (32 * k) (L.toNat % 32))
    (by rw [bufferRead_length]) (loadWord_padded pay hsize (by omega))

/-- The packed word solc computes for a short value. -/
abbrev shortWord (v L : U256) : U256 :=
  bitwiseOr (bitwiseAnd v (bitwiseNot (bitwiseShr ((8 : U256) * L) (bitwiseNot 0)))) ((2 : U256) * L)

theorem byteArray_eq_empty {b : ByteArray} (h : b.size = 0) : b = ByteArray.empty := by
  cases b with
  | mk d =>
    have : d = #[] := Array.eq_empty_of_size_eq_zero h
    subst this; rfl

theorem shortWord_zero : shortWord 0 0 = 0 := by decide

theorem shortWord_eq {pay : ByteArray} {L : U256} (hsize : pay.size = L.toNat) (hs : L.toNat < 32) :
    shortWord (loadWord pay 0 32) L = solidityShortBytesWord pay := by
  have hL31 : bitwiseAnd L 31 = L := BitVec.eq_of_toNat_eq (by rw [u256_land_31_toNat]; omega)
  have hmask := tailMask_eq (pay := pay) (L := L) (k := 0) (by rw [hsize]; omega)
  unfold longDataTailMaskedWord at hmask
  rw [hL31, Nat.mul_zero] at hmask
  unfold shortWord solidityShortBytesWord
  rw [hmask]
  unfold bitwiseOr
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hsize, show (2 : U256).toNat = 2 from rfl]
  have := L.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Runs -/

/-- The data-word stores, one more word. -/
theorem dataWords_succ (a : Address) (τ : TransactionState) (base : U256) (pay : ByteArray)
    (j : Nat) :
    solidityDataWordsForwardFrom a τ base pay 0 (j + 1) =
      sstoreState (solidityDataWordsForwardFrom a τ base pay 0 j) a
        (U256.toBeBytes (solidityBytesDataSlot base j)) (loadWord pay (32 * j) 32) := by
  rw [solidityDataWordsForwardFrom_append, Nat.zero_add, Nat.mul_comm]
  rfl

/-- The state after the stale-word clearing. -/
abbrev cleanState (a : Address) (st : TransactionState) (O L : U256) : TransactionState :=
  clearDataWordsForwardFrom a st (dataBase + BitVec.ofNat 256 (cleanStart L.toNat))
    (BitVec.ofNat 256 0) (cleanCount O.toNat L.toNat)

theorem cleanCount_lt {O L : U256} : cleanCount O.toNat L.toNat < 2 ^ 256 := by
  have := O.isLt
  unfold cleanCount; split <;> omega

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {rdata : ByteArray}
include hF

/-- The stale-word clearing (pc 1394 → 1405). -/
theorem cleanRun {O L : U256} {pay mem : ByteArray} {R : List U256} {st : TransactionState}
    {C : Nat} (hR : R.length + 64 ≤ 1024) (hstatic : msg.isStatic = false) (hm : SMem mem L pay)
    (hO : O.toNat < 2 ^ 255) (hL : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1394 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    ∃ (mem' : ByteArray) (C' : Nat), SMem mem' L pay ∧
      RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem' rdata
        (cleanState msg.currentTarget st O L) C' := by
  by_cases hskip : O.toNat ≤ 31 ∨ O.toNat ≤ L.toNat
  · have hc : cleanCount O.toNat L.toNat = 0 := by unfold cleanCount; rw [ite_eq_left hskip]
    obtain ⟨_, r⟩ := cleanSkip hF hR hskip h
    have e : cleanState msg.currentTarget st O L = st := by rw [cleanState, hc]; rfl
    rw [e]
    exact ⟨mem, _, hm, r⟩
  · have h31 : ¬ O.toNat ≤ 31 := fun h => hskip (Or.inl h)
    have hOL : ¬ O.toNat ≤ L.toNat := fun h => hskip (Or.inr h)
    obtain ⟨R', _, hR', -, k2, r⟩ := cleanTo1164 hF hR hm.mod hO hL h31 hOL h
    obtain ⟨_, r'⟩ := cleanLoop hF (by omega) hstatic st _ 0 _ (Nat.zero_add _) r
    obtain ⟨_, r''⟩ := k2 _ _ _ r'
    rw [ulit_toNat' _ cleanCount_lt] at r''
    exact ⟨_, _, hm.write0 0, r''⟩

/-- Static mode: the clearing halts at its first `SSTORE`, unless there is nothing to clear. -/
theorem cleanRunStatic {O L : U256} {pay mem : ByteArray} {R : List U256} {st : TransactionState}
    {C : Nat} (hR : R.length + 64 ≤ 1024) (hstatic : msg.isStatic = true) (hm : SMem mem L pay)
    (hO : O.toNat < 2 ^ 255) (hL : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1394 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    RDstatic fork msg e0 ∨ ∃ (mem' : ByteArray) (C' : Nat), SMem mem' L pay ∧
      RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem' rdata st C' := by
  by_cases hskip : O.toNat ≤ 31 ∨ O.toNat ≤ L.toNat
  · obtain ⟨_, r⟩ := cleanSkip hF hR hskip h
    exact Or.inr ⟨mem, _, hm, r⟩
  · have h31 : ¬ O.toNat ≤ 31 := fun h => hskip (Or.inl h)
    have hOL : ¬ O.toNat ≤ L.toNat := fun h => hskip (Or.inr h)
    obtain ⟨R', _, hR', -, k2, r⟩ := cleanTo1164 hF hR hm.mod hO hL h31 hOL h
    by_cases hc : cleanCount O.toNat L.toNat = 0
    · have r' := ssl_block_1164_taken hF (by simp; omega) (by rw [hc]; decide) r
      obtain ⟨_, r''⟩ := k2 st _ 0 r'
      exact Or.inr ⟨_, _, hm.write0 0, r''⟩
    · exact Or.inl (cleanStatic hF (by omega) hstatic
        (by rw [ult_one (by rw [ulit_toNat' _ cleanCount_lt]; simp; omega)]; decide) r)

/-- A short value: to the packed word's computation (pc 1436), with the payload word loaded. -/
theorem shortTo1436 {O L : U256} {pay mem : ByteArray} {R : List U256} {st : TransactionState}
    {C : Nat} (hR : R.length + 128 ≤ 1024) (hm : SMem mem L pay) (hsize : pay.size = L.toNat)
    (hs : L.toNat < 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    ∃ (v : U256) (C' : Nat), shortWord v L = solidityShortBytesWord pay ∧
      RD fork stringStoreLiteBytecode msg g e0 1436
        (v :: greaterThan L 31 :: 32 :: O :: L :: 0 :: 128 :: R) mem rdata st C' := by
  have r1423 := ssl_block_1405_fallthrough hF (by simp; omega)
    (by rw [ugt_zero (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]; decide) h
  by_cases hL0 : L = 0
  · subst hL0
    have hp := byteArray_eq_empty (b := pay) (by rw [hsize]; rfl)
    subst hp
    exact ⟨0, _, by rw [shortWord_zero]; rfl, ssl_block_1423_taken hF (by simp; omega) (by decide) r1423⟩
  · have r1430 := ssl_block_1423_fallthrough hF (by simp; omega) (isZero_eq_zero_of_ne hL0) r1423
    have hw := hm.word (j := 0) (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at hw
    exact ⟨_, _, shortWord_eq hsize hs, ssl_block_1430 hF (by simp; omega) hw r1430⟩

/-- A short value: the packed word computed (pc 1436 → 1446), about to be stored. -/
theorem shortTo1446 {v x O L : U256} {mem : ByteArray} {R : List U256} {st : TransactionState}
    {C : Nat} (hR : R.length + 128 ≤ 1024)
    (h : RD fork stringStoreLiteBytecode msg g e0 1436 (v :: x :: 32 :: O :: L :: 0 :: 128 :: R)
      mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 1446
      (shortWord v L :: v :: x :: 32 :: O :: L :: 0 :: 128 :: R) mem rdata st C' := by
  have r1323 := ssl_block_1436 hF (by simp; omega) h
  have r1295 := ssl_block_1323 hF (by simp; omega) r1323
  have r1283 := ssl_block_1295 hF (by simp; omega) r1295
  have r1310 := ssl_block_1283 hF (by simp; omega) (by jump_dest) r1283
  have r1334 := ssl_block_1310 hF (by simp; omega) (by jump_dest) r1310
  exact ⟨_, ssl_block_1334 hF (by simp; omega) (by jump_dest) r1334⟩

/-- The return of the length (pc 1549 → 261 → 93). -/
theorem setReturn {x0 x1 x2 L a0 a1 a2 a3 : U256} {pay mem : ByteArray} {R : List U256}
    {st : TransactionState} {C : Nat} (hR : R.length + 200 ≤ 1024) (hm : SMem mem L pay)
    (hL : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1549
      (x0 :: x1 :: x2 :: L :: 0 :: 128 :: 261 :: a0 :: 128 :: a1 :: a2 :: a3 :: 93 :: R)
      mem rdata st C) :
    RDret fork msg e0 st (wordBytes L) := by
  unfold ABI.solcMaxU64 at hL
  have r261 := ssl_block_1549 hF (by jump_dest) h
  have r93 := ssl_block_261 hF (by simp; omega) hm.len (by jump_dest) r261
  exact ret93 hF (by omega) (hm.retMem (by omega)) r93

/-- A short value: stored packed at slot 0, and its length returned. -/
theorem shortWrite {O L a0 a1 a2 a3 : U256} {pay mem : ByteArray} {R : List U256}
    {st : TransactionState} {C : Nat} (hR : R.length + 200 ≤ 1024) (hstatic : msg.isStatic = false)
    (hm : SMem mem L pay) (hsize : pay.size = L.toNat) (hs : L.toNat < 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405
      (O :: L :: 0 :: 128 :: 261 :: a0 :: 128 :: a1 :: a2 :: a3 :: 93 :: R) mem rdata st C) :
    RDret fork msg e0
      (sstoreState st msg.currentTarget (U256.toBeBytes 0) (solidityShortBytesWord pay))
      (wordBytes L) := by
  obtain ⟨v, _, hv, r⟩ := shortTo1436 hF (by simp; omega) hm hsize hs h
  obtain ⟨_, r1446⟩ := shortTo1446 hF (by simp; omega) r
  obtain ⟨_, -, r1549⟩ := ssl_block_1446 hF (by simp; omega) hstatic r1446
  rw [← hv]
  exact setReturn hF hR hm (by unfold ABI.solcMaxU64; omega) r1549

/-- A short value in static mode: the `SSTORE` of pc 1448 halts. -/
theorem shortWriteStatic {O L : U256} {pay mem : ByteArray} {R : List U256}
    {st : TransactionState} {C : Nat} (hR : R.length + 128 ≤ 1024) (hstatic : msg.isStatic = true)
    (hm : SMem mem L pay) (hsize : pay.size = L.toNat) (hs : L.toNat < 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  obtain ⟨v, _, -, r⟩ := shortTo1436 hF (by simp; omega) hm hsize hs h
  obtain ⟨_, r1446⟩ := shortTo1446 hF (by simp; omega) r
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1446) rfl
  have r1 := r1446.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by simp; omega)
  have d2 := d1.next 1 rfl
  exact r2.sstoreStatic d2.head hstatic

/-- The stack of the data-word loop (pc 1470) at word `j`. -/
abbrev longStk (O L : U256) (R : List U256) (j : Nat) : List U256 :=
  BitVec.ofNat 256 (32 * j) :: (dataBase + BitVec.ofNat 256 j) :: bitwiseAnd L (bitwiseNot 31) ::
    greaterThan L 31 :: ((32 : U256) + BitVec.ofNat 256 (32 * j)) :: O :: L :: 0 :: 128 :: R

/-- A long value: to the data-word loop (pc 1405 → 1470). -/
theorem longTo1470 {O L : U256} {mem : ByteArray} {R : List U256} {st : TransactionState}
    {C : Nat} (hR : R.length + 128 ≤ 1024) (hmod : mem.size % 32 = 0) (hs : ¬ L.toNat < 32)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 1470 (longStk O L R 0) (writeWord mem 0 0)
      rdata st C' := by
  have r1454 := ssl_block_1405_taken hF (by simp; omega)
    (by rw [ugt_one (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]; decide) h
  have r917 := ssl_block_1454 hF (by simp; omega) r1454
  have r1468 := ssl_block_917 hF (by simp; omega) (holds_writeWord hmod 0 0) (size_wordBytes _)
    (by jump_dest) r917
  have e : longStk O L R 0 = (0 : U256) :: dataBase :: bitwiseAnd L (bitwiseNot 31) ::
      greaterThan L 31 :: 32 :: O :: L :: 0 :: 128 :: R := by unfold longStk; simp
  rw [e]
  exact ⟨_, ssl_block_1468 hF (by simp; omega) r1468⟩

omit hF in
theorem longStride_toNat {L : U256} {j : Nat} (hL : L.toNat ≤ ABI.solcMaxU64)
    (hj : 32 * j < L.toNat) :
    ((128 : U256) + ((32 : U256) + BitVec.ofNat 256 (32 * j))).toNat = 160 + 32 * j := by
  unfold ABI.solcMaxU64 at hL
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (128 : U256).toNat = 128 from rfl, show (32 : U256).toNat = 32 from rfl]
  rw [Nat.mod_eq_of_lt (a := 32 * j) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The data-word loop (pc 1470): the whole data words stored. -/
theorem longLoop {O L : U256} {pay mem : ByteArray} {R : List U256} (hR : R.length + 128 ≤ 1024)
    (hstatic : msg.isStatic = false) (hm : SMem mem L pay) (hsize : pay.size = L.toNat)
    (hL : L.toNat ≤ ABI.solcMaxU64) (τ0 : TransactionState) :
    ∀ v j C, j + v = L.toNat / 32 →
      RD fork stringStoreLiteBytecode msg g e0 1470 (longStk O L R j) mem rdata
        (solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j) C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 1507 (longStk O L R (L.toNat / 32)) mem rdata
        (solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 (L.toNat / 32)) C' := by
  intro v j C hj h
  have hLlt : L.toNat < 2 ^ 64 := by unfold ABI.solcMaxU64 at hL; omega
  have hcut := longDataCutoff_toNat L
  have hexit : ∀ j, j + 0 = L.toNat / 32 → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 1470 (longStk O L R j) mem rdata
        (solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j) C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 1507 (longStk O L R j) mem rdata
        (solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j) C' := by
    intro j hj C h
    exact ⟨_, ssl_block_1470_taken hF (by simp; omega)
      (by rw [ult_zero (by rw [hcut, ulit_toNat' _ (by omega)]; omega), isZero_zero]; decide) h⟩
  have hbody : ∀ v j, j + (v + 1) = L.toNat / 32 → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 1470 (longStk O L R j) mem rdata
        (solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j) C →
      ∃ j' C', j' + v = L.toNat / 32 ∧ RD fork stringStoreLiteBytecode msg g e0 1470
        (longStk O L R j') mem rdata
        (solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j') C' := by
    intro v j hj C h
    have hjL : 32 * j + 32 ≤ L.toNat := by omega
    have r1479 := ssl_block_1470_fallthrough hF (by simp; omega)
      (by rw [ult_one (by rw [hcut, ulit_toNat' _ (by omega)]; omega)]; decide) h
    have hw := hm.word (j := j) (by omega)
    rw [← longStride_toNat (j := j) hL (by omega)] at hw
    obtain ⟨_, -, r⟩ := ssl_block_1479 hF (by simp; omega) hw hstatic r1479
    have e1 : BitVec.ofNat 256 (32 * j) + 32 = BitVec.ofNat 256 (32 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (32 : U256).toNat = 32 from rfl]
      omega
    have e2 : dataBase + BitVec.ofNat 256 j + 1 = dataBase + BitVec.ofNat 256 (j + 1) := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 256 j) 1, u256_one_add_ofNat]
    have e3 : (32 : U256) + BitVec.ofNat 256 (32 * j) + 32 =
        (32 : U256) + BitVec.ofNat 256 (32 * (j + 1)) := by
      rw [BitVec.add_assoc, e1]
    simp only [ssl_block_1479_stack, e1, e2, e3] at r
    refine ⟨j + 1, ?_⟩
    rw [dataWords_succ]
    exact ⟨_, by omega, r⟩
  obtain ⟨a', C', ha', r⟩ := RD.whileLoopGen (α := Nat) 1470 1507 (fun v j => j + v = L.toNat / 32)
    (fun j => longStk O L R j) (fun _ => mem) (fun _ => rdata)
    (fun j => solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j)
    (fun j => longStk O L R j) (fun _ => mem) (fun _ => rdata)
    (fun j => solidityDataWordsForwardFrom msg.currentTarget τ0 0 pay 0 j)
    hexit hbody v j hj C h
  simp only [Nat.add_zero] at ha'
  subst ha'
  exact ⟨C', r⟩

/-- A long value: the header stored (pc 1536) and the length returned. -/
theorem longEnd {x0 x1 x2 x3 x4 O L a0 a1 a2 a3 : U256} {pay mem : ByteArray} {R : List U256}
    {st : TransactionState} {C : Nat} (hR : R.length + 200 ≤ 1024) (hstatic : msg.isStatic = false)
    (hm : SMem mem L pay) (hL : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1536
      (x0 :: x1 :: x2 :: x3 :: x4 :: O :: L :: 0 :: 128 :: 261 :: a0 :: 128 :: a1 :: a2 :: a3 :: 93 :: R)
      mem rdata st C) :
    RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes 0) (L * 2 + 1))
      (wordBytes L) := by
  obtain ⟨_, -, r⟩ := ssl_block_1536 hF (by simp; omega) hstatic h
  exact setReturn hF hR hm hL r

/-- A long value: its data words and header stored, and its length returned. -/
theorem longWrite {O L a0 a1 a2 a3 : U256} {pay mem : ByteArray} {R : List U256}
    {st : TransactionState} {C : Nat} (hR : R.length + 200 ≤ 1024) (hstatic : msg.isStatic = false)
    (hm : SMem mem L pay) (hsize : pay.size = L.toNat) (hs : ¬ L.toNat < 32)
    (hL : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405
      (O :: L :: 0 :: 128 :: 261 :: a0 :: 128 :: a1 :: a2 :: a3 :: 93 :: R) mem rdata st C) :
    RDret fork msg e0
      (sstoreState (solidityDataWordsForwardFrom msg.currentTarget st 0 pay 0 ((L.toNat + 31) / 32))
        msg.currentTarget (U256.toBeBytes 0) (L * 2 + 1))
      (wordBytes L) := by
  have hLlt : L.toNat < 2 ^ 64 := by unfold ABI.solcMaxU64 at hL; omega
  have hcut := longDataCutoff_toNat L
  have hm' := hm.write0 0
  obtain ⟨_, r1470⟩ := longTo1470 hF (by simp; omega) hm.mod hs h
  obtain ⟨_, r1507⟩ := longLoop hF (by simp; omega) hstatic hm' hsize hL st _ 0 _ (Nat.zero_add _)
    r1470
  by_cases hr : L.toNat % 32 = 0
  · have r1536 := ssl_block_1507_taken hF (by simp; omega)
      (by rw [ult_zero (by rw [hcut]; omega), isZero_zero]; decide) r1507
    rw [show (L.toNat + 31) / 32 = L.toNat / 32 by omega]
    exact longEnd hF hR hstatic hm' hL r1536
  · have r1516 := ssl_block_1507_fallthrough hF (by simp; omega)
      (by rw [ult_one (by rw [hcut]; omega)]; decide) r1507
    have hw := hm'.word (j := L.toNat / 32) (by omega)
    rw [← longStride_toNat (j := L.toNat / 32) hL (by omega)] at hw
    have r1295 := ssl_block_1516 hF (by simp; omega) hw r1516
    have r1283 := ssl_block_1295 hF (by simp; omega) r1295
    have r1310 := ssl_block_1283 hF (by simp; omega) (by jump_dest) r1283
    have r1532 := ssl_block_1310 hF (by simp; omega) (by jump_dest) r1310
    obtain ⟨_, -, r1536⟩ := ssl_block_1532 hF (by simp; omega) hstatic r1532
    have hmask := tailMask_eq (pay := pay) (L := L) (k := L.toNat / 32) (by omega)
    unfold longDataTailMaskedWord at hmask
    simp only [ssl_block_1532_stack, hmask] at r1536
    rw [show (L.toNat + 31) / 32 = L.toNat / 32 + 1 by omega, dataWords_succ]
    exact longEnd hF hR hstatic hm' hL r1536

/-- A long value in static mode: the first data word's `SSTORE` (pc 1484) halts. -/
theorem longWriteStatic {O L : U256} {pay mem : ByteArray} {R : List U256}
    {st : TransactionState} {C : Nat} (hR : R.length + 128 ≤ 1024) (hstatic : msg.isStatic = true)
    (hm : SMem mem L pay) (hsize : pay.size = L.toNat) (hs : ¬ L.toNat < 32)
    (hL : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have hLlt : L.toNat < 2 ^ 64 := by unfold ABI.solcMaxU64 at hL; omega
  have hcut := longDataCutoff_toNat L
  obtain ⟨_, r1470⟩ := longTo1470 hF (by simp; omega) hm.mod hs h
  have r1479 := ssl_block_1470_fallthrough hF (by simp; omega)
    (by rw [ult_one (by rw [hcut, ulit_toNat' _ (by omega)]; omega)]; decide) r1470
  have hw := (hm.write0 0).word (j := 0) (by omega)
  rw [← longStride_toNat (j := 0) hL (by omega)] at hw
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1470) rfl).drop 7 1479 rfl
  have r1 := r1479.dup5 d0.head (by simp; omega)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup10 d1.head (by simp; omega)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.mloadHolds d3.head hw
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by simp; omega)
  have d5 := d4.next 1 rfl
  exact r5.sstoreStatic d5.head hstatic

end Runs

end StringStoreLite
