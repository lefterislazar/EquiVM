import Reasoning.Memory

/-!
# Memory write cascades

A trace often builds memory by a chronological list of MSTOREs.  This module composes the
single-write facts of `Reasoning.Memory` (`writeWord`, the memory after one MSTORE) over a list of
writes: the size the memory ends with, the bytes a window outside every write keeps, and the word
the last write to a place leaves there.

EthLib grows memory in words of 32 bytes before each write, so sizes round up with `ceil32`, and
every lemma assumes a memory whose size is a multiple of 32, as every frame's is.
-/

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic

namespace Reasoning.Theory

/-- Chronological cascade of MSTOREs, each a place and a word. -/
def writeCascade (mem : ByteArray) (writes : List (U256 × U256)) : ByteArray :=
  writes.foldl (fun m w => writeWord m w.1 w.2) mem

/-- The memory size after the same cascade, ignoring byte contents. -/
def writeCascadeSize : Nat → List (U256 × U256) → Nat
  | size, [] => size
  | size, (off, _) :: rest => writeCascadeSize (max size (ceil32 (off.toNat + 32))) rest

/-- A read window that lies inside memory and outside every write of the cascade. -/
def WindowDisjointFromWrites : Nat → Nat → List (U256 × U256) → Prop
  | _, _, [] => True
  | read, len, (off, _) :: rest =>
      (read + len ≤ off.toNat ∨ off.toNat + 32 ≤ read) ∧ WindowDisjointFromWrites read len rest

@[simp] theorem writeCascade_nil (mem : ByteArray) : writeCascade mem [] = mem := rfl

theorem writeCascade_cons (mem : ByteArray) (off word : U256)
    (rest : List (U256 × U256)) :
    writeCascade mem ((off, word) :: rest) = writeCascade (writeWord mem off word) rest := by
  simp only [writeCascade, List.foldl_cons]

theorem writeCascade_append (mem : ByteArray) (before after : List (U256 × U256)) :
    writeCascade mem (before ++ after) = writeCascade (writeCascade mem before) after := by
  induction before generalizing mem with
  | nil => rfl
  | cons write rest ih =>
      rcases write with ⟨off, word⟩
      simpa [writeCascade_cons] using ih (writeWord mem off word)

@[simp] theorem writeCascadeSize_nil (size : Nat) : writeCascadeSize size [] = size := rfl

@[simp] theorem writeCascadeSize_cons (size : Nat) (off word : U256)
    (rest : List (U256 × U256)) :
    writeCascadeSize size ((off, word) :: rest) =
      writeCascadeSize (max size (ceil32 (off.toNat + 32))) rest := rfl

theorem writeCascade_size_mod {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (writes : List (U256 × U256)) : (writeCascade mem writes).size % 32 = 0 := by
  induction writes generalizing mem with
  | nil => exact hmod
  | cons write rest ih =>
      rcases write with ⟨off, word⟩
      exact ih (size_writeWord_mod hmod off word)

theorem writeCascade_size {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (writes : List (U256 × U256)) :
    (writeCascade mem writes).size = writeCascadeSize mem.size writes := by
  induction writes generalizing mem with
  | nil => rfl
  | cons write rest ih =>
      rcases write with ⟨off, word⟩
      rw [writeCascade_cons, writeCascadeSize_cons, ih (size_writeWord_mod hmod off word),
        size_writeWord hmod]

theorem writeCascade_size_of_base {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (writes : List (U256 × U256)) {base out : Nat} (hbase : mem.size = base)
    (hsize : writeCascadeSize base writes = out) :
    (writeCascade mem writes).size = out := by
  rw [writeCascade_size hmod, hbase, hsize]

theorem le_writeCascadeSize (size : Nat) (writes : List (U256 × U256)) :
    size ≤ writeCascadeSize size writes := by
  induction writes generalizing size with
  | nil => exact Nat.le_refl _
  | cons write rest ih =>
      rcases write with ⟨off, word⟩
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem le_size_writeCascade {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (writes : List (U256 × U256)) : mem.size ≤ (writeCascade mem writes).size := by
  rw [writeCascade_size hmod]; exact le_writeCascadeSize _ _

/-- A window outside every write keeps its bytes. -/
theorem writeCascade_read_preserved {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (writes : List (U256 × U256)) {read len : Nat} (hwin : read + len ≤ mem.size)
    (hd : WindowDisjointFromWrites read len writes) :
    memoryReadBytes (writeCascade mem writes) read len = memoryReadBytes mem read len := by
  induction writes generalizing mem with
  | nil => rfl
  | cons write rest ih =>
      rcases write with ⟨off, word⟩
      rcases hd with ⟨hd, hrest⟩
      rw [writeCascade_cons,
        ih (size_writeWord_mod hmod off word)
          (Nat.le_trans hwin (le_size_writeWord hmod off word)) hrest,
        memoryReadBytes_writeWord_of_disjoint hmod word hwin hd]

/-- The bytes of the first write, which the rest leaves alone. -/
theorem writeCascade_read_word_of_head {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (off word : U256) (rest : List (U256 × U256))
    (hd : WindowDisjointFromWrites off.toNat 32 rest) :
    memoryReadBytes (writeCascade mem ((off, word) :: rest)) off.toNat 32 = wordBytes word := by
  rw [writeCascade_cons,
    writeCascade_read_preserved (size_writeWord_mod hmod off word) rest
      (add_le_size_writeWord hmod off word) hd,
    memoryReadBytes_writeWord_self hmod]

/-- MLOAD of the first write's place, which the rest leaves alone, gives its word. -/
theorem writeCascade_mload_word_of_head {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (off word : U256) (rest : List (U256 × U256))
    (hd : WindowDisjointFromWrites off.toNat 32 rest) :
    loadWord (memoryReadBytes (writeCascade mem ((off, word) :: rest)) off.toNat 32) 0 32 =
      word := by
  rw [writeCascade_read_word_of_head hmod off word rest hd, loadWord_wordBytes]

/-- A window that a later write does not touch, after a cascade whose writes all precede it. -/
theorem writeWord_read_preserved_of_disjoint {mem : ByteArray} {off : U256} {read len : Nat}
    (hmod : mem.size % 32 = 0) (word : U256) (hwin : read + len ≤ mem.size)
    (hd : read + len ≤ off.toNat ∨ off.toNat + 32 ≤ read) :
    memoryReadBytes (writeWord mem off word) read len = memoryReadBytes mem read len :=
  memoryReadBytes_writeWord_of_disjoint hmod word hwin hd

/-! ## Scratch writes above the hashed words

Writes at or past 64 leave the scratch words of a mapping hash in place, and writes to the scratch
words leave the free memory pointer at 64 in place. -/

/-- The free memory pointer word at 64 survives the two scratch writes of a mapping hash. -/
theorem twoWordHashMem_read64_preserve (key slot : U256) {mem : ByteArray}
    (hmod : mem.size % 32 = 0) (h : 96 ≤ mem.size) :
    memoryReadBytes (twoWordHashMem key slot mem) 64 32 = memoryReadBytes mem 64 32 := by
  unfold twoWordHashMem
  have hm1 := size_writeWord_mod hmod (0 : U256) key
  rw [memoryReadBytes_writeWord_of_disjoint hm1 slot
      (Nat.le_trans h (le_size_writeWord hmod _ _)) (.inr (by decide)),
    memoryReadBytes_writeWord_of_disjoint hmod key h (.inr (by decide))]

end Reasoning.Theory
