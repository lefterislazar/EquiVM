import Reasoning.BytecodePatching
import Reasoning.Reach

/-!
# Vyper immutable runtime suffixes

Vyper 0.4.3 allocates immutables in a code section appended by the constructor.
Offsets below are relative to that section, as reported by `code_layout`.
Each supported scalar occupies one 32-byte slot. `bytesN` values use Vyper's
left-aligned in-memory representation; numeric values and addresses use the
ordinary big-endian word representation.

What the EVM reads is stated with `Holds` (EthLib's "memory holds these bytes from there"): the
runtime holds each slot's bytes, and a CODECOPY from the section leaves them in memory.  A 32-byte
CODECOPY of a scalar slot is the MSTORE of its word (`Layout.codecopy_write_scalar`).
-/

namespace Reasoning.VyperImmutables

open Stele EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open Reasoning.Theory Reasoning.Reach

structure Slot where
  name : String
  offset : Nat
  length : Nat
  deriving Repr, DecidableEq

structure Layout where
  slots : List Slot
  size : Nat
  deriving Repr

/-- `n` zero bytes: the immutable section before the constructor fills it. -/
def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

@[simp] theorem size_zeroBytes (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

/-- Scalar representation of a Stele value in Vyper's immutable code section. -/
def scalarBytes? (v : Value) : Option ByteArray :=
  match v with
  | .fixedBytes _ bs =>
      if bs.length ≤ 32 then
        some (ByteArray.mk ((bs ++ List.replicate (32 - bs.length) 0).toArray))
      else none
  | _ => (valueToWord v).map wordBytes

/-- Turn a scalar Stele immutable into the word used by runtime summaries.
    For `bytesN`, `scalarBytes?` has already placed the bytes on the left. -/
def wordsOf (imms : Store) (name : String) : U256 :=
  loadWord (((imms.get? name).bind scalarBytes?).getD (zeroBytes 32)) 0 32

/-- One compiler-reported slot and its constructor value. -/
def Slot.patch? (slot : Slot) (imms : Store) : Option (Nat × ByteArray) := do
  if slot.length != 32 then none else
  let v ← imms.get? slot.name
  let encoded ← scalarBytes? v
  return (slot.offset, encoded)

def Layout.patches? (layout : Layout) (imms : Store) : Option (List (Nat × ByteArray)) :=
  layout.slots.mapM (·.patch? imms)

/-- Encode the suffix from the compiler's slot layout and a valuation. -/
def Layout.suffix? (layout : Layout) (imms : Store) : Option ByteArray := do
  let patches ← layout.patches? imms
  patchRuntime (zeroBytes layout.size) patches

/-- Scalar-only word valuation of a compiler-reported immutable layout.
    Compound immutable entries require a separate flattening rule. -/
def Layout.suffixWords (layout : Layout) (words : String → U256) : ByteArray :=
  (patchRuntime (zeroBytes layout.size)
    (layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name))))).getD
    (zeroBytes layout.size)

theorem Layout.suffixWords_size (layout : Layout) (words : String → U256) :
    (layout.suffixWords words).size = layout.size := by
  unfold Layout.suffixWords
  cases hpatch : patchRuntime (zeroBytes layout.size)
      (layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name)))) with
  | none => simp
  | some out => simpa using patchRuntime_size_eq hpatch

/-- When every scalar slot fits, Vyper's patched suffix is exactly the sequence
    of 32-byte memory writes made by the constructor. -/
theorem Layout.suffixWords_eq_writeCascade (layout : Layout) (words : String → U256)
    (hfit : ∀ slot ∈ layout.slots, slot.offset + 32 ≤ layout.size)
    (hsize : layout.size < 2 ^ 256) :
    layout.suffixWords words =
      writeCascade (zeroBytes layout.size)
        (layout.slots.map fun slot => (BitVec.ofNat 256 slot.offset, words slot.name)) := by
  have hoff : ∀ slot ∈ layout.slots, (BitVec.ofNat 256 slot.offset).toNat = slot.offset :=
    fun slot hs => by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hfit slot hs; omega)
  have hfit' : ∀ p ∈ layout.slots.map (fun slot => (BitVec.ofNat 256 slot.offset, words slot.name)),
      p.1.toNat + 32 ≤ (zeroBytes layout.size).size := by
    intro p hp
    obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hp
    rw [size_zeroBytes, hoff slot hs]; exact hfit slot hs
  have hpatch := patchRuntime_wordWrites_eq_writeCascade (zeroBytes layout.size) _ hfit'
  rw [List.map_map, List.map_congr_left (l := layout.slots)
    (g := fun slot => (slot.offset, wordBytes (words slot.name)))
    (fun slot hs => by simp [hoff slot hs])] at hpatch
  simp only [Layout.suffixWords, hpatch, Option.getD_some]

/-- A compiler-reported scalar slot holds its word valuation. The
    patch witness records that the scalar layout fits the reported suffix. -/
theorem Layout.suffixWords_read_slot {layout : Layout}
    {words : String → U256} {name : String} {offset : Nat}
    {pre post : List (Nat × ByteArray)}
    (hslots : layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name))) =
      pre ++ (offset, wordBytes (words name)) :: post)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hpatch : ∃ suffix, patchRuntime (zeroBytes layout.size)
      (layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name)))) = some suffix) :
    Holds (layout.suffixWords words) offset (wordBytes (words name)) := by
  obtain ⟨suffix, hsuffix⟩ := hpatch
  simp only [Layout.suffixWords, hsuffix, Option.getD_some]
  rw [hslots] at hsuffix
  exact patchRuntime_holds_exact_split hsuffix (size_wordBytes _) fun p hp => (hpost p hp).symm

theorem Layout.suffix_size_of_some {layout : Layout} {imms : Store}
    {suffix : ByteArray} (hsuffix : layout.suffix? imms = some suffix) :
    suffix.size = layout.size := by
  unfold Layout.suffix? at hsuffix
  cases hpatches : layout.patches? imms with
  | none => simp [hpatches] at hsuffix
  | some patches =>
      simp only [hpatches] at hsuffix
      simpa using patchRuntime_size_eq hsuffix

/-- The corresponding deployed runtime, when all immutable values are supplied. -/
def Layout.deployed? (layout : Layout) (template : ByteArray) (imms : Store) : Option ByteArray :=
  (layout.suffix? imms).map (template ++ ·)

/-- Total runtime function for refinement statements. Well-typed constructor proofs
    should establish that `suffix?` succeeds; the zero suffix covers invalid stores. -/
def Layout.deployed (layout : Layout) (template : ByteArray) (imms : Store) : ByteArray :=
  template ++ (layout.suffix? imms).getD (zeroBytes layout.size)

theorem Layout.deployed_eq_of_suffix {layout : Layout} {template : ByteArray}
    {imms : Store} {suffix : ByteArray} (h : layout.suffix? imms = some suffix) :
    layout.deployed template imms = template ++ suffix := by
  simp [Layout.deployed, h]

/-- A constructor return buffer represented by chronological scalar writes
    equals the runtime prescribed by the Vyper immutable layout. -/
theorem Layout.returned_eq_deployed (layout : Layout) (template returned : ByteArray)
    (imms : Store)
    (hfit : ∀ slot ∈ layout.slots, slot.offset + 32 ≤ layout.size)
    (hsize : layout.size < 2 ^ 256)
    (hwords : layout.suffixWords (wordsOf imms) =
      (layout.suffix? imms).getD (zeroBytes layout.size))
    (hreturned : returned = template ++
      writeCascade (zeroBytes layout.size)
        (layout.slots.map fun slot => (BitVec.ofNat 256 slot.offset, wordsOf imms slot.name))) :
    returned = layout.deployed template imms := by
  rw [hreturned, ← layout.suffixWords_eq_writeCascade (wordsOf imms) hfit hsize, hwords]
  rfl

/-- The full constructor return buffer holds the patched runtime: the fact `RD.retHolds` asks
    for. -/
theorem Layout.returned_read_eq_deployed (layout : Layout) (template returned : ByteArray)
    (imms : Store)
    (hfit : ∀ slot ∈ layout.slots, slot.offset + 32 ≤ layout.size)
    (hsize : layout.size < 2 ^ 256)
    (hwords : layout.suffixWords (wordsOf imms) =
      (layout.suffix? imms).getD (zeroBytes layout.size))
    (hreturned : returned = template ++
      writeCascade (zeroBytes layout.size)
        (layout.slots.map fun slot => (BitVec.ofNat 256 slot.offset, wordsOf imms slot.name))) :
    Holds returned 0 (layout.deployed template imms) := by
  rw [← layout.returned_eq_deployed template returned imms hfit hsize hwords hreturned]
  exact holds_self returned

/-- A slot in a successfully encoded suffix holds exactly its value, provided
    later slots do not overlap it. The patch split is convenient to prove from a
    generated `code_layout`, while the separation condition is arithmetic. -/
theorem Layout.suffix_read_slot {layout : Layout} {imms : Store} {suffix value : ByteArray}
    {pre post : List (Nat × ByteArray)} {offset : Nat}
    (hpatches : layout.patches? imms = some (pre ++ (offset, value) :: post))
    (hvalue : value.size = 32)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hsuffix : layout.suffix? imms = some suffix) :
    Holds suffix offset value := by
  have hrun : patchRuntime (zeroBytes layout.size)
      (pre ++ (offset, value) :: post) = some suffix := by
    simpa [Layout.suffix?, hpatches] using hsuffix
  exact patchRuntime_holds_exact_split hrun hvalue fun p hp => (hpost p hp).symm

/-- Bytes held by the second part of a concatenation, from its start. -/
theorem holds_append_right {a b bytes : ByteArray} {off : Nat} (h : Holds b off bytes) :
    Holds (a ++ b) (a.size + off) bytes :=
  Holds.of_byteAtOrZero (by rw [ByteArray.size_append]; have := h.1; omega) fun i hi => by
    rw [EthLib.Base.byteAtOrZero_append, if_neg (by omega),
      show a.size + off + i - a.size = off + i by omega]
    exact h.byteAtOrZero_eq hi

/-- The EVM reads a Vyper immutable from the appended section, at the
    compiler-reported code offset. -/
theorem Layout.runtime_read_slot {layout : Layout} {template : ByteArray}
    {imms : Store} {suffix value : ByteArray} {pre post : List (Nat × ByteArray)}
    {offset : Nat}
    (hpatches : layout.patches? imms = some (pre ++ (offset, value) :: post))
    (hvalue : value.size = 32)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hsuffix : layout.suffix? imms = some suffix) :
    Holds (template ++ suffix) (template.size + offset) value :=
  holds_append_right (Layout.suffix_read_slot hpatches hvalue hpost hsuffix)

/-! ## CODECOPY from the immutable section

`RD.codecopy` writes `⟨(bufferRead code b.toNat c.toNat).toArray⟩` over the grown memory. -/

/-- The bytes a copy reads where its source holds them. -/
theorem bufferBytes_of_holds {src bytes : ByteArray} {s : Nat} (h : Holds src s bytes) :
    (⟨(bufferRead src s bytes.size).toArray⟩ : ByteArray) = bytes := by
  have hb : (⟨(bufferRead src s bytes.size).toArray⟩ : ByteArray) = bufferBytes src s bytes.size := by
    simp [bufferRead]
  rw [hb]
  refine eq_of_byteAtOrZero (size_bufferBytes _ _ _) fun i => ?_
  rw [byteAtOrZero_bufferBytes]
  split
  · exact h.byteAtOrZero_eq ‹_›
  · exact (byteAtOrZero_of_size_le (by omega)).symm

/-- A copy of `len` bytes from `s` holds, `off` bytes in, what its source holds there. -/
theorem holds_copy {mem src bytes : ByteArray} {a len : U256} {s off : Nat}
    (hmod : mem.size % 32 = 0) (hlen : len ≠ 0)
    (hsrc : Holds src (s + off) bytes) (hwithin : off + bytes.size ≤ len.toNat) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat ⟨(bufferRead src s len.toNat).toArray⟩)
      (a.toNat + off) bytes := by
  have hg : a.toNat + len.toNat ≤ (grow mem [(a, len)]).size := le_size_grow hmod hlen
  have hsz : (⟨(bufferRead src s len.toNat).toArray⟩ : ByteArray).size = len.toNat := by
    simp [ByteArray.size, bufferRead_length]
  have h := (holds_memoryWrite (memory := grow mem [(a, len)]) (start := a.toNat)
    (by rw [hsz]; exact hg)).read (offset := off) (length := bytes.size) (by rw [hsz]; exact hwithin)
  rwa [memoryReadBytes_bufferRead _ hwithin, bufferBytes_of_holds hsrc] at h

/-- A 32-byte copy of a held word is the MSTORE of that word. -/
theorem copy_eq_writeWord {mem src : ByteArray} {a w : U256} {s : Nat}
    (hsrc : Holds src s (wordBytes w)) :
    memoryWrite (grow mem [(a, 32)]) a.toNat ⟨(bufferRead src s (32 : U256).toNat).toArray⟩ =
      writeWord mem a w := by
  have h := bufferBytes_of_holds hsrc
  rw [size_wordBytes] at h
  rw [show (32 : U256).toNat = 32 from rfl, h]
  rfl

/-- Copying the complete immutable section leaves the suffix in memory. -/
theorem Layout.codecopy_read_suffix {layout : Layout} {template mem suffix : ByteArray}
    {a len : U256} (hsize : suffix.size = layout.size) (hpos : layout.size ≠ 0)
    (hlen : len.toNat = layout.size) (hmod : mem.size % 32 = 0) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat
      ⟨(bufferRead (template ++ suffix) template.size len.toNat).toArray⟩) a.toNat suffix := by
  have hne : len ≠ 0 := fun h => hpos (by rw [← hlen, h]; rfl)
  have := holds_copy (off := 0) (a := a) hmod hne
    (by simpa using holds_append_right (a := template) (holds_self suffix)) (by omega)
  simpa using this

/-- A copy of the immutable section holds any in-bounds window of it.
    The caller supplies the offset of a scalar, array element, length word,
    or struct field from the compiler's layout. -/
theorem Layout.codecopy_read_window {layout : Layout} {template mem suffix : ByteArray}
    {a len : U256} (hsize : suffix.size = layout.size) (hpos : layout.size ≠ 0)
    (hlen : len.toNat = layout.size) (hmod : mem.size % 32 = 0) (off count : Nat)
    (hwithin : off + count ≤ layout.size) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat
      ⟨(bufferRead (template ++ suffix) template.size len.toNat).toArray⟩)
      (a.toNat + off) (memoryReadBytes suffix off count) :=
  (Layout.codecopy_read_suffix hsize hpos hlen hmod).read (by omega)

/-- A 32-byte CODECOPY of a scalar immutable slot is the MSTORE of its word. -/
theorem Layout.codecopy_write_scalar {layout : Layout} {template mem : ByteArray}
    {words : String → U256} {name : String} {offset : Nat} {a : U256}
    {pre post : List (Nat × ByteArray)}
    (hslots : layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name))) =
      pre ++ (offset, wordBytes (words name)) :: post)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hpatch : ∃ suffix, patchRuntime (zeroBytes layout.size)
      (layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name)))) = some suffix) :
    memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (template ++ layout.suffixWords words) (template.size + offset)
        (32 : U256).toNat).toArray⟩ =
      writeWord mem a (words name) :=
  copy_eq_writeWord (holds_append_right (Layout.suffixWords_read_slot hslots hpost hpatch))

/-- A 32-byte CODECOPY of a scalar slot leaves its word bytes in memory. -/
theorem Layout.codecopy_read_scalar {layout : Layout} {template mem : ByteArray}
    {words : String → U256} {name : String} {offset : Nat} {a : U256}
    {pre post : List (Nat × ByteArray)}
    (hslots : layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name))) =
      pre ++ (offset, wordBytes (words name)) :: post)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hpatch : ∃ suffix, patchRuntime (zeroBytes layout.size)
      (layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name)))) = some suffix)
    (hmod : mem.size % 32 = 0) :
    Holds (memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (template ++ layout.suffixWords words) (template.size + offset)
        (32 : U256).toNat).toArray⟩) a.toNat (wordBytes (words name)) := by
  rw [Layout.codecopy_write_scalar hslots hpost hpatch]
  exact holds_writeWord hmod a _

/-- MLOAD after a complete scalar CODECOPY gives the word valuation: the value `RD.mloadWord`
    asks for. -/
theorem Layout.codecopy_load_scalar {layout : Layout} {template mem : ByteArray}
    {words : String → U256} {name : String} {offset : Nat} {a : U256}
    {pre post : List (Nat × ByteArray)}
    (hslots : layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name))) =
      pre ++ (offset, wordBytes (words name)) :: post)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hpatch : ∃ suffix, patchRuntime (zeroBytes layout.size)
      (layout.slots.map (fun slot => (slot.offset, wordBytes (words slot.name)))) = some suffix)
    (hmod : mem.size % 32 = 0) :
    loadWord (memoryReadBytes (grow (memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (template ++ layout.suffixWords words) (template.size + offset)
        (32 : U256).toNat).toArray⟩) [(a, 32)]) a.toNat 32) 0 32 = words name :=
  (Layout.codecopy_read_scalar hslots hpost hpatch hmod).mload

/-- A `CODECOPY` of the whole immutable section leaves this slot's bytes at
    `a + offset`. This is the Vyper counterpart of reading a patched Solidity
    `PUSH` immediate. -/
theorem Layout.codecopy_read_slot {layout : Layout} {template mem : ByteArray}
    {imms : Store} {suffix value : ByteArray} {pre post : List (Nat × ByteArray)}
    {offset : Nat} {a len : U256}
    (hpatches : layout.patches? imms = some (pre ++ (offset, value) :: post))
    (hvalue : value.size = 32)
    (hbound : offset + 32 ≤ layout.size)
    (hpost : ∀ p ∈ post, offset + 32 ≤ p.1 ∨ p.1 + 32 ≤ offset)
    (hsuffix : layout.suffix? imms = some suffix)
    (hlen : len.toNat = layout.size) (hmod : mem.size % 32 = 0) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat
      ⟨(bufferRead (template ++ suffix) template.size len.toNat).toArray⟩)
      (a.toNat + offset) value := by
  have hne : len ≠ 0 := fun h => by rw [h] at hlen; simp at hlen; omega
  exact holds_copy hmod hne (Layout.runtime_read_slot hpatches hvalue hpost hsuffix)
    (by rw [hvalue, hlen]; exact hbound)

#guard scalarBytes? (.fixedBytes ⟨3, by decide⟩ [0xde, 0xad, 0xbe, 0xef]) =
  some (ByteArray.mk (#[0xde, 0xad, 0xbe, 0xef] ++ Array.replicate 28 0))

#guard (Layout.suffix? { slots := [{ name := "TAG", offset := 32, length := 32 }],
                         size := 64 }
    ((∅ : Store).insert "TAG" (.fixedBytes ⟨3, by decide⟩ [0xde, 0xad, 0xbe, 0xef]))) =
  some (zeroBytes 32 ++
    ByteArray.mk (#[0xde, 0xad, 0xbe, 0xef] ++ Array.replicate 28 0))

end Reasoning.VyperImmutables
