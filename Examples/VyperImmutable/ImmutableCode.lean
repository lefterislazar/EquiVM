import Examples.VyperImmutable.Bytecode
import Examples.VyperImmutable.Immutables

/-!
# Vyper immutables of `Immutable`

The runtime the constructor deploys for an immutables store, and what the EVM reads from its
appended immutable section: each slot's bytes are held at their `code_layout` offset
(`immutableRead_*`), a CODECOPY of the whole section holds them in memory (`immutableCopy_*`),
and a 32-byte CODECOPY of one scalar slot is the MSTORE of its word (`immutableCopyWord_*`,
`immutableLoad_*`).  Stated with EthLib's `Holds` (`Reasoning/VyperImmutables.lean`).
-/

open Stele EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open Reasoning.Theory Reasoning.Reach Reasoning.VyperImmutables

namespace Examples.VyperImmutable

/-- Runtime bytes from the constructor's immutable valuation. -/
def deployedRuntime (imms : Store) : ByteArray :=
  immutableLayout.deployed immutableBytecode imms

/-- The compiler's slot order, with each named Stele value encoded as Vyper bytes. -/
private theorem immutablePatches (imms : Store) (v0 v1 v2 : Value) (b0 b1 b2 : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    : immutableLayout.patches? imms = some [(0, b0), (32, b1), (64, b2)] := by
  simp only [Std.HashMap.get?_eq_getElem?] at hget0 hget1 hget2
  simp [immutableLayout, Layout.patches?, Slot.patch?, hget0, hget1, hget2, henc0, henc1, henc2]

/-- The runtime code holds Vyper immutable `OWNER` at its code offset. -/
theorem immutableRead_OWNER (imms : Store) (v0 v1 v2 : Value) (b0 b1 b2 suffix : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize : b0.size = 32) (hsuffix : immutableLayout.suffix? imms = some suffix) :
    Holds (immutableBytecode ++ suffix) (immutableBytecode.size + 0) b0 := by
  apply Layout.runtime_read_slot (layout := immutableLayout) (imms := imms)
    (pre := []) (post := [(32, b1), (64, b2)])
  · simpa using immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  · exact hsize
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals omega
  · exact hsuffix

/-- After a CODECOPY of the whole immutable section, memory holds `OWNER`. -/
theorem immutableCopy_OWNER (imms : Store) (v0 v1 v2 : Value)
    (b0 b1 b2 suffix mem : ByteArray) (a len : U256)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize : b0.size = 32) (hsuffix : immutableLayout.suffix? imms = some suffix)
    (hlen : len.toNat = 96) (hmod : mem.size % 32 = 0) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ suffix) immutableBytecode.size len.toNat).toArray⟩)
      (a.toNat + 0) b0 := by
  apply Layout.codecopy_read_slot (layout := immutableLayout) (imms := imms)
    (pre := []) (post := [(32, b1), (64, b2)])
  · simpa using immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  · exact hsize
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals omega
  · exact hsuffix
  · exact hlen
  · exact hmod

/-- A 32-byte CODECOPY and MLOAD of `OWNER` returns its word. -/
theorem immutableLoad_OWNER (immWords : String → U256) (mem : ByteArray) (a : U256)
    (hmod : mem.size % 32 = 0) :
    loadWord (memoryReadBytes (grow (memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords immWords)
        (immutableBytecode.size + 0) (32 : U256).toNat).toArray⟩) [(a, 32)]) a.toNat 32) 0 32 =
      immWords "OWNER" := by
  have hslots :
      immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name))) =
      [] ++ (0, wordBytes (immWords "OWNER")) :: [(32, wordBytes (immWords "LIMIT")), (64, wordBytes (immWords "TAG"))] := by
    rfl
  have hpatch : ∃ suffix, patchRuntime (zeroBytes immutableLayout.size)
      (immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name)))) =
      some suffix := by
    simp only [immutableLayout, List.map_cons, List.map_nil]
    simp [patchRuntime, spliceBytes?, size_memoryWrite]
  have hpost : ∀ p ∈ [(32, wordBytes (immWords "LIMIT")), (64, wordBytes (immWords "TAG"))], 0 + 32 ≤ p.1 ∨ p.1 + 32 ≤ 0 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals omega
  exact Layout.codecopy_load_scalar (layout := immutableLayout)
    (template := immutableBytecode) (name := "OWNER") hslots hpost hpatch hmod

/-- A 32-byte CODECOPY of `OWNER` is the MSTORE of its word. -/
theorem immutableCopyWord_OWNER (immWords : String → U256) (mem : ByteArray) (a : U256) :
    memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords immWords)
        (immutableBytecode.size + 0) (32 : U256).toNat).toArray⟩ =
      writeWord mem a (immWords "OWNER") := by
  have hslots :
      immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name))) =
      [] ++ (0, wordBytes (immWords "OWNER")) :: [(32, wordBytes (immWords "LIMIT")), (64, wordBytes (immWords "TAG"))] := by
    rfl
  have hpatch : ∃ suffix, patchRuntime (zeroBytes immutableLayout.size)
      (immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name)))) =
      some suffix := by
    simp only [immutableLayout, List.map_cons, List.map_nil]
    simp [patchRuntime, spliceBytes?, size_memoryWrite]
  have hpost : ∀ p ∈ [(32, wordBytes (immWords "LIMIT")), (64, wordBytes (immWords "TAG"))], 0 + 32 ≤ p.1 ∨ p.1 + 32 ≤ 0 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals omega
  exact Layout.codecopy_write_scalar (layout := immutableLayout)
    (template := immutableBytecode) (name := "OWNER") hslots hpost hpatch

/-- The runtime code holds Vyper immutable `LIMIT` at its code offset. -/
theorem immutableRead_LIMIT (imms : Store) (v0 v1 v2 : Value) (b0 b1 b2 suffix : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize : b1.size = 32) (hsuffix : immutableLayout.suffix? imms = some suffix) :
    Holds (immutableBytecode ++ suffix) (immutableBytecode.size + 32) b1 := by
  apply Layout.runtime_read_slot (layout := immutableLayout) (imms := imms)
    (pre := [(0, b0)]) (post := [(64, b2)])
  · simpa using immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  · exact hsize
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    omega
  · exact hsuffix

/-- After a CODECOPY of the whole immutable section, memory holds `LIMIT`. -/
theorem immutableCopy_LIMIT (imms : Store) (v0 v1 v2 : Value)
    (b0 b1 b2 suffix mem : ByteArray) (a len : U256)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize : b1.size = 32) (hsuffix : immutableLayout.suffix? imms = some suffix)
    (hlen : len.toNat = 96) (hmod : mem.size % 32 = 0) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ suffix) immutableBytecode.size len.toNat).toArray⟩)
      (a.toNat + 32) b1 := by
  apply Layout.codecopy_read_slot (layout := immutableLayout) (imms := imms)
    (pre := [(0, b0)]) (post := [(64, b2)])
  · simpa using immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  · exact hsize
  · decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    omega
  · exact hsuffix
  · exact hlen
  · exact hmod

/-- A 32-byte CODECOPY and MLOAD of `LIMIT` returns its word. -/
theorem immutableLoad_LIMIT (immWords : String → U256) (mem : ByteArray) (a : U256)
    (hmod : mem.size % 32 = 0) :
    loadWord (memoryReadBytes (grow (memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords immWords)
        (immutableBytecode.size + 32) (32 : U256).toNat).toArray⟩) [(a, 32)]) a.toNat 32) 0 32 =
      immWords "LIMIT" := by
  have hslots :
      immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name))) =
      [(0, wordBytes (immWords "OWNER"))] ++ (32, wordBytes (immWords "LIMIT")) :: [(64, wordBytes (immWords "TAG"))] := by
    rfl
  have hpatch : ∃ suffix, patchRuntime (zeroBytes immutableLayout.size)
      (immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name)))) =
      some suffix := by
    simp only [immutableLayout, List.map_cons, List.map_nil]
    simp [patchRuntime, spliceBytes?, size_memoryWrite]
  have hpost : ∀ p ∈ [(64, wordBytes (immWords "TAG"))], 32 + 32 ≤ p.1 ∨ p.1 + 32 ≤ 32 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    omega
  exact Layout.codecopy_load_scalar (layout := immutableLayout)
    (template := immutableBytecode) (name := "LIMIT") hslots hpost hpatch hmod

/-- A 32-byte CODECOPY of `LIMIT` is the MSTORE of its word. -/
theorem immutableCopyWord_LIMIT (immWords : String → U256) (mem : ByteArray) (a : U256) :
    memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords immWords)
        (immutableBytecode.size + 32) (32 : U256).toNat).toArray⟩ =
      writeWord mem a (immWords "LIMIT") := by
  have hslots :
      immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name))) =
      [(0, wordBytes (immWords "OWNER"))] ++ (32, wordBytes (immWords "LIMIT")) :: [(64, wordBytes (immWords "TAG"))] := by
    rfl
  have hpatch : ∃ suffix, patchRuntime (zeroBytes immutableLayout.size)
      (immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name)))) =
      some suffix := by
    simp only [immutableLayout, List.map_cons, List.map_nil]
    simp [patchRuntime, spliceBytes?, size_memoryWrite]
  have hpost : ∀ p ∈ [(64, wordBytes (immWords "TAG"))], 32 + 32 ≤ p.1 ∨ p.1 + 32 ≤ 32 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    omega
  exact Layout.codecopy_write_scalar (layout := immutableLayout)
    (template := immutableBytecode) (name := "LIMIT") hslots hpost hpatch

/-- The runtime code holds Vyper immutable `TAG` at its code offset. -/
theorem immutableRead_TAG (imms : Store) (v0 v1 v2 : Value) (b0 b1 b2 suffix : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize : b2.size = 32) (hsuffix : immutableLayout.suffix? imms = some suffix) :
    Holds (immutableBytecode ++ suffix) (immutableBytecode.size + 64) b2 := by
  apply Layout.runtime_read_slot (layout := immutableLayout) (imms := imms)
    (pre := [(0, b0), (32, b1)]) (post := [])
  · simpa using immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  · exact hsize
  · simp
  · exact hsuffix

/-- After a CODECOPY of the whole immutable section, memory holds `TAG`. -/
theorem immutableCopy_TAG (imms : Store) (v0 v1 v2 : Value)
    (b0 b1 b2 suffix mem : ByteArray) (a len : U256)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize : b2.size = 32) (hsuffix : immutableLayout.suffix? imms = some suffix)
    (hlen : len.toNat = 96) (hmod : mem.size % 32 = 0) :
    Holds (memoryWrite (grow mem [(a, len)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ suffix) immutableBytecode.size len.toNat).toArray⟩)
      (a.toNat + 64) b2 := by
  apply Layout.codecopy_read_slot (layout := immutableLayout) (imms := imms)
    (pre := [(0, b0), (32, b1)]) (post := [])
  · simpa using immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  · exact hsize
  · decide
  · simp
  · exact hsuffix
  · exact hlen
  · exact hmod

/-- A 32-byte CODECOPY and MLOAD of `TAG` returns its word. -/
theorem immutableLoad_TAG (immWords : String → U256) (mem : ByteArray) (a : U256)
    (hmod : mem.size % 32 = 0) :
    loadWord (memoryReadBytes (grow (memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords immWords)
        (immutableBytecode.size + 64) (32 : U256).toNat).toArray⟩) [(a, 32)]) a.toNat 32) 0 32 =
      immWords "TAG" := by
  have hslots :
      immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name))) =
      [(0, wordBytes (immWords "OWNER")), (32, wordBytes (immWords "LIMIT"))] ++ (64, wordBytes (immWords "TAG")) :: [] := by
    rfl
  have hpatch : ∃ suffix, patchRuntime (zeroBytes immutableLayout.size)
      (immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name)))) =
      some suffix := by
    simp only [immutableLayout, List.map_cons, List.map_nil]
    simp [patchRuntime, spliceBytes?, size_memoryWrite]
  have hpost : ∀ p ∈ ([] : List (Nat × ByteArray)), 64 + 32 ≤ p.1 ∨ p.1 + 32 ≤ 64 := by
    intro p hp
    simp at hp
  exact Layout.codecopy_load_scalar (layout := immutableLayout)
    (template := immutableBytecode) (name := "TAG") hslots hpost hpatch hmod

/-- A 32-byte CODECOPY of `TAG` is the MSTORE of its word. -/
theorem immutableCopyWord_TAG (immWords : String → U256) (mem : ByteArray) (a : U256) :
    memoryWrite (grow mem [(a, 32)]) a.toNat
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords immWords)
        (immutableBytecode.size + 64) (32 : U256).toNat).toArray⟩ =
      writeWord mem a (immWords "TAG") := by
  have hslots :
      immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name))) =
      [(0, wordBytes (immWords "OWNER")), (32, wordBytes (immWords "LIMIT"))] ++ (64, wordBytes (immWords "TAG")) :: [] := by
    rfl
  have hpatch : ∃ suffix, patchRuntime (zeroBytes immutableLayout.size)
      (immutableLayout.slots.map (fun slot => (slot.offset, wordBytes (immWords slot.name)))) =
      some suffix := by
    simp only [immutableLayout, List.map_cons, List.map_nil]
    simp [patchRuntime, spliceBytes?, size_memoryWrite]
  have hpost : ∀ p ∈ ([] : List (Nat × ByteArray)), 64 + 32 ≤ p.1 ∨ p.1 + 32 ≤ 64 := by
    intro p hp
    simp at hp
  exact Layout.codecopy_write_scalar (layout := immutableLayout)
    (template := immutableBytecode) (name := "TAG") hslots hpost hpatch

/-- The scalar word valuation encodes the same suffix as the Stele store. -/
theorem immutableWordsBridge (imms : Store) (v0 v1 v2 : Value) (b0 b1 b2 : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize0 : b0.size = 32) (hsize1 : b1.size = 32) (hsize2 : b2.size = 32) :
    immutableLayout.suffixWords (wordsOf imms) =
      (immutableLayout.suffix? imms).getD (zeroBytes immutableLayout.size) := by
  have hp := immutablePatches imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2
  simp only [Std.HashMap.get?_eq_getElem?] at hget0 hget1 hget2
  have hw0 : wordBytes (wordsOf imms "OWNER") = b0 := by
    simp only [wordsOf, Std.HashMap.get?_eq_getElem?, hget0, Option.bind_some, henc0,
      Option.getD_some]
    rw [wordBytes_loadWord (by omega), memoryReadBytes_of_size hsize0]
  have hw1 : wordBytes (wordsOf imms "LIMIT") = b1 := by
    simp only [wordsOf, Std.HashMap.get?_eq_getElem?, hget1, Option.bind_some, henc1,
      Option.getD_some]
    rw [wordBytes_loadWord (by omega), memoryReadBytes_of_size hsize1]
  have hw2 : wordBytes (wordsOf imms "TAG") = b2 := by
    simp only [wordsOf, Std.HashMap.get?_eq_getElem?, hget2, Option.bind_some, henc2,
      Option.getD_some]
    rw [wordBytes_loadWord (by omega), memoryReadBytes_of_size hsize2]
  simp only [Layout.suffixWords, Layout.suffix?]
  rw [hp]
  simp [immutableLayout, hw0, hw1, hw2]

/-- The scalar word runtime agrees with the constructor's Stele valuation. -/
theorem deployedRuntime_eq_words (imms : Store) (v0 v1 v2 : Value) (b0 b1 b2 : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize0 : b0.size = 32) (hsize1 : b1.size = 32) (hsize2 : b2.size = 32) :
    deployedRuntime imms = immutableBytecode ++ immutableLayout.suffixWords (wordsOf imms) := by
  unfold deployedRuntime Layout.deployed
  rw [immutableWordsBridge imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2 hsize0 hsize1 hsize2]

/-- Constructor memory writes in slot order produce the patched runtime. -/
theorem returnedRuntime_eq_deployed (imms : Store) (returned : ByteArray)
    (v0 v1 v2 : Value) (b0 b1 b2 : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize0 : b0.size = 32) (hsize1 : b1.size = 32) (hsize2 : b2.size = 32)
    (hreturned : returned = immutableBytecode ++
      writeCascade (zeroBytes immutableLayout.size)
        (immutableLayout.slots.map fun slot =>
          (BitVec.ofNat 256 slot.offset, wordsOf imms slot.name))) :
    returned = deployedRuntime imms := by
  exact Layout.returned_eq_deployed immutableLayout immutableBytecode returned imms (by decide) (by decide)
    (immutableWordsBridge imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2 hsize0 hsize1 hsize2) hreturned

/-- That return buffer holds the patched runtime: the fact a RETURN of it needs. -/
theorem returnedRuntime_read_eq_deployed (imms : Store) (returned : ByteArray)
    (v0 v1 v2 : Value) (b0 b1 b2 : ByteArray)
    (hget0 : imms.get? "OWNER" = some v0)
    (henc0 : scalarBytes? v0 = some b0)
    (hget1 : imms.get? "LIMIT" = some v1)
    (henc1 : scalarBytes? v1 = some b1)
    (hget2 : imms.get? "TAG" = some v2)
    (henc2 : scalarBytes? v2 = some b2)
    (hsize0 : b0.size = 32) (hsize1 : b1.size = 32) (hsize2 : b2.size = 32)
    (hreturned : returned = immutableBytecode ++
      writeCascade (zeroBytes immutableLayout.size)
        (immutableLayout.slots.map fun slot =>
          (BitVec.ofNat 256 slot.offset, wordsOf imms slot.name))) :
    Holds returned 0 (deployedRuntime imms) := by
  exact Layout.returned_read_eq_deployed immutableLayout immutableBytecode returned imms (by decide) (by decide)
    (immutableWordsBridge imms v0 v1 v2 b0 b1 b2 hget0 henc0 hget1 henc1 hget2 henc2 hsize0 hsize1 hsize2) hreturned

end Examples.VyperImmutable
