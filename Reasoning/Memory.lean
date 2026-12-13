import Reasoning.EVMWord
import Reasoning.Reach
import EthLib.Execution.Proofs.Evm.Logic.Known
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Gas.Memory
import EthLib.Base.Proofs.ByteOrder

/-!
# Memory — EVM memory as EthLib models it

EthLib's frame holds memory as a `ByteArray` that instructions grow before they touch it
(`grow mem ranges`, the `memoryExtend` by `extendMemory`'s `expandBy`), write with `memoryWrite`
and read with `memoryReadBytes`; MLOAD and CALLDATALOAD read a word with `loadWord`, MSTORE writes
`wordBytes`.  EthLib proves the generic facts about these (sizes, read-after-write, disjoint
writes, `loadWord_wordBytes`); this file adds the shapes that compiled contracts produce: growth
that a range inside memory does not cause, a word written then read back after the next growth,
the two-word scratch memory hashed for mapping slots, and the function selector read from call
data.
-/

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic Reasoning.Reach

namespace Reasoning.Theory

/-! ## Byte arrays -/

theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  show ByteArray.toList.loop b 0 [] = _
  suffices h : ∀ i r, ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i by
    simpa using h 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct (bs := b) with
  | case1 i r hlt ih =>
    rw [ByteArray.toList.loop, if_pos hlt, ih, List.reverse_cons, List.append_assoc]
    congr 1
    have hi : i < b.data.size := hlt
    have hlen : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i]'hlen := by
      rw [Array.getElem_toList]; exact getElem!_pos b.data i hi
    rw [hget, List.singleton_append, List.getElem_cons_drop]
  | case2 i r hge =>
    rw [ByteArray.toList.loop, if_neg hge]
    have : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hge
    simp [List.drop_eq_nil_of_le this]

theorem length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [byteArray_toList_eq]; rfl

theorem mk_toArray_eq (l : List UInt8) : (⟨l.toArray⟩ : ByteArray) = l.toByteArray := by
  rw [← List.data_toByteArray]

/-! ## Growth -/

/-- A range inside memory grows nothing. -/
theorem grow_of_le {mem : ByteArray} {a n : U256} (h : a.toNat + n.toNat ≤ mem.size) :
    grow mem [(a, n)] = mem := by
  simp [grow, extendMemory_of_le h, memoryExtend_zero]

/-- A range inside memory costs nothing. -/
theorem growCost_of_le {mem : ByteArray} {a n : U256} (h : a.toNat + n.toNat ≤ mem.size) :
    growCost mem [(a, n)] = 0 := by
  simp [growCost, extendMemory_of_le h]

/-- An empty range grows nothing. -/
theorem grow_zero (mem : ByteArray) (a : U256) : grow mem [(a, 0)] = mem := by
  unfold grow; rw [extendMemory_of_length_eq_zero]; exact memoryExtend_zero mem

theorem growCost_zero (mem : ByteArray) (a : U256) : growCost mem [(a, 0)] = 0 := by
  unfold growCost; rw [extendMemory_of_length_eq_zero]

/-- Growth keeps the size a multiple of 32. -/
theorem size_grow_mod {mem : ByteArray} (hmod : mem.size % 32 = 0) (r : List (U256 × U256)) :
    (grow mem r).size % 32 = 0 :=
  size_memoryExtend_mod hmod r

/-- The size after growing for one range that is not empty. -/
theorem size_grow {mem : ByteArray} {a n : U256} (hmod : mem.size % 32 = 0) (hz : n ≠ 0) :
    (grow mem [(a, n)]).size = max mem.size (ceil32 (a.toNat + n.toNat)) :=
  size_memoryExtend_extendMemory hmod hz

/-- After growing for a range that is not empty, the range is inside memory. -/
theorem le_size_grow {mem : ByteArray} {a n : U256} (hmod : mem.size % 32 = 0) (hz : n ≠ 0) :
    a.toNat + n.toNat ≤ (grow mem [(a, n)]).size := by
  rw [size_grow hmod hz]
  exact Nat.le_trans (le_ceil32 _) (Nat.le_max_right _ _)

/-- Growth keeps what memory held. -/
theorem memoryReadBytes_grow {mem : ByteArray} {s k : Nat} (r : List (U256 × U256))
    (h : s + k ≤ mem.size) : memoryReadBytes (grow mem r) s k = memoryReadBytes mem s k := by
  unfold grow memoryReadBytes
  split
  · rfl
  · rw [memoryExtend_eq]
    apply ByteArray.ext
    simp only [ByteArray.data_extract, ByteArray.data_append]
    have h' : s + k ≤ mem.data.size := h
    rw [Array.extract_append]
    have : (s + k - mem.data.size) = 0 := by omega
    rw [this]
    simp

/-! ## Words in memory -/

@[simp] theorem size_wordBytes' (w : U256) : (wordBytes w).size = 32 := size_wordBytes w

/-- Writing a word inside memory keeps the size. -/
theorem size_memoryWrite_wordBytes {mem : ByteArray} {s : Nat} (w : U256) (h : s + 32 ≤ mem.size) :
    (memoryWrite mem s (wordBytes w)).size = mem.size :=
  size_memoryWrite (by rw [size_wordBytes]; exact h)

/-- MLOAD of the word that MSTORE put at the same place. -/
theorem mload_mstore {mem : ByteArray} {s : Nat} (w : U256) (h : s + 32 ≤ mem.size) :
    loadWord (memoryReadBytes (memoryWrite mem s (wordBytes w)) s 32) 0 32 = w :=
  loadWord_memoryWrite_wordBytes w h

/-- MLOAD of a word that a write elsewhere leaves alone. -/
theorem mload_memoryWrite_of_disjoint {mem value : ByteArray} {s t : Nat}
    (hw : s + value.size ≤ mem.size) (hd : t + 32 ≤ s ∨ s + value.size ≤ t) :
    loadWord (memoryReadBytes (memoryWrite mem s value) t 32) 0 32 =
      loadWord (memoryReadBytes mem t 32) 0 32 := by
  rw [memoryReadBytes_memoryWrite_of_disjoint hw hd]

/-- The memory after `RD.genMstore` at `a`, then the growth of a later MLOAD at the same place:
    the growth does nothing, and the load gives the word back. -/
theorem mload_after_mstore {mem : ByteArray} {a w : U256} (hmod : mem.size % 32 = 0) :
    let m := memoryWrite (grow mem [(a, 32)]) a.toNat (wordBytes w)
    grow m [(a, 32)] = m ∧ loadWord (memoryReadBytes (grow m [(a, 32)]) a.toNat 32) 0 32 = w := by
  intro m
  have hle : a.toNat + (32 : U256).toNat ≤ (grow mem [(a, 32)]).size := le_size_grow hmod (by decide)
  have hsz : m.size = (grow mem [(a, 32)]).size := size_memoryWrite_wordBytes w hle
  have hg : grow m [(a, 32)] = m := grow_of_le (by rw [hsz]; exact hle)
  exact ⟨hg, by rw [hg]; exact mload_mstore w hle⟩

/-! ## Scratch memory hashed for mapping slots

solc writes a mapping key at offset 0 and the mapping's slot at offset 32, then hashes the 64
bytes: the slot of `mapping[key]` is `keccak (wordBytes key ++ wordBytes slot)`. -/

/-- Memory with `key` at offset 0 and `slot` at offset 32. -/
def twoWordHashMem (key slot : U256) (mem : ByteArray) : ByteArray :=
  memoryWrite (memoryWrite mem 0 (wordBytes key)) 32 (wordBytes slot)

theorem size_twoWordHashMem {key slot : U256} {mem : ByteArray} (h : 64 ≤ mem.size) :
    (twoWordHashMem key slot mem).size = mem.size := by
  unfold twoWordHashMem
  rw [size_memoryWrite_wordBytes _ (by rw [size_memoryWrite_wordBytes _ (by omega)]; omega),
    size_memoryWrite_wordBytes _ (by omega)]

/-- The 64 bytes hashed are the key's bytes then the slot's. -/
theorem twoWordHashMem_read64 {key slot : U256} {mem : ByteArray} (h : 64 ≤ mem.size) :
    memoryReadBytes (twoWordHashMem key slot mem) 0 64 = wordBytes key ++ wordBytes slot := by
  have := memoryReadBytes_memoryWrite_memoryWrite (memory := mem) (s := 0)
    (a := wordBytes key) (b := wordBytes slot) (by simp; omega)
  simpa [twoWordHashMem] using this

/-! ## The function selector -/

/-- SHR by 224 of the first word of call data is the big-endian number of its first 4 bytes. -/
theorem selector_loadWord (data : ByteArray) :
    bitwiseShr (224 : U256) (loadWord data 0 32) =
      BitVec.ofNat 256 (ByteOrder.ofBE (bufferRead data 0 4)) := by
  have hsplit : bufferRead data 0 32 = bufferRead data 0 4 ++ bufferRead data 4 28 :=
    bufferRead_add data 0 4 28
  have h4 : ByteOrder.ofBE (bufferRead data 0 4) < 256 ^ 4 := by
    simpa [bufferRead_length] using ByteOrder.ofBE_lt (bufferRead data 0 4)
  have h28 : ByteOrder.ofBE (bufferRead data 4 28) < 256 ^ 28 := by
    simpa [bufferRead_length] using ByteOrder.ofBE_lt (bufferRead data 4 28)
  have happ := ByteOrder.ofBE_append (bufferRead data 0 4) (bufferRead data 4 28)
  rw [bufferRead_length] at happ
  apply BitVec.eq_of_toNat_eq
  simp only [bitwiseShr, show (224 : U256).toNat = 224 from rfl, show (224 : Nat) < 256 from by decide,
    ite_true, BitVec.toNat_ushiftRight, loadWord, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [hsplit, happ]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [show (2 : Nat) ^ 224 = 256 ^ 28 by norm_num]
  omega

end Reasoning.Theory
