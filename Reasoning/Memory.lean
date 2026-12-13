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

/-! ## The memory after MSTORE -/

/-- The memory after MSTORE of `word` at `a`: the growth for the 32 bytes, then the write.  This is
    the memory `RD.mstoreWord` produces. -/
def writeWord (mem : ByteArray) (a word : U256) : ByteArray :=
  memoryWrite (grow mem [(a, 32)]) a.toNat (wordBytes word)

theorem le_size_grow_word {mem : ByteArray} (hmod : mem.size % 32 = 0) (a : U256) :
    a.toNat + 32 ≤ (grow mem [(a, 32)]).size :=
  le_size_grow (n := 32) hmod (by decide)

theorem size_writeWord {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    (writeWord mem a w).size = max mem.size (ceil32 (a.toNat + 32)) := by
  unfold writeWord
  rw [size_memoryWrite_wordBytes w (le_size_grow_word hmod a)]
  exact size_grow (n := 32) hmod (by decide)

theorem size_writeWord_mod {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    (writeWord mem a w).size % 32 = 0 := by
  unfold writeWord
  rw [size_memoryWrite_wordBytes w (le_size_grow_word hmod a)]
  exact size_grow_mod hmod _

theorem le_size_writeWord {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    mem.size ≤ (writeWord mem a w).size := by
  rw [size_writeWord hmod]; exact Nat.le_max_left _ _

theorem add_le_size_writeWord {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    a.toNat + 32 ≤ (writeWord mem a w).size := by
  rw [size_writeWord hmod]; exact Nat.le_trans (le_ceil32 _) (Nat.le_max_right _ _)

/-- A word written inside memory needs no growth. -/
theorem writeWord_of_le {mem : ByteArray} {a : U256} (w : U256) (h : a.toNat + 32 ≤ mem.size) :
    writeWord mem a w = memoryWrite mem a.toNat (wordBytes w) := by
  unfold writeWord; rw [grow_of_le h]

/-- The 32 bytes at the written place are the word's. -/
theorem memoryReadBytes_writeWord_self {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    memoryReadBytes (writeWord mem a w) a.toNat 32 = wordBytes w := by
  have := memoryReadBytes_memoryWrite (memory := grow mem [(a, 32)]) (start := a.toNat)
    (value := wordBytes w) (by rw [size_wordBytes]; exact le_size_grow_word hmod a)
  rwa [size_wordBytes] at this

/-- MLOAD at the written place gives the word. -/
theorem loadWord_writeWord_self {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    loadWord (memoryReadBytes (writeWord mem a w) a.toNat 32) 0 32 = w := by
  rw [memoryReadBytes_writeWord_self hmod, loadWord_wordBytes]

/-- A read of memory that the write does not touch gives what memory held. -/
theorem memoryReadBytes_writeWord_of_disjoint {mem : ByteArray} {a : U256} {s k : Nat}
    (hmod : mem.size % 32 = 0) (w : U256) (hwin : s + k ≤ mem.size)
    (hd : s + k ≤ a.toNat ∨ a.toNat + 32 ≤ s) :
    memoryReadBytes (writeWord mem a w) s k = memoryReadBytes mem s k := by
  unfold writeWord
  rw [memoryReadBytes_memoryWrite_of_disjoint
      (by rw [size_wordBytes]; exact le_size_grow_word hmod a) (by rw [size_wordBytes]; exact hd),
    memoryReadBytes_grow _ hwin]

/-! ## Words that memory holds

EthLib's `Holds mem a bytes` says memory covers `bytes` at `a` and reads as them.  A memory built by
MSTOREs is described by the words it holds: MSTORE holds the word it wrote and keeps those it does
not overlap, and MLOAD of a held word grows nothing and gives the word. -/

/-- MSTORE holds the word it wrote. -/
theorem holds_writeWord {mem : ByteArray} (hmod : mem.size % 32 = 0) (a w : U256) :
    Holds (writeWord mem a w) a.toNat (wordBytes w) :=
  ⟨by rw [size_wordBytes]; exact add_le_size_writeWord hmod a w,
    by rw [size_wordBytes]; exact memoryReadBytes_writeWord_self hmod a w⟩

/-- MSTORE keeps a range it does not overlap. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.writeWord {mem bytes : ByteArray} {b : Nat} (h : Holds mem b bytes)
    (hmod : mem.size % 32 = 0) {a : U256} (w : U256)
    (hd : b + bytes.size ≤ a.toNat ∨ a.toNat + 32 ≤ b) :
    Holds (Reasoning.Theory.writeWord mem a w) b bytes :=
  ⟨Nat.le_trans h.1 (le_size_writeWord hmod a w),
    by rw [memoryReadBytes_writeWord_of_disjoint hmod w h.1 hd, h.2]⟩

/-- Growth keeps every range. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.grow {mem bytes : ByteArray} {b : Nat} (h : Holds mem b bytes)
    (r : List (U256 × U256)) : Holds (Reasoning.Reach.grow mem r) b bytes :=
  h.memoryExtend _

/-- MLOAD of a held word grows nothing. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.grow_word {mem : ByteArray} {a v : U256} (h : Holds mem a.toNat (wordBytes v)) :
    Reasoning.Reach.grow mem [(a, 32)] = mem :=
  grow_of_le (by have := h.1; rw [size_wordBytes] at this; exact this)

/-- MLOAD of a held word costs nothing for memory. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.growCost_word {mem : ByteArray} {a v : U256} (h : Holds mem a.toNat (wordBytes v)) :
    growCost mem [(a, 32)] = 0 :=
  growCost_of_le (by have := h.1; rw [size_wordBytes] at this; exact this)

/-- MLOAD of a held word gives the word: the value `RD.mloadWord` asks for. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.mload {mem : ByteArray} {a v : U256} (h : Holds mem a.toNat (wordBytes v)) :
    loadWord (memoryReadBytes (Reasoning.Reach.grow mem [(a, 32)]) a.toNat 32) 0 32 = v := by
  rw [h.grow_word]; exact h.loadWord

/-! ## Scratch memory hashed for mapping slots

solc writes a mapping key at offset 0 and the mapping's slot at offset 32, then hashes the 64
bytes: the slot of `mapping[key]` is `keccak (wordBytes key ++ wordBytes slot)`. -/

/-- Memory after MSTORE of `key` at 0, then of `slot` at 32. -/
def twoWordHashMem (key slot : U256) (mem : ByteArray) : ByteArray :=
  writeWord (writeWord mem 0 key) 32 slot

theorem size_twoWordHashMem_mod {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    (twoWordHashMem key slot mem).size % 32 = 0 :=
  size_writeWord_mod (size_writeWord_mod hmod _ _) _ _

theorem size_twoWordHashMem {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (h : 64 ≤ mem.size) : (twoWordHashMem key slot mem).size = mem.size := by
  unfold twoWordHashMem
  rw [size_writeWord (size_writeWord_mod hmod _ _), size_writeWord hmod]
  have h1 : ceil32 ((0 : U256).toNat + 32) = 32 := by decide
  have h2 : ceil32 ((32 : U256).toNat + 32) = 64 := by decide
  rw [h1, h2]; omega

theorem le_size_twoWordHashMem {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    64 ≤ (twoWordHashMem key slot mem).size :=
  add_le_size_writeWord (size_writeWord_mod hmod _ _) (32 : U256) slot

/-- The 64 bytes hashed are the key's bytes then the slot's. -/
theorem twoWordHashMem_read64 {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    memoryReadBytes (twoWordHashMem key slot mem) 0 64 = wordBytes key ++ wordBytes slot := by
  have hm1 := size_writeWord_mod hmod (0 : U256) key
  have hle1 := add_le_size_writeWord hmod (0 : U256) key
  have hle2 := add_le_size_writeWord hm1 (32 : U256) slot
  have h0 : (0 : U256).toNat = 0 := rfl
  have h32 : (32 : U256).toNat = 32 := rfl
  rw [h0] at hle1; rw [h32] at hle2
  -- Split the 64 bytes into the two words.
  have hsplit := memoryReadBytes_memoryWrite_eq_append (memory := grow (writeWord mem 0 key) [(32, 32)])
    (value := wordBytes slot) (s := 0) (k := 32)
    (by rw [size_wordBytes]; simpa [h32] using le_size_grow_word hm1 (32 : U256))
  rw [size_wordBytes] at hsplit
  unfold twoWordHashMem
  unfold writeWord at hsplit ⊢
  rw [h32]
  simp only [Nat.zero_add] at hsplit
  rw [hsplit, memoryReadBytes_grow _ (by simpa [writeWord] using hle1)]
  have := memoryReadBytes_writeWord_self (mem := mem) hmod (0 : U256) key
  unfold writeWord at this
  exact congrArg (· ++ wordBytes slot) this

/-- The scratch memory holds the key then the slot from 0. -/
theorem holds_twoWordHashMem {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    Holds (twoWordHashMem key slot mem) 0 (wordBytes key ++ wordBytes slot) :=
  ((holds_writeWord hmod 0 key).writeWord (size_writeWord_mod hmod _ _) slot (by simp)).append
    (by rw [size_wordBytes]; exact holds_writeWord (size_writeWord_mod hmod _ _) 32 slot)

theorem Holds.of_zero {mem bytes : ByteArray} (h : Holds mem 0 bytes) :
    Holds mem (0 : U256).toNat bytes := h

/-- `holds_twoWordHashMem` with the two writes spelled out. -/
theorem holds_writeWord_key_slot {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    Holds (writeWord (writeWord mem 0 key) 32 slot) 0 (wordBytes key ++ wordBytes slot) :=
  holds_twoWordHashMem hmod

/-- The same two words written slot-first: memory holds the key then the slot from 0. -/
theorem holds_writeWord_slot_key {key slot : U256} {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    Holds (writeWord (writeWord mem 32 slot) 0 key) 0 (wordBytes key ++ wordBytes slot) :=
  (holds_writeWord (size_writeWord_mod hmod _ _) 0 key).append
    (by rw [size_wordBytes]
        exact (holds_writeWord hmod 32 slot).writeWord (size_writeWord_mod hmod _ _) key
          (by simp [size_wordBytes]))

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

/-! ## Memory steppers

MSTORE, MLOAD and KECCAK256 stated through the memory facts above: MSTORE makes `writeWord`, and
an MLOAD or a hash of a range that memory holds grows nothing and gives the word or the hash. -/

namespace Reasoning.Reach

open Reasoning.Theory
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- MSTORE: memory becomes `writeWord mem a b`. -/
theorem RD.mstoreW {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mstore) :
    RD fork code msg g e0 (pc + 1) t (writeWord mem a b) rdata st
      (C + (3 + growCost mem [(a, 32)])) :=
  RD.mstoreWord h hdec

/-- MLOAD of a word that memory holds: pushes the word, memory unchanged. -/
theorem RD.mloadHolds {a v : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mload) (hv : Holds mem a.toNat (wordBytes v)) :
    RD fork code msg g e0 (pc + 1) (v :: t) mem rdata st (C + 3) := by
  have := RD.mloadWord h hdec hv.mload
  rwa [hv.grow_word, hv.growCost_word] at this

/-- KECCAK256 of a range that memory holds: pushes `v`, the hash of the bytes, memory unchanged. -/
theorem RD.keccakHolds {a b v : U256} {bytes : ByteArray} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .keccak256) (hb : Holds mem a.toNat bytes)
    (hsize : bytes.size = b.toNat) (hv : keccak bytes = v) :
    RD fork code msg g e0 (pc + 1) (v :: t) mem rdata st (C + keccak256Cost b) := by
  have hle : a.toNat + b.toNat ≤ mem.size := by have := hb.1; omega
  have := RD.keccak256 h hdec
  rw [grow_of_le hle, growCost_of_le hle, ← hsize, hb.2, hv] at this
  simpa using this

/-- RETURN of a range that memory holds: the output is those bytes. -/
theorem RD.retHolds {off len : U256} {o : ByteArray} {t : List U256}
    (h : RD fork code msg g e0 pc (off :: len :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .return) (ho : Holds mem off.toNat o)
    (hsize : o.size = len.toNat) :
    RDret fork msg e0 st o := by
  have hle : off.toNat + len.toNat ≤ mem.size := by have := ho.1; omega
  exact RD.ret o h hdec (by rw [grow_of_le hle, ← hsize, ho.2])

end Reasoning.Reach
