import Reasoning.JumpDest
import Reasoning.Reach
import Reasoning.EVMWord
import EthLib.Execution.Proofs.Evm.Logic.Known

/-!
# Initcode — reading stable prefixes with appended constructor arguments

Creation bytecode is often executed as `initcode ++ args`, where the instruction stream lives
entirely in the fixed `initcode` prefix and `args` is ABI data.  These lemmas let the per-pc code
facts a trace needs (`opAt`, `pushData`, valid jump destinations) be proved once on the prefix and
reused for every appended argument tail.

EthLib reads code byte by byte (`byteAtOrZero`, zero past the end), so the facts are stated through
the bytes they read: the opcode byte, the push data bytes, and the bytes at the opcode boundaries
that the jump-destination scan visits.
-/

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic Reasoning.Reach

namespace Reasoning.Theory

/-! ## Reading code through its bytes -/

/-- The opcode at `pc` depends only on the byte there, and on `pc` being inside the code. -/
theorem opAt_congr {fork : Fork} {a b : ByteArray} {pc : Nat} (ha : pc < a.size)
    (hb : pc < b.size) (h : byteAtOrZero a pc = byteAtOrZero b pc) :
    opAt fork a pc = opAt fork b pc := by
  rw [byteAtOrZero_of_lt ha, byteAtOrZero_of_lt hb] at h
  simp only [opAt, dif_pos ha, dif_pos hb, h]

/-- The push data at `pc` depends only on the `n` bytes after `pc` (zero past the end). -/
theorem pushData_congr {a b : ByteArray} {pc n : Nat}
    (h : ∀ j < n, byteAtOrZero a (pc + 1 + j) = byteAtOrZero b (pc + 1 + j)) :
    pushData a pc n = pushData b pc n := by
  unfold pushData
  congr 2
  rw [bufferRead_eq, bufferRead_eq]
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- The push data after `pc` of a code that holds `bytes` there is the word of those bytes. -/
theorem pushData_of_holds {code bytes : ByteArray} {pc n : Nat} (h : Holds code (pc + 1) bytes)
    (hn : bytes.size = n) : pushData code pc n = loadWord bytes 0 n := by
  unfold pushData loadWord
  congr 2
  rw [bufferRead_eq, bufferRead_eq]
  refine List.map_congr_left fun j hj => ?_
  rw [Nat.zero_add, h.byteAtOrZero_eq (by have := List.mem_range.mp hj; omega)]

/-- A PUSH32 whose data the code holds as the bytes of a word pushes that word. -/
theorem pushData_of_holds_wordBytes {code : ByteArray} {pc : Nat} {w : U256}
    (h : Holds code (pc + 1) (wordBytes w)) : pushData code pc 32 = w := by
  rw [pushData_of_holds h (size_wordBytes w), loadWord_wordBytes]

/-- Two codes of one size that agree on `[i, j)` have the same window there. -/
theorem extract_congr {a b : ByteArray} {i j : Nat} (hsize : a.size = b.size)
    (h : ∀ k, i ≤ k → k < j → byteAtOrZero a k = byteAtOrZero b k) :
    a.extract i j = b.extract i j := by
  refine eq_of_byteAtOrZero (by simp [hsize]) fun k => ?_
  rw [byteAtOrZero_extract, byteAtOrZero_extract, hsize]
  split
  · exact h _ (by omega) (by omega)
  · rfl

/-! ## Appending to a prefix -/

/-- Extracting a window from a prefix is unchanged after appending a suffix. -/
theorem byteArray_extract_append_left (A B : ByteArray) (i j : Nat) (h : j ≤ A.size) :
    (A ++ B).extract i j = A.extract i j := by
  apply ByteArray.ext
  have hj : j - A.data.size = 0 := Nat.sub_eq_zero_of_le (by rwa [ByteArray.size_data])
  rw [ByteArray.data_extract, ByteArray.data_append, ByteArray.data_extract, Array.extract_append,
    hj]
  simp

/-- A byte inside the prefix is unchanged by the suffix. -/
theorem byteAtOrZero_append_left (A B : ByteArray) {i : Nat} (h : i < A.size) :
    byteAtOrZero (A ++ B) i = byteAtOrZero A i := by
  rw [byteAtOrZero_append, if_pos h]

/-- The opcode at a pc inside the prefix is unchanged by appending arbitrary bytes. -/
theorem opAt_append_left {fork : Fork} (A B : ByteArray) {pc : Nat} (hpc : pc < A.size) :
    opAt fork (A ++ B) pc = opAt fork A pc :=
  opAt_congr (by rw [ByteArray.size_append]; omega) hpc (byteAtOrZero_append_left A B hpc)

/-- Push data that lies inside the prefix is unchanged by appending arbitrary bytes. -/
theorem pushData_append_left (A B : ByteArray) {pc n : Nat} (hwin : pc + 1 + n ≤ A.size) :
    pushData (A ++ B) pc n = pushData A pc n :=
  pushData_congr fun j hj => byteAtOrZero_append_left A B (by omega)

/-- A valid jump destination of a fixed prefix `A` stays one after appending an arbitrary tail
    `B`: the scan of `A ++ B` visits the opcodes of `A` first, reading the same bytes.  (A push
    whose data runs past the end of `A` does not matter: the scan of `A` stops there.) -/
theorem isValidJumpDest_append_left (A B : ByteArray) {pc : Nat}
    (h : isValidJumpDest (validJumpDestinations A) pc = true) :
    isValidJumpDest (validJumpDestinations (A ++ B)) pc = true :=
  isValidJumpDest_of_agree (by rw [ByteArray.size_append]; omega)
    (fun q hq => (byteAtOrZero_append_left A B
      (le_of_mem_opcodePositionsFrom hq).2).symm) h

/-! ## Constructor argument arithmetic

Solidity constructor proofs repeatedly need the same facts about canonical `uint256` ABI arguments
and checked addition over constructor parameters.  These lemmas keep that arithmetic independent of
any particular contract's storage layout or constructor trace.
-/

theorem constructorUInt256Word_toNat (x : Int) (h0 : 0 ≤ x) (hlt : x < 2 ^ 256) :
    (BitVec.ofNat 256 x.toNat).toNat = x.toNat :=
  ulit_toNat' _ (by omega)

theorem constructorCheckedAddOverflowLt (base addend : U256)
    (hover : 2 ^ 256 ≤ base.toNat + addend.toNat) :
    lessThan (addend + base) base = 1 := by
  apply ult_one
  have hb := base.isLt
  have ha := addend.isLt
  rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem constructorCheckedAddNoOverflowLt (base addend : U256)
    (hno : ¬ 2 ^ 256 ≤ base.toNat + addend.toNat) :
    lessThan (addend + base) base = 0 := by
  apply ult_zero
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-! On EthLib a word is `BitVec 256` and `BitVec.ofNat` wraps, so the word of a sum is the sum
of the words with no overflow hypothesis (the old `hno`, `h0`, `hlt` are gone). -/

theorem constructorCheckedAddWord_eq (base addend : U256) :
    BitVec.ofNat 256 (base.toNat + addend.toNat) = addend + base := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm addend.toNat]

theorem constructorCheckedAddWordBaseFirst_eq (base addend : U256) :
    BitVec.ofNat 256 (base.toNat + addend.toNat) = base + addend := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem constructorCheckedAddIntWord_eq (base : U256) (x : Int) :
    BitVec.ofNat 256 (base.toNat + x.toNat) = BitVec.ofNat 256 x.toNat + base := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_comm]

theorem constructorCheckedAddIntWordBaseFirst_eq (base : U256) (x : Int) :
    BitVec.ofNat 256 (base.toNat + x.toNat) = base + BitVec.ofNat 256 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

end Reasoning.Theory
