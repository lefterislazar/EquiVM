import EVM.Disassembly.Sound
import Reasoning.Initcode

/-!
# Code followed by other data

Creation code runs as `creationBytecode ++ args`, and a Vyper runtime is its template followed by
its immutables. This file shows that the sections still decode, and that their `JUMPDEST`s stay
valid, when arbitrary bytes are appended to the code.

The exception is a push at the very end of the code that is missing some of its immediate bytes,
because it would read them from the appended data. The theorems therefore only cover the
sections before an offset `lim`, and `Checked.decodes_appended_take` covers the instructions that
come before such a push.
-/

open EthLib.Base EthLib.Execution.Evm EVM.Disassembly

set_option autoImplicit false

namespace Reasoning.Disassembly

/-- An instruction that ends inside `code` is held by `code ++ tail` too. -/
theorem Instr.raw_append {code : ByteArray} {σ : Nat → U256} {pc : Nat} {i : Instr}
    (tail : ByteArray) (h : i.Raw code σ pc) (hin : pc + i.width ≤ code.size) :
    i.Raw (code ++ tail) σ pc := by
  obtain ⟨⟨hlt, hdec⟩, hdata⟩ := h
  have hlt' : pc < (code ++ tail).size := by rw [ByteArray.size_append]; omega
  have hget : (code ++ tail)[pc] = code[pc] := ByteArray.getElem_append_left hlt
  refine ⟨⟨hlt', by rw [hget]; exact hdec⟩, ?_⟩
  cases i with
  | op o => trivial
  | push n v =>
    show pushData (code ++ tail) pc n.val = _
    rw [Reasoning.Theory.pushData_append_left code tail (by simp only [Instr.width] at hin; omega)]
    exact hdata
  | immutable k =>
    show pushData (code ++ tail) pc 32 = _
    rw [Reasoning.Theory.pushData_append_left code tail (by simp only [Instr.width] at hin; omega)]
    exact hdata
  | invalid b =>
    obtain ⟨_, hb⟩ := hdata
    exact ⟨hlt', by rw [hget]; exact hb⟩

/-- Instructions that end inside `code` are held by `code ++ tail` too. -/
theorem along_append {code : ByteArray} {σ : Nat → U256} (tail : ByteArray) :
    ∀ {pc : Nat} {is : List Instr}, Along (Instr.Raw code σ) pc is →
      pc + sectionWidth is ≤ code.size → Along (Instr.Raw (code ++ tail) σ) pc is
  | _, [], _, _ => trivial
  | pc, i :: rest, h, hin => by
    have hpos : pc + i.width + sectionWidth rest ≤ code.size := by
      simpa only [sectionWidth, Nat.add_assoc] using hin
    exact ⟨Instr.raw_append tail h.1 (by omega), along_append tail h.2 hpos⟩

/-- A boundary of EthLib's scan of `A ++ B` that lies inside `A` is one of `A`. -/
theorem boundaryFrom_of_append {A B : ByteArray} {s t : Nat} (h : BoundaryFrom (A ++ B) s t)
    (ht : t < A.size) : BoundaryFrom A s t := by
  induction h with
  | here _ => exact .here ht
  | @step s p _ rest ih =>
    have hs : s < A.size := by
      have := rest.bounds; have := lt_nextOpcode (A ++ B) s; omega
    have he : nextOpcode (A ++ B) s = nextOpcode A s :=
      Reasoning.Theory.nextOpcode_congr (Reasoning.Theory.byteAtOrZero_append_left A B hs)
    exact .step hs (he ▸ ih ht)

/-- Below the size of `A`, `A ++ B` has the jump destinations of `A`. -/
theorem isValidJumpDest_append_of_lt (A B : ByteArray) {t : Nat} (ht : t < A.size) :
    isValidJumpDest (validJumpDestinations (A ++ B)) t = isValidJumpDest (validJumpDestinations A) t := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [isValidJumpDest_iff_boundaryFrom] at h ⊢
    exact ⟨boundaryFrom_of_append h.1 ht,
      (Reasoning.Theory.byteAtOrZero_append_left A B ht).symm.trans h.2⟩
  · exact Reasoning.Theory.isValidJumpDest_append_left A B

/-- The offset of the first section that does not end inside a code of `len` bytes, or `len + 1` if
every section does. Bytecode files use it as their `lim`. -/
def limOf (table : List (Nat × List Instr)) (len : Nat) : Nat :=
  ((table.find? fun p => p.1 + sectionWidth p.2 > len).map (·.1)).getD (len + 1)

/-- The number of complete instructions in the section at `lim`, i.e. those before the truncated
push. -/
def lastCount (table : List (Nat × List Instr)) (lim : Nat) : Nat :=
  ((table.lookup lim).map (·.length - 1)).getD 0

/-- Every section before `lim` ends inside a code of `len` bytes. -/
def insideCheck (table : List (Nat × List Instr)) (len lim : Nat) : Bool :=
  table.all fun p => decide (lim ≤ p.1) || decide (p.1 + sectionWidth p.2 ≤ len)

namespace Checked

variable {bytes : List UInt8} {table : List (Nat × List Instr)}

/-- A section before `lim` is held by the code followed by any `tail`. -/
theorem decodes_appended (h : Checked bytes table) (σ : Nat → U256) (tail : ByteArray)
    {lim : Nat} (hin : insideCheck table bytes.length lim = true)
    {t : Nat} {s : List Instr} (hl : table.lookup t = some s) (ht : t < lim) :
    Along (Instr.Raw (filled bytes σ table ++ tail) σ) t s := by
  have hsz := (h.scan_filled σ).2
  have hmem := List.all_eq_true.mp hin (t, s) (mem_of_lookup hl)
  have hle : t + sectionWidth s ≤ bytes.length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
    omega
  exact along_append tail (h.decodes_lookup σ hl) (by rw [hsz]; exact hle)

/-- The first `m` instructions of a section are held by the code followed by any `tail`, if they
end inside the code. -/
theorem decodes_appended_take (h : Checked bytes table) (σ : Nat → U256) (tail : ByteArray)
    {t : Nat} {s : List Instr} (hl : table.lookup t = some s)
    (m : Nat) {len : Nat} (hlen : bytes.length = len)
    (hin : t + sectionWidth (s.take m) ≤ len) :
    Along (Instr.Raw (filled bytes σ table ++ tail) σ) t (s.take m) := by
  have hsz := (h.scan_filled σ).2
  exact along_append tail (Along.take m (h.decodes_lookup σ hl)) (by rw [hsz, hlen]; exact hin)

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the code
followed by any `tail`. -/
theorem jumpdest_appended (h : Checked bytes table) (σ : Nat → U256) (tail : ByteArray)
    {t : Nat} {s : List Instr} (hmem : (t, s) ∈ table) (hjd : startsJD s = true) :
    isValidJumpDest (validJumpDestinations (filled bytes σ table ++ tail)) t = true :=
  Reasoning.Theory.isValidJumpDest_append_left _ tail ((h.jumpdest_iff σ t).mpr ⟨s, hmem, hjd⟩)

end Checked

end Reasoning.Disassembly
