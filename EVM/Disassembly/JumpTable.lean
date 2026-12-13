import EVM.Disassembly.Sound
import EVM.Disassembly.Tree
import Reasoning.JumpDest

/-!
# The jump destinations

Relates EthLib's `validJumpDestinations` to the sections, so that the scan never has to be
evaluated.

* `Checked.isValidJumpDest_eq`: an offset is a valid jump destination iff the section at that
  offset starts with a `JUMPDEST`. A bytecode file states this as its `@[valid_jumps]` theorem,
  which `jump_dest` rewrites with.
* `Checked.validJumpDestinations_filled`: filling in the immutables does not change the jump
  destinations.
* `Checked.validJumpDestinations_of_agree`: neither does any other change that leaves the opcode
  bytes alone.
-/

open EthLib.Base EthLib.Execution.Evm

set_option autoImplicit false

namespace EVM.Disassembly

/-- The offsets of the sections that start with a `JUMPDEST`. -/
def jumpdests (t : List (Nat × List Instr)) : List Nat :=
  t.flatMap fun p => if startsJD p.2 then [p.1] else []

/-- For consecutive sections, `jds` is `jumpdests`. -/
theorem jds_join : ∀ {pc : Nat} {t : List (Nat × List Instr)}, Shape pc t →
    jds pc (join t) = jumpdests t
  | _, [], _ => rfl
  | _, (o, s) :: t, hs => by
      obtain ⟨h1, -, h3, -, h5⟩ := hs
      dsimp only at h1 h3 h5
      subst h1
      rw [join_cons, jds_append, jds_section _ _ h3, jds_join h5]
      simp [jumpdests]

/-- With ascending offsets, `lookup` finds every pair of the list. -/
theorem lookup_of_mem : ∀ {t : List (Nat × List Instr)} {n : Nat} {s : List Instr},
    t.Pairwise (fun a b => a.1 < b.1) → (n, s) ∈ t → t.lookup n = some s
  | [], _, _, _, hm => by simp at hm
  | (k, s') :: t, n, s, hp, hm => by
      rw [List.pairwise_cons] at hp
      rw [List.lookup_cons]
      rcases List.mem_cons.mp hm with he | hm
      · cases he; simp
      · have hlt : k < n := hp.1 _ hm
        have hne : (n == k) = false := by simp [Nat.ne_of_gt hlt]
        simp only [hne]
        exact lookup_of_mem hp.2 hm

/-- With ascending offsets, membership of a section that starts with a `JUMPDEST` is a lookup. -/
theorem lookup_startsJD {table : List (Nat × List Instr)}
    (hasc : table.Pairwise (fun a b => a.1 < b.1)) (t : Nat) :
    (∃ s, (t, s) ∈ table ∧ startsJD s = true) ↔ ((table.lookup t).map startsJD).getD false = true := by
  constructor
  · rintro ⟨s, hm, hs⟩
    rw [lookup_of_mem hasc hm]
    exact hs
  · intro hl
    cases hlk : table.lookup t with
    | none => rw [hlk] at hl; cases hl
    | some s =>
        rw [hlk] at hl
        exact ⟨s, mem_of_lookup hlk, hl⟩

/-- Two codes of the same size with the same jump destinations have the same flags. -/
theorem validJumpDestinations_ext {a b : ByteArray} (hsize : a.size = b.size)
    (h : ∀ i, isValidJumpDest (validJumpDestinations a) i =
      isValidJumpDest (validJumpDestinations b) i) :
    validJumpDestinations a = validJumpDestinations b := by
  apply Array.ext
  · simp [validJumpDestinations, hsize]
  · intro i h1 h2
    have := h i
    simp only [isValidJumpDest, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
      Array.getElem?_eq_getElem h2, Option.getD_some] at this
    exact this

namespace Checked

variable {bytes : List UInt8} {table : List (Nat × List Instr)}

/-- An offset is a valid jump destination of the template (any code whose bytes are `bytes`) iff
the section at that offset starts with a `JUMPDEST`. -/
theorem isValidJumpDest_eq (h : Checked bytes table) {c : ByteArray} (hc : c.data.toList = bytes)
    {tree : Tree} (hget : ∀ n, tree.get? n = table.lookup n) (t : Nat) :
    isValidJumpDest (validJumpDestinations c) t = ((tree.get? t).map startsJD).getD false := by
  rw [hget]
  apply Bool.eq_iff_iff.mpr
  rw [h.jumpdest_iff_template hc, lookup_startsJD h.ascending]

/-- The same for the deployed code. -/
theorem isValidJumpDest_filled_eq (h : Checked bytes table) (σ : Nat → U256)
    {tree : Tree} (hget : ∀ n, tree.get? n = table.lookup n) (t : Nat) :
    isValidJumpDest (validJumpDestinations (filled bytes σ table)) t =
      ((tree.get? t).map startsJD).getD false := by
  rw [hget]
  apply Bool.eq_iff_iff.mpr
  rw [h.jumpdest_iff σ, lookup_startsJD h.ascending]

/-- Filling in the immutables does not change the jump destinations. -/
theorem validJumpDestinations_filled (h : Checked bytes table) (σ : Nat → U256) :
    validJumpDestinations (filled bytes σ table) = validJumpDestinations ⟨bytes.toArray⟩ := by
  apply validJumpDestinations_ext (by rw [(h.scan_filled σ).2]; simp)
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [h.jumpdest_iff σ, h.jumpdest_iff_template (by simp)]

/-- A code that agrees with the template on every opcode byte has the same jump destinations.
This covers a template with its immutables patched in by hand. -/
theorem validJumpDestinations_of_agree (h : Checked bytes table) {code : ByteArray}
    (hsize : code.size = bytes.length)
    (hagree : ∀ n ∈ starts 0 (join table), byteAtOrZero code n = bytes.getD n 0) :
    validJumpDestinations code = validJumpDestinations ⟨bytes.toArray⟩ := by
  refine (Reasoning.Theory.validJumpDestinations_eq_of_agree (by simp [hsize]) ?_).symm
  intro q hq
  rw [mem_opcodePositions_iff, boundaryFrom_iff, List.drop_zero] at hq
  have hb : (ByteArray.mk bytes.toArray).data.toList = bytes := by simp
  rw [hb, h.scan_eq, starts_map erase_width] at hq
  rw [byteAtOrZero_mk, hagree q hq]

end Checked

end EVM.Disassembly
