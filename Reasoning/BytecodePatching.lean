import Reasoning.Initcode
import Reasoning.MemCascade
import Reasoning.PatchRuntime
import Stele.Value

/-!
# Bytecode patching

Splicing immutable values into bytecode (`Stele.patchRuntime`, a fold of EthLib's `memoryWrite`)
preserves the code size, the bytes outside the patched windows, and so the opcodes, push data and
jump destinations that read only those bytes.

Facts are stated through EthLib's readers of code: `byteAtOrZero` for single bytes, `Holds code o
bytes` for a block of bytes at an offset, `opAt` / `pushData` for what a stepper reads, and
`validJumpDestinations` for the jump table.
-/

open Stele EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic Reasoning.Reach

namespace Reasoning.Theory

set_option autoImplicit false

/-- A `Value`'s 32-byte word (big-endian), as `valueToWord` computes it. -/
def wordBytes? (v : Value) : Option ByteArray :=
  (valueToWord v).map wordBytes

@[simp] theorem wordBytes_address (a : Address) :
    wordBytes? (.address a) = some (wordBytes a.toU256) := rfl

/-! ## Patch windows -/

def PatchesStartAt (n : Nat) (ps : List (Nat × ByteArray)) : Prop :=
  ∀ p ∈ ps, n ≤ p.1

def PatchWindowDisjoint (lo hi : Nat) (p : Nat × ByteArray) : Prop :=
  p.1 + p.2.size ≤ lo ∨ hi ≤ p.1

def PatchWindowDisjoint32 (lo hi : Nat) (p : Nat × ByteArray) : Prop :=
  p.1 + 32 ≤ lo ∨ hi ≤ p.1

def PatchesWindowDisjoint32 (lo hi : Nat) (ps : List (Nat × ByteArray)) : Prop :=
  ∀ p ∈ ps, PatchWindowDisjoint32 lo hi p

def patchOffsetDisjoint32Bool (lo hi off : Nat) : Bool :=
  decide (off + 32 ≤ lo) || decide (hi ≤ off)

def patchOffsetsWindowDisjoint32Bool (lo hi : Nat) : List Nat → Bool
  | [] => true
  | off :: offs =>
      patchOffsetDisjoint32Bool lo hi off && patchOffsetsWindowDisjoint32Bool lo hi offs

theorem patchWindowDisjoint32_of_offset_bool {lo hi : Nat} {p : Nat × ByteArray}
    (h : patchOffsetDisjoint32Bool lo hi p.1 = true) :
    PatchWindowDisjoint32 lo hi p := by
  simp [patchOffsetDisjoint32Bool] at h
  exact h

theorem patchesWindowDisjoint32_of_offsets_bool {lo hi : Nat} {ps : List (Nat × ByteArray)}
    (h : patchOffsetsWindowDisjoint32Bool lo hi (ps.map Prod.fst) = true) :
    PatchesWindowDisjoint32 lo hi ps := by
  induction ps with
  | nil =>
      intro p hp
      cases hp
  | cons p ps ih =>
      simp [patchOffsetsWindowDisjoint32Bool] at h
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact patchWindowDisjoint32_of_offset_bool h.1
      · exact ih h.2 q hq

theorem PatchesWindowDisjoint32.mono {lo hi lo' hi' : Nat} {ps : List (Nat × ByteArray)}
    (h : PatchesWindowDisjoint32 lo hi ps) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    PatchesWindowDisjoint32 lo' hi' ps := fun p hp => by
  rcases h p hp with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-! ## One splice -/

theorem spliceBytes_eq {template value out : ByteArray} {off : Nat}
    (hsp : spliceBytes? template off value = some out) :
    off + value.size ≤ template.size ∧ out = memoryWrite template off value := by
  unfold spliceBytes? at hsp
  split at hsp
  · exact ⟨by assumption, (Option.some.inj hsp).symm⟩
  · cases hsp

theorem spliceBytes_size_eq {template value out : ByteArray} {off : Nat}
    (hsp : spliceBytes? template off value = some out) :
    out.size = template.size := by
  obtain ⟨hfit, rfl⟩ := spliceBytes_eq hsp
  exact size_memoryWrite hfit

/-- Each byte of a splice: the value's inside the window, the template's outside. -/
theorem spliceBytes_byteAtOrZero {template value out : ByteArray} {off : Nat}
    (hsp : spliceBytes? template off value = some out) (i : Nat) :
    byteAtOrZero out i =
      if off ≤ i ∧ i < off + value.size then byteAtOrZero value (i - off)
      else byteAtOrZero template i := by
  obtain ⟨hfit, rfl⟩ := spliceBytes_eq hsp
  exact byteAtOrZero_memoryWrite hfit i

theorem spliceBytes_byteAtOrZero_disjoint {template value out : ByteArray} {off i : Nat}
    (hsp : spliceBytes? template off value = some out)
    (hdisj : PatchWindowDisjoint i (i + 1) (off, value)) :
    byteAtOrZero out i = byteAtOrZero template i := by
  rw [spliceBytes_byteAtOrZero hsp, if_neg]
  rcases hdisj with h | h <;> (simp only at h; omega)

/-- The splice holds the value at its offset. -/
theorem spliceBytes_holds {template value out : ByteArray} {off : Nat}
    (hsp : spliceBytes? template off value = some out) : Holds out off value := by
  obtain ⟨hfit, rfl⟩ := spliceBytes_eq hsp
  exact holds_memoryWrite hfit

/-! ## A list of 32-byte patches -/

theorem patchRuntime_nil (template : ByteArray) : patchRuntime template [] = some template := rfl

theorem patchRuntime_cons (template : ByteArray) (p : Nat × ByteArray)
    (ps : List (Nat × ByteArray)) :
    patchRuntime template (p :: ps) =
      if p.2.size = 32 then (spliceBytes? template p.1 p.2).bind (patchRuntime · ps) else none := by
  unfold patchRuntime
  simp only [List.foldlM_cons]
  split <;> rfl

/-- Peel the first patch off a successful `patchRuntime`. -/
theorem patchRuntime_cons_eq {template out : ByteArray} {p : Nat × ByteArray}
    {ps : List (Nat × ByteArray)} (hpatch : patchRuntime template (p :: ps) = some out) :
    p.2.size = 32 ∧ ∃ mid, spliceBytes? template p.1 p.2 = some mid ∧
      patchRuntime mid ps = some out := by
  rw [patchRuntime_cons] at hpatch
  split at hpatch
  · rename_i hsz
    cases hsp : spliceBytes? template p.1 p.2 with
    | none => rw [hsp] at hpatch; cases hpatch
    | some mid => rw [hsp] at hpatch; exact ⟨hsz, mid, rfl, hpatch⟩
  · cases hpatch

theorem patchRuntime_append {template : ByteArray} (pre post : List (Nat × ByteArray)) :
    patchRuntime template (pre ++ post) = (patchRuntime template pre).bind (patchRuntime · post) := by
  unfold patchRuntime
  rw [List.foldlM_append]
  rfl

theorem patchRuntime_size_eq {template out : ByteArray} {ps : List (Nat × ByteArray)}
    (hpatch : patchRuntime template ps = some out) :
    out.size = template.size := by
  induction ps generalizing template with
  | nil => cases hpatch; rfl
  | cons p ps ih =>
      obtain ⟨-, mid, hsp, hrest⟩ := patchRuntime_cons_eq hpatch
      rw [ih hrest, spliceBytes_size_eq hsp]

/-- A byte outside every patch window keeps the template's value (in range or not). -/
theorem patchRuntime_byteAtOrZero_disjoint {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {i : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesWindowDisjoint32 i (i + 1) ps) :
    byteAtOrZero out i = byteAtOrZero template i := by
  induction ps generalizing template with
  | nil => cases hpatch; rfl
  | cons p ps ih =>
      obtain ⟨hsz, mid, hsp, hrest⟩ := patchRuntime_cons_eq hpatch
      rw [ih hrest (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
      apply spliceBytes_byteAtOrZero_disjoint hsp
      rcases hps p List.mem_cons_self with h | h
      · exact .inl (by simp only [hsz]; omega)
      · exact .inr h

/-- A byte before every patch keeps the template's value. -/
theorem patchRuntime_byteAtOrZero_left {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {n i : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesStartAt n ps) (hi : i < n) :
    byteAtOrZero out i = byteAtOrZero template i :=
  patchRuntime_byteAtOrZero_disjoint hpatch fun p hp => .inr (by have := hps p hp; omega)

/-- A window outside every patch keeps the template's bytes. -/
theorem patchRuntime_extract_disjoint {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {i j : Nat}
    (hpatch : patchRuntime template ps = some out)
    (hps : PatchesWindowDisjoint32 i j ps) :
    out.extract i j = template.extract i j :=
  extract_congr (patchRuntime_size_eq hpatch) fun k hik hkj =>
    patchRuntime_byteAtOrZero_disjoint hpatch (hps.mono hik (by omega))

theorem patchRuntime_extract_left {template out : ByteArray} {ps : List (Nat × ByteArray)}
    {n i j : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesStartAt n ps) (hj : j ≤ n) :
    out.extract i j = template.extract i j :=
  extract_congr (patchRuntime_size_eq hpatch) fun _ _ hkj =>
    patchRuntime_byteAtOrZero_left hpatch hps (by omega)

/-- A block of the template outside every patch is a block of the patched code. -/
theorem patchRuntime_holds_disjoint {template out bytes : ByteArray}
    {ps : List (Nat × ByteArray)} {s : Nat} (hpatch : patchRuntime template ps = some out)
    (h : Holds template s bytes) (hps : PatchesWindowDisjoint32 s (s + bytes.size) ps) :
    Holds out s bytes :=
  Holds.of_byteAtOrZero (by rw [patchRuntime_size_eq hpatch]; exact h.1) fun k hk => by
    rw [patchRuntime_byteAtOrZero_disjoint hpatch (hps.mono (by omega) (by omega)),
      h.byteAtOrZero_eq hk]

/-- The patched code holds a patch that no later patch overlaps. -/
theorem patchRuntime_holds_exact_split {template out value : ByteArray}
    {pre post : List (Nat × ByteArray)} {off : Nat}
    (hpatch : patchRuntime template (pre ++ (off, value) :: post) = some out)
    (hsize : value.size = 32)
    (hpost : PatchesWindowDisjoint32 off (off + 32) post) :
    Holds out off value := by
  rw [patchRuntime_append] at hpatch
  cases hpre : patchRuntime template pre with
  | none => rw [hpre] at hpatch; cases hpatch
  | some accPre =>
      rw [hpre] at hpatch
      obtain ⟨-, mid, hsp, hrest⟩ := patchRuntime_cons_eq hpatch
      exact patchRuntime_holds_disjoint hrest (spliceBytes_holds hsp) (by rwa [hsize])

/-- With every patch at or past `n`, the patched code starts with the template's first `n`
    bytes. -/
theorem patchRuntime_eq_pref_append {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {n : Nat} (hn : n ≤ template.size)
    (hall : ∀ p ∈ ps, n ≤ p.1) (h : patchRuntime template ps = some out) :
    ∃ rest, out = template.extract 0 n ++ rest := by
  have hsize := patchRuntime_size_eq h
  refine ⟨out.extract n out.size, ?_⟩
  rw [← patchRuntime_extract_left h hall (Nat.le_refl n), ByteArray.extract_append_extract]
  rw [show min 0 n = 0 by omega, show max n out.size = out.size by omega]
  exact (ByteArray.extract_zero_size).symm

/-! ## What a stepper reads from patched code -/

/-- An opcode byte outside every patch decodes as in the template. -/
theorem patchRuntime_opAt_disjoint {fork : Fork} {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {pc : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesWindowDisjoint32 pc (pc + 1) ps) :
    opAt fork out pc = opAt fork template pc := by
  by_cases hpc : pc < template.size
  · exact opAt_congr (by rw [patchRuntime_size_eq hpatch]; exact hpc) hpc
      (patchRuntime_byteAtOrZero_disjoint hpatch hps)
  · have hpc' : ¬ pc < out.size := by rw [patchRuntime_size_eq hpatch]; exact hpc
    simp only [opAt, dif_neg hpc, dif_neg hpc']

theorem patchRuntime_opAt_left {fork : Fork} {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {n pc : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesStartAt n ps) (hpc : pc < n) :
    opAt fork out pc = opAt fork template pc :=
  patchRuntime_opAt_disjoint hpatch fun p hp => .inr (by have := hps p hp; omega)

/-- Push data outside every patch is the template's. -/
theorem patchRuntime_pushData_disjoint {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {pc n : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesWindowDisjoint32 (pc + 1) (pc + 1 + n) ps) :
    pushData out pc n = pushData template pc n :=
  pushData_congr fun j hj =>
    patchRuntime_byteAtOrZero_disjoint hpatch (hps.mono (by omega) (by omega))

theorem patchRuntime_pushData_left {template out : ByteArray}
    {ps : List (Nat × ByteArray)} {m pc n : Nat} (hpatch : patchRuntime template ps = some out)
    (hps : PatchesStartAt m ps) (hwin : pc + 1 + n ≤ m) :
    pushData out pc n = pushData template pc n :=
  pushData_congr fun j hj => patchRuntime_byteAtOrZero_left hpatch hps (by omega)

/-- A PUSH32 whose data is a word patch that no later patch overlaps pushes the patched word. -/
theorem patchRuntime_pushData_exact_split {template out : ByteArray}
    {pre post : List (Nat × ByteArray)} {pc : Nat} {w : U256}
    (hpatch : patchRuntime template (pre ++ (pc + 1, wordBytes w) :: post) = some out)
    (hpost : PatchesWindowDisjoint32 (pc + 1) (pc + 1 + 32) post) :
    pushData out pc 32 = w :=
  pushData_of_holds_wordBytes (patchRuntime_holds_exact_split hpatch (size_wordBytes w) hpost)

/-! ## Jump destinations of patched code

The jump-destination scan reads only the bytes at opcode boundaries.  When the scan of the
template avoids every patch (a concrete check on the template and the patch offsets), the patched
code has the template's jump destinations. -/

/-- Whether every opcode boundary of `template` lies outside every 32-byte patch at `offs`. -/
def patchScanDisjoint (template : ByteArray) (offs : List Nat) : Bool :=
  (opcodePositions template).all fun i => patchOffsetsWindowDisjoint32Bool i (i + 1) offs

theorem patchRuntime_validJumpDestinations {template out : ByteArray}
    {ps : List (Nat × ByteArray)} (hpatch : patchRuntime template ps = some out)
    (hscan : patchScanDisjoint template (ps.map Prod.fst) = true) :
    validJumpDestinations out = validJumpDestinations template :=
  (validJumpDestinations_eq_of_agree (patchRuntime_size_eq hpatch).symm fun q hq =>
    (patchRuntime_byteAtOrZero_disjoint hpatch
      (patchesWindowDisjoint32_of_offsets_bool (List.all_eq_true.mp hscan q hq))).symm).symm

/-! ## Word patches as memory writes

A constructor builds the deployed code in memory with MSTOREs.  Word patches that lie inside the
template are exactly those writes (`writeWord`, the memory after MSTORE, needs no growth there). -/

theorem spliceBytes_wordBytes_eq_writeWord (mem : ByteArray) (off w : U256)
    (h : off.toNat + 32 ≤ mem.size) :
    spliceBytes? mem off.toNat (wordBytes w) = some (writeWord mem off w) := by
  unfold spliceBytes?
  rw [size_wordBytes, if_pos h, writeWord_of_le w h]

theorem patchRuntime_wordWrites_eq_writeCascade
    (mem : ByteArray) (writes : List (U256 × U256))
    (hfit : ∀ p ∈ writes, p.1.toNat + 32 ≤ mem.size) :
    patchRuntime mem (writes.map fun p => (p.1.toNat, wordBytes p.2)) =
      some (writeCascade mem writes) := by
  induction writes generalizing mem with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨off, word⟩
      have hoff : off.toNat + 32 ≤ mem.size := hfit (off, word) List.mem_cons_self
      have hsize : (writeWord mem off word).size = mem.size := by
        rw [writeWord_of_le word hoff, size_memoryWrite (by rw [size_wordBytes]; exact hoff)]
      rw [List.map_cons, patchRuntime_cons, if_pos (size_wordBytes word),
        spliceBytes_wordBytes_eq_writeWord mem off word hoff, Option.bind_some, writeCascade_cons]
      exact ih _ fun q hq => hsize ▸ hfit q (List.mem_cons_of_mem _ hq)

end Reasoning.Theory
