import EVM.Disassembly.Basic
import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
import EthLib.Execution.Proofs.Evm.Machine.JumpDest

/-!
# Soundness of the disassembly

`Checked bytes sections` is a statement about the template, i.e. the bytecode with zeros in place
of its immutables. This file derives what the proofs need about the deployed code
`filled bytes σ sections`, where `σ` gives the value of each immutable:

* `Checked.decodes`: each section is held by the code at its offset (`Along Instr.Raw`): every
  opcode byte decodes by `Op.decode` to the opcode of its instruction, and the immediates are the
  instructions' (EthLib's `pushData`).
* `Checked.jumpdest_iff`: an offset is a valid jump destination of the code (EthLib's
  `validJumpDestinations`) iff a section that starts with a `JUMPDEST` is at that offset.

Both are fork-agnostic. `Reasoning.Disassembly` turns the first into `opAt` facts at a fork.
-/

open EthLib.Base EthLib.Execution.Evm

set_option autoImplicit false

namespace EVM.Disassembly

/-! ## What the code holds for an instruction -/

/-- The immediate of the instruction at `pc` of `code`, where `σ` gives the values of the
immutables. For an invalid instruction, its byte. -/
def Instr.DataAt (code : ByteArray) (σ : Nat → U256) (pc : Nat) : Instr → Prop
  | .op _ => True
  | .push n v => pushData code pc n.val = BitVec.ofNat 256 v
  | .immutable k => pushData code pc 32 = σ k
  | .invalid b => ∃ h : pc < code.size, code[pc] = b

/-- The code holds the instruction at `pc`: the byte there decodes (by `Op.decode`, at any fork)
to the opcode of the instruction, and the immediate is the instruction's. -/
def Instr.Raw (code : ByteArray) (σ : Nat → U256) (pc : Nat) (i : Instr) : Prop :=
  (∃ h : pc < code.size, Op.decode code[pc] = i.toOp?) ∧ i.DataAt code σ pc

/-- `P` holds of the instructions one after the other, the first one at `pc`. -/
def Along (P : Nat → Instr → Prop) : Nat → List Instr → Prop
  | _, [] => True
  | pc, i :: rest => P pc i ∧ Along P (pc + i.width) rest

namespace Along

variable {P Q : Nat → Instr → Prop}

theorem head {pc : Nat} {i : Instr} {rest : List Instr} (h : Along P pc (i :: rest)) : P pc i :=
  h.1

theorem tail {pc : Nat} {i : Instr} {rest : List Instr} (h : Along P pc (i :: rest)) :
    Along P (pc + i.width) rest := h.2

/-- `Along` for a property that follows from `P` on the instructions of the list. -/
theorem imp : ∀ {pc : Nat} {is : List Instr}, Along P pc is →
    (∀ i ∈ is, ∀ pc, P pc i → Q pc i) → Along Q pc is
  | _, [], _, _ => trivial
  | pc, i :: _, h, hPQ =>
    ⟨hPQ i List.mem_cons_self pc h.1, imp h.2 fun j hj => hPQ j (List.mem_cons_of_mem _ hj)⟩

/-- A prefix of the instructions. -/
theorem take : ∀ (m : Nat) {pc : Nat} {is : List Instr}, Along P pc is → Along P pc (is.take m)
  | 0, _, _, _ => trivial
  | _ + 1, _, [], _ => trivial
  | m + 1, _, _ :: _, h => ⟨h.1, take m h.2⟩

theorem append : ∀ {pc : Nat} {A B : List Instr},
    Along P pc (A ++ B) → Along P pc A ∧ Along P (pc + sectionWidth A) B
  | _, [], _, h => ⟨trivial, by simpa [sectionWidth] using h⟩
  | _, _ :: _, _, h => by
      obtain ⟨h1, h2⟩ := append h.2
      exact ⟨⟨h.1, h1⟩, by rw [sectionWidth, ← Nat.add_assoc]; exact h2⟩

end Along

/-! ## The deployed code -/

/-- The immediate bytes of the instruction in the deployed code, where `l` is the template from its
opcode on. -/
def Instr.data (σ : Nat → U256) (i : Instr) (l : List UInt8) : List UInt8 :=
  match i with
  | .immutable k => (wordBytes (σ k)).data.toList
  | _ => (l.drop 1).take (i.width - 1)

/-- Writes the value of every immutable into the template `l`. -/
def fill (σ : Nat → U256) : List Instr → List UInt8 → List UInt8
  | [], l => l
  | i :: rest, l => l.take 1 ++ i.data σ l ++ fill σ rest (l.drop i.width)

/-- The deployed code: the template with its immutables filled in. -/
def filled (bytes : List UInt8) (σ : Nat → U256) (table : List (Nat × List Instr)) : ByteArray :=
  ⟨(fill σ (join table) bytes).toArray⟩

/-! ## Shape of the sections -/

/-- The sections are consecutive from offset `pc` and non-empty. Every section after the first
starts with a `JUMPDEST`, and no section has one anywhere else. -/
def Shape : Nat → List (Nat × List Instr) → Prop
  | _, [] => True
  | pc, p :: rest =>
    p.1 = pc ∧ p.2 ≠ [] ∧ (∀ i ∈ p.2.tail, i.isJumpdest = false) ∧
      (∀ q ∈ rest.head?, startsJD q.2 = true) ∧ Shape (pc + sectionWidth p.2) rest

/-! ## Bytes -/

/-- The bytes of a word, as a list. -/
theorem wordBytes_toList (w : U256) :
    (wordBytes w).data.toList = (ByteOrder.toBE 32 w.toNat).toList := by
  simp [wordBytes, U256.toBeBytes]; rfl

theorem wordBytes_length (w : U256) : (wordBytes w).data.toList.length = 32 := by
  rw [wordBytes_toList]; simp

theorem ofBE_wordBytes (w : U256) : ByteOrder.ofBE (wordBytes w).data.toList = w.toNat := by
  rw [wordBytes_toList]
  exact ByteOrder.ofBE_toBE_of_lt (by have := w.isLt; simpa using this)

section Drop

variable {c : ByteArray} {pc : Nat} {b : UInt8} {rest : List UInt8}

theorem getElem?_of_drop (hd : c.data.toList.drop pc = b :: rest) :
    c.data.toList[pc]? = some b := by
  rw [← List.head?_drop, hd]; rfl

theorem lt_size_of_drop (hd : c.data.toList.drop pc = b :: rest) : pc < c.size := by
  have h := getElem?_of_drop hd
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hl, -⟩ := h
  simpa using hl

theorem getElem_of_drop (hd : c.data.toList.drop pc = b :: rest) :
    c[pc]'(lt_size_of_drop hd) = b := by
  have h := getElem?_of_drop hd
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨_, h⟩ := h
  rw [ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList]
  exact h

theorem byteAtOrZero_of_drop (hd : c.data.toList.drop pc = b :: rest) :
    byteAtOrZero c pc = b := by
  rw [byteAtOrZero_of_lt (lt_size_of_drop hd), getElem_of_drop hd]

theorem drop_succ_of_drop (hd : c.data.toList.drop pc = b :: rest) :
    c.data.toList.drop (pc + 1) = rest := by
  rw [← List.tail_drop, hd]; rfl

theorem byteAtOrZero_imm_of_drop (hd : c.data.toList.drop pc = b :: rest) (j : Nat) :
    byteAtOrZero c (pc + 1 + j) = rest.getD j 0 := by
  rw [byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    ← List.getElem?_drop, drop_succ_of_drop hd, List.getD_eq_getElem?_getD]

end Drop

/-- The immediate, byte by byte. -/
theorem immediate_eq (n : Nat) (rest : List UInt8) :
    immediate n rest = (List.range n).map fun j => rest.getD j 0 := by
  apply List.ext_getElem
  · simp [immediate]; omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_range, immediate, List.getD_eq_getElem?_getD]
    rw [List.getElem_append]
    split
    · rename_i h
      simp only [List.length_take] at h
      simp [List.getElem?_eq_getElem (show j < rest.length by omega)]
    · rename_i h
      simp only [List.length_take] at h
      simp [List.getElem?_eq_none (show rest.length ≤ j by omega)]

theorem bufferRead_of_drop {c : ByteArray} {pc : Nat} {b : UInt8} {rest : List UInt8}
    (hd : c.data.toList.drop pc = b :: rest) (n : Nat) :
    bufferRead c (pc + 1) n = immediate n rest := by
  rw [bufferRead_eq, immediate_eq]
  exact List.map_congr_left fun j _ => byteAtOrZero_imm_of_drop hd j

/-! ## Decoding one instruction -/

theorem toOp?_instrOf (b : UInt8) (rest : List UInt8) : (instrOf b rest).toOp? = Op.decode b := by
  unfold instrOf
  split <;> rename_i h <;> simp [Instr.toOp?, h]

/-- The skip of a byte that is no push. -/
theorem immLen_of_not_push {b : UInt8} (h : ∀ n, Op.decode b ≠ some (.push n)) : immLen b = 0 := by
  unfold immLen
  split
  · rename_i n hn; exact absurd hn (h n)
  · rfl

theorem immLen_of_push {b : UInt8} {n : Fin 33} (h : Op.decode b = some (.push n)) :
    immLen b = n.val := by
  unfold immLen; rw [h]

theorem instrOf_of_push {b : UInt8} {n : Fin 33} (h : Op.decode b = some (.push n))
    (rest : List UInt8) : instrOf b rest = .push n (ByteOrder.ofBE (immediate n.val rest)) := by
  unfold instrOf; rw [h]

theorem width_instrOf (b : UInt8) (rest : List UInt8) :
    (instrOf b rest).width = 1 + immLen b := by
  by_cases hp : ∃ n, Op.decode b = some (.push n)
  · obtain ⟨n, hn⟩ := hp
    rw [instrOf_of_push hn, immLen_of_push hn]; rfl
  · have hp' : ∀ n, Op.decode b ≠ some (.push n) := fun n hn => hp ⟨n, hn⟩
    rw [immLen_of_not_push hp']
    unfold instrOf
    split
    · rename_i n hn; exact absurd hn (hp' n)
    · rfl
    · rfl

/-- `instrOf` only depends on the immediate bytes. -/
theorem instrOf_congr (b : UInt8) {r r' : List UInt8}
    (h : immediate (immLen b) r = immediate (immLen b) r') : instrOf b r = instrOf b r' := by
  by_cases hp : ∃ n, Op.decode b = some (.push n)
  · obtain ⟨n, hn⟩ := hp
    rw [immLen_of_push hn] at h
    rw [instrOf_of_push hn, instrOf_of_push hn, h]
  · unfold instrOf
    split
    · rename_i n hn; exact absurd ⟨n, hn⟩ hp
    · rfl
    · rfl

theorem isJumpdest_op (o : Op) : (Instr.op o).isJumpdest = decide (o = .jumpdest) := by
  cases o <;> rfl

theorem decode_eq_jumpdest_iff (b : UInt8) : Op.decode b = some .jumpdest ↔ b = JUMPDEST := by
  constructor
  · intro h
    have := Op.toByte_of_decode h
    rw [← this]; rfl
  · rintro rfl; rfl

theorem isJumpdest_instrOf (b : UInt8) (rest : List UInt8) :
    (instrOf b rest).isJumpdest = decide (b = JUMPDEST) := by
  unfold instrOf
  split
  · rename_i n hn
    have : b ≠ JUMPDEST := fun hb => by rw [(decode_eq_jumpdest_iff b).mpr hb] at hn; cases hn
    simp [Instr.isJumpdest, this]
  · rename_i o _ hn
    rw [isJumpdest_op]
    apply decide_eq_decide.mpr
    rw [← decode_eq_jumpdest_iff, hn]; simp
  · rename_i hn
    have : b ≠ JUMPDEST := fun hb => by rw [(decode_eq_jumpdest_iff b).mpr hb] at hn; cases hn
    simp [Instr.isJumpdest, this]

/-- The instruction that `scan` reads at `pc` is held there by the code. -/
theorem raw_instrOf {c : ByteArray} {pc : Nat} {b : UInt8} {rest : List UInt8}
    (hd : c.data.toList.drop pc = b :: rest) (σ : Nat → U256) : (instrOf b rest).Raw c σ pc := by
  refine ⟨⟨lt_size_of_drop hd, by rw [getElem_of_drop hd, toOp?_instrOf]⟩, ?_⟩
  by_cases hp : ∃ n, Op.decode b = some (.push n)
  · obtain ⟨n, hn⟩ := hp
    rw [instrOf_of_push hn]
    show pushData c pc n.val = _
    rw [pushData, bufferRead_of_drop hd]
  · unfold instrOf
    split
    · rename_i n hn; exact absurd ⟨n, hn⟩ hp
    · trivial
    · exact ⟨lt_size_of_drop hd, getElem_of_drop hd⟩

/-! ## Decoding the whole code -/

theorem scan_skip : ∀ (k : Nat) (l : List UInt8), scan k l = scan 0 (l.drop k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: rest => by simp only [scan, List.drop_succ_cons]; exact scan_skip k rest

theorem scan_cons (b : UInt8) (rest : List UInt8) :
    scan 0 (b :: rest) = instrOf b rest :: scan 0 (rest.drop (immLen b)) := by
  rw [scan, scan_skip]

theorem drop_next {c : ByteArray} {pc : Nat} {b : UInt8} {rest : List UInt8} (w : Nat)
    (hd : c.data.toList.drop pc = b :: rest) :
    c.data.toList.drop (pc + (1 + w)) = rest.drop w := by
  rw [← Nat.add_assoc, ← List.drop_drop, drop_succ_of_drop hd]

/-- From any offset, the code holds what `scan` reads. -/
theorem raw_scan (c : ByteArray) (σ : Nat → U256) (pc : Nat) :
    Along (Instr.Raw c σ) pc (scan 0 (c.data.toList.drop pc)) := by
  cases hd : c.data.toList.drop pc with
  | nil => rw [scan]; trivial
  | cons b rest =>
      have := lt_size_of_drop hd
      rw [scan_cons]
      refine ⟨raw_instrOf hd σ, ?_⟩
      rw [width_instrOf, ← drop_next _ hd]
      exact raw_scan c σ _
termination_by c.size - pc
decreasing_by omega

/-! ## Jump destinations

EthLib's scan steps by `nextOpcode`, which is the width of the instruction that `scan` reads. So
its opcode boundaries are the offsets of the instructions (`starts`), and its jump destinations
those of the `JUMPDEST`s (`jds`). -/

/-- The offsets of the instructions, where the first one is at `pc`. -/
def starts (pc : Nat) : List Instr → List Nat
  | [] => []
  | i :: rest => pc :: starts (pc + i.width) rest

/-- The offsets of the `JUMPDEST`s among the instructions, where the first instruction is at `pc`.
-/
def jds (pc : Nat) : List Instr → List Nat
  | [] => []
  | i :: rest => if i.isJumpdest then pc :: jds (pc + i.width) rest else jds (pc + i.width) rest

theorem nextOpcode_of_drop {c : ByteArray} {pc : Nat} {b : UInt8} {rest : List UInt8}
    (hd : c.data.toList.drop pc = b :: rest) :
    nextOpcode c pc = pc + (instrOf b rest).width := by
  rw [width_instrOf]
  unfold nextOpcode
  rw [byteAtOrZero_of_drop hd]
  split
  · rename_i n hn; rw [immLen_of_push hn]; omega
  · rename_i hn
    rw [immLen_of_not_push (fun n h => hn n h)]

theorem width_pos (i : Instr) : 1 ≤ i.width := by
  cases i <;> simp [Instr.width]

theorem le_of_mem_starts : ∀ {pc n : Nat} {is : List Instr}, n ∈ starts pc is → pc ≤ n
  | _, _, [], h => by simp [starts] at h
  | pc, n, i :: is, h => by
      simp only [starts, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · have := le_of_mem_starts h; omega

theorem jds_sub_starts : ∀ {pc n : Nat} {is : List Instr}, n ∈ jds pc is → n ∈ starts pc is
  | _, _, [], h => by simp [jds] at h
  | pc, n, i :: is, h => by
      simp only [jds] at h
      simp only [starts, List.mem_cons]
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (jds_sub_starts h)
      · exact Or.inr (jds_sub_starts h)

/-- A boundary of EthLib's scan from `s` is an offset of an instruction that `scan` reads. -/
theorem mem_starts_of_boundaryFrom {c : ByteArray} {s t : Nat} (h : BoundaryFrom c s t) :
    t ∈ starts s (scan 0 (c.data.toList.drop s)) := by
  induction h with
  | @here s hs =>
      cases hd : c.data.toList.drop s with
      | nil => have : c.data.toList.length ≤ s := List.drop_eq_nil_iff.mp hd
               simp at this; omega
      | cons b rest => rw [scan_cons]; exact List.mem_cons_self
  | @step s p hs _ ih =>
      cases hd : c.data.toList.drop s with
      | nil => have : c.data.toList.length ≤ s := List.drop_eq_nil_iff.mp hd
               simp at this; omega
      | cons b rest =>
          rw [nextOpcode_of_drop hd, width_instrOf, drop_next _ hd, ← width_instrOf b rest] at ih
          rw [scan_cons]
          exact List.mem_cons_of_mem _ ih

/-- Conversely, every offset of an instruction is a boundary. -/
theorem boundaryFrom_of_mem_starts (c : ByteArray) (s : Nat) {t : Nat}
    (h : t ∈ starts s (scan 0 (c.data.toList.drop s))) : BoundaryFrom c s t := by
  cases hd : c.data.toList.drop s with
  | nil => rw [hd] at h; simp [scan, starts] at h
  | cons b rest =>
      have hs := lt_size_of_drop hd
      simp only [hd, scan_cons] at h
      simp only [starts, List.mem_cons] at h
      rcases h with rfl | h
      · exact .here hs
      · refine .step hs ?_
        rw [nextOpcode_of_drop hd]
        apply boundaryFrom_of_mem_starts
        have he : c.data.toList.drop (s + (instrOf b rest).width) = rest.drop (immLen b) := by
          rw [width_instrOf, drop_next _ hd]
        rw [he]
        exact h
termination_by c.size - s
decreasing_by have := width_pos (instrOf b rest); omega

theorem boundaryFrom_iff (c : ByteArray) (s t : Nat) :
    BoundaryFrom c s t ↔ t ∈ starts s (scan 0 (c.data.toList.drop s)) :=
  ⟨mem_starts_of_boundaryFrom, boundaryFrom_of_mem_starts c s⟩

/-- At an offset of an instruction, the instruction is a `JUMPDEST` iff the byte there is. -/
theorem mem_jds_iff (c : ByteArray) (s : Nat) {t : Nat}
    (h : t ∈ starts s (scan 0 (c.data.toList.drop s))) :
    t ∈ jds s (scan 0 (c.data.toList.drop s)) ↔ byteAtOrZero c t = JUMPDEST := by
  cases hd : c.data.toList.drop s with
  | nil => rw [hd] at h; simp [scan, starts] at h
  | cons b rest =>
      have hs := lt_size_of_drop hd
      simp only [hd, scan_cons] at h ⊢
      have hw := width_pos (instrOf b rest)
      have hnext : rest.drop (immLen b) = c.data.toList.drop (s + (instrOf b rest).width) := by
        rw [width_instrOf, drop_next _ hd]
      simp only [starts, List.mem_cons] at h
      simp only [jds, isJumpdest_instrOf]
      rcases h with rfl | h
      · rw [byteAtOrZero_of_drop hd]
        have hnot : t ∉ jds (t + (instrOf b rest).width) (scan 0 (rest.drop (immLen b))) :=
          fun hm => by have := le_of_mem_starts (jds_sub_starts hm); omega
        by_cases hj : b = JUMPDEST
        · simp [hj]
        · simp [hj, hnot]
      · have hne : t ≠ s := by have := le_of_mem_starts h; omega
        rw [hnext] at h ⊢
        have ih := mem_jds_iff c (s + (instrOf b rest).width) h
        split
        · simp only [List.mem_cons, hne, false_or]; exact ih
        · exact ih
termination_by c.size - s
decreasing_by omega

/-- A valid jump destination of the code is the offset of a `JUMPDEST` that `scan` reads. -/
theorem isValidJumpDest_iff_jds (c : ByteArray) (t : Nat) :
    isValidJumpDest (validJumpDestinations c) t = true ↔ t ∈ jds 0 (scan 0 c.data.toList) := by
  rw [isValidJumpDest_iff_boundaryFrom, boundaryFrom_iff]
  have key := fun h => mem_jds_iff c 0 (t := t) h
  simp only [List.drop_zero] at key ⊢
  constructor
  · rintro ⟨hs, hb⟩; exact (key hs).mpr hb
  · intro hj; exact ⟨jds_sub_starts hj, (key (jds_sub_starts hj)).mp hj⟩

/-! ## Instructions with their immutables filled in -/

/-- Replaces an immutable by a `PUSH32` of its value. -/
def Instr.inst (σ : Nat → U256) : Instr → Instr
  | .immutable k => .push 32 (σ k).toNat
  | i => i

theorem raw_inst {c : ByteArray} {σ : Nat → U256} {pc : Nat} (i : Instr)
    (h : (i.inst σ).Raw c σ pc) : i.Raw c σ pc := by
  cases i with
  | immutable k =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    have h2' : pushData c pc 32 = BitVec.ofNat 256 (σ k).toNat := h2
    show pushData c pc 32 = σ k
    rw [h2']; simp
  | _ => exact h

theorem inst_width (σ : Nat → U256) (i : Instr) : (i.inst σ).width = i.width := by
  cases i <;> rfl

theorem inst_isJumpdest (σ : Nat → U256) (i : Instr) :
    (i.inst σ).isJumpdest = i.isJumpdest := by
  cases i <;> rfl

theorem erase_width (i : Instr) : i.erase.width = i.width := by cases i <;> rfl

theorem erase_isJumpdest (i : Instr) : i.erase.isJumpdest = i.isJumpdest := by cases i <;> rfl

theorem along_inst {c : ByteArray} {σ : Nat → U256} :
    ∀ {pc : Nat} {J : List Instr}, Along (Instr.Raw c σ) pc (J.map (Instr.inst σ)) →
      Along (Instr.Raw c σ) pc J
  | _, [], _ => trivial
  | _, i :: J, h => by
      refine ⟨raw_inst i h.1, ?_⟩
      have := h.2
      rw [inst_width] at this
      exact along_inst this

/-- `jds` only depends on the widths and on which instructions are `JUMPDEST`s. -/
theorem jds_map {f : Instr → Instr} (hw : ∀ i, (f i).width = i.width)
    (hj : ∀ i, (f i).isJumpdest = i.isJumpdest) : ∀ (pc : Nat) (J : List Instr),
    jds pc (J.map f) = jds pc J
  | _, [] => rfl
  | pc, i :: J => by simp only [List.map_cons, jds, hw, hj, jds_map hw hj _ J]

/-- `starts` only depends on the widths. -/
theorem starts_map {f : Instr → Instr} (hw : ∀ i, (f i).width = i.width) :
    ∀ (pc : Nat) (J : List Instr), starts pc (J.map f) = starts pc J
  | _, [] => rfl
  | pc, i :: J => by simp only [List.map_cons, starts, hw, starts_map hw _ J]

/-! ## Decoding the deployed code -/

/-- Scanning the filled template gives the instructions with their immutables filled in. Filling
does not change the length. -/
theorem scan_fill (σ : Nat → U256) : ∀ (J : List Instr) (l : List UInt8),
    scan 0 l = J.map Instr.erase → fits J l.length = true →
      scan 0 (fill σ J l) = J.map (Instr.inst σ) ∧ (fill σ J l).length = l.length
  | [], l, h, _ => by
      cases l with
      | nil => simp [fill, scan]
      | cons b rest => rw [scan_cons] at h; simp at h
  | i :: J, l, h, hf => by
      cases l with
      | nil => simp [scan] at h
      | cons b rest =>
        rw [scan_cons, List.map_cons, List.cons.injEq] at h
        obtain ⟨hi, hJ⟩ := h
        simp only [fits, Bool.and_eq_true] at hf
        obtain ⟨hfi, hfJ⟩ := hf
        have hw : i.width = 1 + immLen b := by
          rw [← erase_width, ← hi, width_instrOf]
        generalize hwdef : immLen b = w at hw hJ
        have hlen : (b :: rest).length - i.width = (rest.drop w).length := by
          simp [hw]; omega
        rw [hlen] at hfJ
        obtain ⟨ihs, ihl⟩ := scan_fill σ J (rest.drop w) hJ hfJ
        have hX : w ≤ rest.length ∨ fill σ J (rest.drop w) = [] := by
          by_cases hr : w ≤ rest.length
          · exact Or.inl hr
          · right
            have hnil : rest.drop w = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil] at hJ ihl
            cases J with
            | nil => simp [fill]; omega
            | cons _ _ => simp [scan] at hJ
        have hdrop : (b :: rest).drop i.width = rest.drop w := by simp [hw, Nat.add_comm]
        cases i with
        | immutable k =>
          have hpush : Op.decode b = some (.push 32) := by
            have := congrArg Instr.toOp? hi
            rw [toOp?_instrOf] at this
            exact this
          have hw32 : w = 32 := by rw [← hwdef, immLen_of_push hpush]; rfl
          subst hw32
          have hr : 32 ≤ rest.length := by simp [Instr.fitsIn] at hfi; omega
          have hdata : Instr.data σ (.immutable k) (b :: rest) = (wordBytes (σ k)).data.toList :=
            rfl
          simp only [fill, hdata, hdrop, List.take_succ_cons, List.take_zero, List.nil_append,
            List.cons_append]
          have hwl := wordBytes_length (σ k)
          refine ⟨?_, ?_⟩
          · have hdrop2 : ((wordBytes (σ k)).data.toList ++ fill σ J (rest.drop 32)).drop 32
                = fill σ J (rest.drop 32) := List.drop_left' hwl
            have htake2 : ((wordBytes (σ k)).data.toList ++ fill σ J (rest.drop 32)).take 32
                = (wordBytes (σ k)).data.toList := List.take_left' hwl
            have h32 : ((32 : Fin 33) : Nat) = 32 := rfl
            have himm : immediate 32 ((wordBytes (σ k)).data.toList ++ fill σ J (rest.drop 32))
                = (wordBytes (σ k)).data.toList := by
              unfold immediate; rw [htake2]; simp [hwl]
            rw [scan_cons, immLen_of_push hpush, h32, hdrop2, ihs, instrOf_of_push hpush, h32, himm,
              ofBE_wordBytes]
            rfl
          · simp [hwl, ihl]; omega
        | _ =>
          have hdata : ∀ i : Instr, i.width = 1 + w → (∀ k, i ≠ .immutable k) →
              Instr.data σ i (b :: rest) = rest.take w := by
            intro i hi hk
            cases i with
            | immutable k => exact absurd rfl (hk k)
            | _ => simp [Instr.data, hi]
          rw [fill, hdata _ hw (by simp), hdrop]
          simp only [List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append]
          have h1 : (rest.take w ++ fill σ J (rest.drop w)).take w = rest.take w := by
            rcases hX with h | h <;> simp [h, List.take_take]
          have h2 : (rest.take w ++ fill σ J (rest.drop w)).drop w = fill σ J (rest.drop w) := by
            rcases hX with h | h <;> simp [h]
          have h3 : (rest.take w ++ fill σ J (rest.drop w)).length
              = min w rest.length + (fill σ J (rest.drop w)).length := by simp
          rw [scan_cons, hwdef, h2, ihs,
            instrOf_congr b (r := rest.take w ++ fill σ J (rest.drop w)) (r' := rest) (by
              rw [hwdef]; unfold immediate; rw [h1, h3]; congr 2
              rcases hX with h | h
              · omega
              · rw [h, List.length_nil]; omega), hi]
          refine ⟨rfl, ?_⟩
          simp only [List.length_cons, h3, ihl, List.length_drop]
          omega

/-! ## Sections -/

theorem join_cons (p : Nat × List Instr) (t : List (Nat × List Instr)) :
    join (p :: t) = p.2 ++ join t := by
  simp [join]

theorem join_cut : ∀ (pc : Nat) (L : List Instr), join (cut pc L) = L
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := join_cut (pc + i.width) rest
      simp only [cut]
      cases h : cut (pc + i.width) rest with
      | nil => rw [h] at ih; simp [join, ← ih]
      | cons p more =>
        rw [h, join_cons] at ih
        obtain ⟨q, s⟩ := p
        dsimp only
        split <;> simp [join_cons, ← ih]

theorem join_erase : ∀ t : List (Nat × List Instr),
    join (eraseImmutables t) = (join t).map Instr.erase
  | [] => rfl
  | p :: t => by
      rw [show eraseImmutables (p :: t) = (p.1, p.2.map Instr.erase) :: eraseImmutables t from rfl,
        join_cons, join_cons, join_erase t, List.map_append]

theorem sectionWidth_append : ∀ (A B : List Instr),
    sectionWidth (A ++ B) = sectionWidth A + sectionWidth B
  | [], _ => by simp [sectionWidth]
  | i :: A, B => by simp only [List.cons_append, sectionWidth, sectionWidth_append A B]; omega

theorem sectionWidth_map {f : Instr → Instr} (hw : ∀ i, (f i).width = i.width) :
    ∀ (s : List Instr), sectionWidth (s.map f) = sectionWidth s
  | [] => rfl
  | i :: s => by simp only [List.map_cons, sectionWidth, hw, sectionWidth_map hw s]

theorem sectionWidth_pos : ∀ {s : List Instr}, s ≠ [] → 0 < sectionWidth s
  | [], h => absurd rfl h
  | i :: _, _ => by have := width_pos i; simp only [sectionWidth]; omega

theorem startsJD_erase (s : List Instr) : startsJD (s.map Instr.erase) = startsJD s := by
  cases s with
  | nil => rfl
  | cons i _ => simp [startsJD, erase_isJumpdest]

theorem shape_cut : ∀ (pc : Nat) (L : List Instr), Shape pc (cut pc L)
  | _, [] => trivial
  | pc, i :: rest => by
      have ih := shape_cut (pc + i.width) rest
      simp only [cut]
      cases h : cut (pc + i.width) rest with
      | nil => exact ⟨rfl, by simp, by simp, by simp, trivial⟩
      | cons p more =>
        rw [h] at ih
        obtain ⟨q, s⟩ := p
        obtain ⟨hq, hs, htl, hhd, hrest⟩ := ih
        dsimp only at hq hs htl hrest ⊢
        split
        · rename_i hj
          refine ⟨rfl, by simp, by simp, by simpa using hj, ?_⟩
          simp only [sectionWidth, Nat.add_zero]
          exact ⟨hq, hs, htl, hhd, by rw [hq]; exact hrest⟩
        · rename_i hj
          refine ⟨rfl, by simp, ?_, hhd, ?_⟩
          · intro j hj'
            cases s with
            | nil => simp at hj'
            | cons s0 s' =>
              rcases List.mem_cons.mp hj' with rfl | hj'
              · simpa [startsJD] using hj
              · exact htl j hj'
          · simp only [sectionWidth]; rw [← Nat.add_assoc]; exact hrest

theorem shape_erase : ∀ (pc : Nat) (t : List (Nat × List Instr)),
    Shape pc (eraseImmutables t) → Shape pc t
  | _, [], _ => trivial
  | pc, p :: t, h => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      dsimp only at h1 h2 h3 h5
      refine ⟨h1, fun he => h2 (by rw [he]; rfl), ?_, ?_, ?_⟩
      · intro i hi
        rw [← erase_isJumpdest]
        exact h3 _ (by rw [← List.map_tail]; exact List.mem_map_of_mem hi)
      · intro q hq
        cases t with
        | nil => simp at hq
        | cons q' t =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          subst hq
          have := h4 (q'.1, q'.2.map Instr.erase) rfl
          rwa [startsJD_erase] at this
      · rw [← sectionWidth_map erase_width]; exact shape_erase _ t h5

theorem along_table {P : Nat → Instr → Prop} : ∀ {pc : Nat} {t : List (Nat × List Instr)},
    Shape pc t → Along P pc (join t) → ∀ p ∈ t, Along P p.1 p.2
  | _, [], _, _, _, hp => absurd hp (by simp)
  | _, _ :: _, hs, hd, p, hp => by
      rw [join_cons] at hd
      obtain ⟨hA, hB⟩ := Along.append hd
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hs.1]; exact hA
      · exact along_table hs.2.2.2.2 hB p hp

theorem jds_append : ∀ (pc : Nat) (A B : List Instr),
    jds pc (A ++ B) = jds pc A ++ jds (pc + sectionWidth A) B
  | _, [], _ => by simp [jds, sectionWidth]
  | pc, i :: A, B => by
      simp only [List.cons_append, jds, jds_append (pc + i.width) A B, sectionWidth,
        Nat.add_assoc]
      split <;> rfl

theorem jds_none : ∀ (pc : Nat) (s : List Instr), (∀ i ∈ s, i.isJumpdest = false) → jds pc s = []
  | _, [], _ => rfl
  | pc, i :: s, h => by
      rw [jds, ite_eq_right (by simp [h i (by simp)]), jds_none _ s (fun j hj => h j (by simp [hj]))]

theorem jds_section (pc : Nat) (s : List Instr) (h : ∀ i ∈ s.tail, i.isJumpdest = false) :
    jds pc s = if startsJD s then [pc] else [] := by
  cases s with
  | nil => rfl
  | cons i s =>
    simp only [jds, startsJD, jds_none _ s h]
    by_cases hi : i.isJumpdest <;> simp [hi]

theorem jds_table : ∀ {pc : Nat} {t : List (Nat × List Instr)} (n : Nat), Shape pc t →
    (n ∈ jds pc (join t) ↔ ∃ s, (n, s) ∈ t ∧ startsJD s = true)
  | _, [], _, _ => by simp [join, jds]
  | _, (o, s) :: t, n, hs => by
      obtain ⟨h1, -, h3, -, h5⟩ := hs
      dsimp only at h1 h3 h5
      subst h1
      rw [join_cons, jds_append, jds_section _ _ h3, List.mem_append, jds_table n h5]
      by_cases hj : startsJD s = true
      · simp only [hj, ite_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro (rfl | ⟨s', hm, hj'⟩)
          · exact ⟨s, Or.inl ⟨rfl, rfl⟩, hj⟩
          · exact ⟨s', Or.inr hm, hj'⟩
        · rintro ⟨s', (⟨rfl, rfl⟩ | hm), hj'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨s', hm, hj'⟩
      · simp only [hj, Bool.false_eq_true, ite_false, List.not_mem_nil, false_or, List.mem_cons,
          Prod.mk.injEq]
        constructor
        · rintro ⟨s', hm, hj'⟩; exact ⟨s', Or.inr hm, hj'⟩
        · rintro ⟨s', (⟨rfl, rfl⟩ | hm), hj'⟩
          · exact absurd hj' hj
          · exact ⟨s', hm, hj'⟩

theorem shape_ge : ∀ {pc : Nat} {t : List (Nat × List Instr)}, Shape pc t → ∀ q ∈ t, pc ≤ q.1
  | _, [], _, _, hq => absurd hq (by simp)
  | _, _ :: _, hs, q, hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_of_eq hs.1.symm
      · have := shape_ge hs.2.2.2.2 q hq; omega

theorem shape_ascending : ∀ {pc : Nat} {t : List (Nat × List Instr)}, Shape pc t →
    t.Pairwise (fun a b => a.1 < b.1)
  | _, [], _ => List.Pairwise.nil
  | _, _ :: _, hs => by
      obtain ⟨h1, h2, -, -, h5⟩ := hs
      refine List.Pairwise.cons (fun q hq => ?_) (shape_ascending h5)
      have := shape_ge h5 q hq
      have := sectionWidth_pos h2
      omega

theorem cut_ne_nil (pc : Nat) (i : Instr) (rest : List Instr) : cut pc (i :: rest) ≠ [] := by
  simp only [cut]
  split
  · simp
  · split <;> simp

theorem mem_of_lookup {t : List (Nat × List Instr)} {n : Nat} {s : List Instr}
    (h : t.lookup n = some s) : (n, s) ∈ t := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

/-- The jump destinations of a code that scans to the sections, up to instructions of the same
width and `JUMPDEST`-ness. -/
theorem jumpdest_iff_of_scan {c : ByteArray} {table : List (Nat × List Instr)}
    {f : Instr → Instr} (hw : ∀ i, (f i).width = i.width) (hj : ∀ i, (f i).isJumpdest = i.isJumpdest)
    (hscan : scan 0 c.data.toList = (join table).map f) (hs : Shape 0 table) (t : Nat) :
    isValidJumpDest (validJumpDestinations c) t = true ↔
      ∃ s, (t, s) ∈ table ∧ startsJD s = true := by
  rw [isValidJumpDest_iff_jds, hscan, jds_map hw hj, jds_table _ hs]

/-! ## Consequences of `Checked` -/

section Checked

variable {bytes : List UInt8} {table : List (Nat × List Instr)}

/-- Scanning the template gives the instructions with their immutables erased. -/
theorem Checked.scan_eq (h : Checked bytes table) :
    scan 0 bytes = (join table).map Instr.erase := by
  have := congrArg join h.disassemble_eq
  rwa [disassemble, join_cut, join_erase] at this

/-- Scanning the deployed code gives the instructions with their immutables filled in. -/
theorem Checked.scan_filled (h : Checked bytes table) (σ : Nat → U256) :
    scan 0 (filled bytes σ table).data.toList = (join table).map (Instr.inst σ) ∧
      (filled bytes σ table).size = bytes.length := by
  have := scan_fill σ _ _ h.scan_eq h.fits_eq
  refine ⟨by simpa [filled] using this.1, ?_⟩
  show (fill σ (join table) bytes).toArray.size = _
  simpa using this.2

theorem Checked.shape (h : Checked bytes table) : Shape 0 table := by
  have := shape_cut 0 (scan 0 bytes)
  rw [← disassemble, h.disassemble_eq] at this
  exact shape_erase 0 table this

/-- The offsets are strictly ascending. -/
theorem Checked.ascending (h : Checked bytes table) : table.Pairwise (fun a b => a.1 < b.1) :=
  shape_ascending h.shape

/-- The first section is at offset 0. -/
theorem Checked.first (h : Checked bytes table) :
    table.head?.map (·.1) = if bytes = [] then none else some 0 := by
  have he := h.disassemble_eq
  have hs := h.shape
  cases bytes with
  | nil =>
    cases table with
    | nil => rfl
    | cons _ _ => simp [disassemble, scan, cut, eraseImmutables] at he
  | cons b rest =>
    rw [disassemble, scan_cons] at he
    cases table with
    | nil => exact absurd he (cut_ne_nil _ _ _)
    | cons p t => simp [hs.1]

/-- Every section is held by the deployed code at its offset. -/
theorem Checked.decodes (h : Checked bytes table) (σ : Nat → U256) :
    ∀ p ∈ table, Along (Instr.Raw (filled bytes σ table) σ) p.1 p.2 := by
  have hd := raw_scan (filled bytes σ table) σ 0
  rw [List.drop_zero, (h.scan_filled σ).1] at hd
  exact along_table h.shape (along_inst hd)

/-- `Checked.decodes` for a section found by `lookup`. -/
theorem Checked.decodes_lookup (h : Checked bytes table) (σ : Nat → U256) {t : Nat}
    {s : List Instr} (hl : table.lookup t = some s) :
    Along (Instr.Raw (filled bytes σ table) σ) t s :=
  h.decodes σ _ (mem_of_lookup hl)

/-- An offset is a valid jump destination of the deployed code iff a section starts there with a
`JUMPDEST`. -/
theorem Checked.jumpdest_iff (h : Checked bytes table) (σ : Nat → U256) (t : Nat) :
    isValidJumpDest (validJumpDestinations (filled bytes σ table)) t = true ↔
      ∃ s, (t, s) ∈ table ∧ startsJD s = true :=
  jumpdest_iff_of_scan (inst_width σ) (inst_isJumpdest σ) (h.scan_filled σ).1 h.shape t

/-- The same for the template, or any code whose bytes are those of the template. -/
theorem Checked.jumpdest_iff_template (h : Checked bytes table) {c : ByteArray}
    (hc : c.data.toList = bytes) (t : Nat) :
    isValidJumpDest (validJumpDestinations c) t = true ↔
      ∃ s, (t, s) ∈ table ∧ startsJD s = true :=
  jumpdest_iff_of_scan erase_width erase_isJumpdest (by rw [hc]; exact h.scan_eq) h.shape t

end Checked

end EVM.Disassembly
