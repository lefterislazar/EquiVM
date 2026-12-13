import Reasoning.MemCascade
import Reasoning.Reach
import Reasoning.Initcode
import Stele.Refine

/-!
# Immutables — runtimes patched from a template at fixed sites

Immutable-aware runtime summaries execute the runtime obtained by writing words into a concrete
template at the sites of a `Layout`.  A site is an offset, a width and a key; it receives the low
`width` bytes of the key's word (32 for a PUSH32 immutable, 20 for a PUSH20 address).  The writes
are EthLib's `memoryWrite`, in place, so the runtime has the template's size.

What a stepper reads from the runtime is then the template's, away from the sites (`opAt_runtime`,
`pushData_runtime`, `validJumpDestinations_runtime`), and the key's word at a site
(`pushData_runtime_site`).
-/

open Stele EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic Reasoning.Reach
  Reasoning.Theory

namespace Reasoning.Immutables

/-- A site's offset and width describe a fixed patch region. Keys may occur
    at several sites, so one valuation supplies every copy of an immutable. -/
structure Layout where
  sites : List (Nat × Nat × String)

/-- Whether `[lo, hi)` misses every site. -/
def Layout.disjoint (layout : Layout) (lo hi : Nat) : Bool :=
  layout.sites.all (fun site => decide (hi ≤ site.1 ∨ site.1 + site.2.1 ≤ lo))

/-- The low `width` bytes of a word, as a PUSH`width` holds them. -/
def Layout.siteBytes (width : Nat) (word : U256) : ByteArray :=
  (wordBytes word).extract (32 - width) 32

/-- The word a PUSH`width` of the site's bytes pushes. -/
def Layout.siteWord (width : Nat) (word : U256) : U256 :=
  loadWord (Layout.siteBytes width word) 0 width

/-- Write the low `width` bytes of a word at one site. -/
def Layout.writeSite (code : ByteArray) (site : Nat × Nat × String)
    (words : String → U256) : ByteArray :=
  memoryWrite code site.1 (Layout.siteBytes site.2.1 (words site.2.2))

/-- The runtime: the template with every site written, in order. -/
def Layout.runtime (layout : Layout) (template : ByteArray) (words : String → U256) : ByteArray :=
  layout.sites.foldl (fun code site => Layout.writeSite code site words) template

/-- Check that every site is one word wide and fits in the template. -/
def Layout.inBounds (layout : Layout) (template : ByteArray) : Bool :=
  layout.sites.all (fun site =>
    decide (site.2.1 = 32) && decide (site.1 + site.2.1 ≤ template.size))

/-- Check that every site is 1 to 32 bytes wide and fits in the template. -/
def Layout.inBoundsN (layout : Layout) (template : ByteArray) : Bool :=
  layout.sites.all (fun site =>
    decide (0 < site.2.1 ∧ site.2.1 ≤ 32 ∧ site.1 + site.2.1 ≤ template.size))

theorem Layout.boundAt {layout : Layout} {template : ByteArray}
    (h : layout.inBounds template = true) (site : Nat × Nat × String)
    (hs : site ∈ layout.sites) : site.1 + 32 ≤ template.size := by
  unfold Layout.inBounds at h
  have hsite := List.all_eq_true.mp h site hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsite
  rw [← hsite.1]
  exact hsite.2

theorem Layout.inBoundsN_of_inBounds {layout : Layout} {template : ByteArray}
    (hbound : layout.inBounds template = true) :
    layout.inBoundsN template = true := by
  unfold Layout.inBoundsN
  apply List.all_eq_true.mpr
  intro site hs
  have h := List.all_eq_true.mp hbound site hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  apply decide_eq_true
  omega

theorem Layout.widths32_of_inBounds {layout : Layout} {template : ByteArray}
    (hbound : layout.inBounds template = true) :
    ∀ site ∈ layout.sites, site.2.1 = 32 := by
  intro site hs
  have hsite := List.all_eq_true.mp hbound site hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsite
  exact hsite.1

private theorem Layout.sites_of_inBoundsN {layout : Layout} {template : ByteArray}
    (hbound : layout.inBoundsN template = true) :
    ∀ site ∈ layout.sites, 0 < site.2.1 ∧ site.2.1 ≤ 32 ∧ site.1 + site.2.1 ≤ template.size :=
  fun site hs => decide_eq_true_eq.mp (List.all_eq_true.mp hbound site hs)

/-! ## Bytes of the runtime -/

theorem Layout.siteBytes_size (width : Nat) (word : U256) (hwidth : width ≤ 32) :
    (Layout.siteBytes width word).size = width := by
  unfold Layout.siteBytes
  rw [ByteArray.size_extract, size_wordBytes]
  omega

private theorem Layout.writeSite_size (code : ByteArray) (site : Nat × Nat × String)
    (words : String → U256) (hwidth : site.2.1 ≤ 32) (hbound : site.1 + site.2.1 ≤ code.size) :
    (Layout.writeSite code site words).size = code.size :=
  size_memoryWrite (by rw [Layout.siteBytes_size _ _ hwidth]; exact hbound)

private theorem Layout.byteAtOrZero_writeSite (code : ByteArray) (site : Nat × Nat × String)
    (words : String → U256) (hwidth : site.2.1 ≤ 32) (hbound : site.1 + site.2.1 ≤ code.size)
    (i : Nat) :
    byteAtOrZero (Layout.writeSite code site words) i =
      if site.1 ≤ i ∧ i < site.1 + site.2.1 then
        byteAtOrZero (Layout.siteBytes site.2.1 (words site.2.2)) (i - site.1)
      else byteAtOrZero code i := by
  unfold Layout.writeSite
  rw [byteAtOrZero_memoryWrite (by rw [Layout.siteBytes_size _ _ hwidth]; exact hbound),
    Layout.siteBytes_size _ _ hwidth]

/-- Writing sites that fit keeps the size, and the bytes outside them. -/
private theorem Layout.foldl_writeSite (sites : List (Nat × Nat × String)) (code : ByteArray)
    (words : String → U256)
    (hsites : ∀ site ∈ sites, 0 < site.2.1 ∧ site.2.1 ≤ 32 ∧ site.1 + site.2.1 ≤ code.size) :
    (sites.foldl (fun c site => Layout.writeSite c site words) code).size = code.size ∧
      ∀ i, (∀ site ∈ sites, i + 1 ≤ site.1 ∨ site.1 + site.2.1 ≤ i) →
        byteAtOrZero (sites.foldl (fun c site => Layout.writeSite c site words) code) i =
          byteAtOrZero code i := by
  induction sites generalizing code with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons site rest ih =>
      simp only [List.foldl_cons]
      have hs := hsites site List.mem_cons_self
      have hsize := Layout.writeSite_size code site words hs.2.1 hs.2.2
      obtain ⟨ihs, ihb⟩ := ih (Layout.writeSite code site words)
        (fun s hm => hsize ▸ hsites s (List.mem_cons_of_mem _ hm))
      refine ⟨ihs.trans hsize, fun i hi => ?_⟩
      rw [ihb i (fun s hm => hi s (List.mem_cons_of_mem _ hm)),
        Layout.byteAtOrZero_writeSite code site words hs.2.1 hs.2.2, if_neg]
      rcases hi site List.mem_cons_self with h | h <;> omega

theorem Layout.runtime_size_of_boundsN {layout : Layout} {template : ByteArray}
    {words : String → U256} (hbound : layout.inBoundsN template = true) :
    (layout.runtime template words).size = template.size :=
  (Layout.foldl_writeSite layout.sites template words (Layout.sites_of_inBoundsN hbound)).1

theorem Layout.runtime_size_of_bounds {layout : Layout} {template : ByteArray}
    {words : String → U256} (h : layout.inBounds template = true) :
    (layout.runtime template words).size = template.size :=
  Layout.runtime_size_of_boundsN (Layout.inBoundsN_of_inBounds h)

/-- A byte outside every site is the template's, in range or not. -/
theorem Layout.byteAtOrZero_runtime_of_disjoint {layout : Layout} {template : ByteArray}
    {words : String → U256} {i : Nat} (hbound : layout.inBoundsN template = true)
    (hdisj : layout.disjoint i (i + 1) = true) :
    byteAtOrZero (layout.runtime template words) i = byteAtOrZero template i :=
  (Layout.foldl_writeSite layout.sites template words (Layout.sites_of_inBoundsN hbound)).2 i
    fun site hs => decide_eq_true_eq.mp (List.all_eq_true.mp hdisj site hs)

/-- A disjointness check on a window gives one on each of its bytes. -/
theorem Layout.disjoint_mono {layout : Layout} {lo hi lo' hi' : Nat}
    (h : layout.disjoint lo hi = true) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    layout.disjoint lo' hi' = true := by
  unfold Layout.disjoint at h ⊢
  refine List.all_eq_true.mpr fun site hs => ?_
  have := decide_eq_true_eq.mp (List.all_eq_true.mp h site hs)
  exact decide_eq_true (by omega)

/-- A block of the template outside every site is a block of the runtime. -/
theorem Layout.holds_runtime_of_disjoint {layout : Layout} {template bytes : ByteArray}
    {words : String → U256} {s : Nat} (hbound : layout.inBoundsN template = true)
    (h : Holds template s bytes) (hdisj : layout.disjoint s (s + bytes.size) = true) :
    Holds (layout.runtime template words) s bytes :=
  Holds.of_byteAtOrZero (by rw [Layout.runtime_size_of_boundsN hbound]; exact h.1) fun k hk => by
    rw [Layout.byteAtOrZero_runtime_of_disjoint hbound
      (Layout.disjoint_mono hdisj (by omega) (by omega)), h.byteAtOrZero_eq hk]

/-- The runtime holds a site's bytes when no later site overlaps it. -/
theorem Layout.holds_runtime_site {layout : Layout} {template : ByteArray}
    {words : String → U256} (off width : Nat) (key : String)
    (before after : List (Nat × Nat × String))
    (hsplit : layout.sites = before ++ (off, width, key) :: after)
    (hbound : layout.inBoundsN template = true)
    (hafter : ∀ site ∈ after, off + width ≤ site.1 ∨ site.1 + site.2.1 ≤ off) :
    Holds (layout.runtime template words) off (Layout.siteBytes width (words key)) := by
  have hsites := Layout.sites_of_inBoundsN hbound
  rw [hsplit] at hsites
  have hsite := hsites (off, width, key) (by simp)
  dsimp only at hsite
  obtain ⟨hmid, -⟩ := Layout.foldl_writeSite before template words
    (fun s hs => hsites s (by simp [hs]))
  set mid := before.foldl (fun c site => Layout.writeSite c site words) template
  have hfit : off + (Layout.siteBytes width (words key)).size ≤ mid.size := by
    rw [Layout.siteBytes_size _ _ hsite.2.1, hmid]; exact hsite.2.2
  have hhead : Holds (Layout.writeSite mid (off, width, key) words) off
      (Layout.siteBytes width (words key)) := holds_memoryWrite hfit
  have hheadSize := Layout.writeSite_size mid (off, width, key) words hsite.2.1
    (by rw [hmid]; exact hsite.2.2)
  obtain ⟨-, hrest⟩ := Layout.foldl_writeSite after (Layout.writeSite mid (off, width, key) words)
    words (fun s hs => by rw [hheadSize, hmid]; exact hsites s (by simp [hs]))
  unfold Layout.runtime
  rw [hsplit, List.foldl_append, List.foldl_cons]
  refine Holds.of_byteAtOrZero ?_ fun k hk => ?_
  · have := (Layout.foldl_writeSite after (Layout.writeSite mid (off, width, key) words) words
      (fun s hs => by rw [hheadSize, hmid]; exact hsites s (by simp [hs]))).1
    rw [this]; exact hhead.1
  · rw [hrest (off + k) fun s hs => by
      rw [Layout.siteBytes_size _ _ hsite.2.1] at hk
      rcases hafter s hs with h | h <;> omega]
    exact hhead.byteAtOrZero_eq hk

/-! ## What a stepper reads from the runtime -/

/-- An opcode byte outside every site decodes as in the template. -/
theorem Layout.opAt_runtime {fork : Fork} {layout : Layout} {template : ByteArray}
    {words : String → U256} {pc : Nat} (hbound : layout.inBoundsN template = true)
    (hdisj : layout.disjoint pc (pc + 1) = true) :
    opAt fork (layout.runtime template words) pc = opAt fork template pc := by
  have hsize := Layout.runtime_size_of_boundsN (words := words) hbound
  by_cases hpc : pc < template.size
  · exact opAt_congr (by rw [hsize]; exact hpc) hpc
      (Layout.byteAtOrZero_runtime_of_disjoint hbound hdisj)
  · have hpc' : ¬ pc < (layout.runtime template words).size := by rw [hsize]; exact hpc
    simp only [opAt, dif_neg hpc, dif_neg hpc']

/-- Push data outside every site is the template's. -/
theorem Layout.pushData_runtime {layout : Layout} {template : ByteArray}
    {words : String → U256} {pc n : Nat} (hbound : layout.inBoundsN template = true)
    (hdisj : layout.disjoint (pc + 1) (pc + 1 + n) = true) :
    pushData (layout.runtime template words) pc n = pushData template pc n :=
  pushData_congr fun j hj =>
    Layout.byteAtOrZero_runtime_of_disjoint hbound (Layout.disjoint_mono hdisj (by omega) (by omega))

/-- A PUSH whose data is a site that no later site overlaps pushes the key's word, cut to the
    site's width. -/
theorem Layout.pushData_runtime_site {layout : Layout} {template : ByteArray}
    {words : String → U256} (pc off width : Nat) (key : String)
    (before after : List (Nat × Nat × String))
    (hpc : pc + 1 = off)
    (hsplit : layout.sites = before ++ (off, width, key) :: after)
    (hbound : layout.inBoundsN template = true)
    (hafter : ∀ site ∈ after, off + width ≤ site.1 ∨ site.1 + site.2.1 ≤ off) :
    pushData (layout.runtime template words) pc width = Layout.siteWord width (words key) := by
  have hsite := Layout.sites_of_inBoundsN hbound (off, width, key) (by rw [hsplit]; simp)
  subst hpc
  exact pushData_of_holds
    (Layout.holds_runtime_site _ width key before after hsplit hbound hafter)
    (Layout.siteBytes_size _ _ hsite.2.1)

theorem Layout.siteBytes32 (word : U256) : Layout.siteBytes 32 word = wordBytes word := by
  unfold Layout.siteBytes
  rw [Nat.sub_self, ← size_wordBytes word, ByteArray.extract_zero_size]

theorem Layout.siteWord32 (word : U256) : Layout.siteWord 32 word = word := by
  rw [Layout.siteWord, Layout.siteBytes32, loadWord_wordBytes]

/-! ## Jump destinations of the runtime

The jump-destination scan reads only the bytes at opcode boundaries.  Immutable sites are push
data, so the scan of the template never reads a site; then the runtime has the template's jump
destinations.  `Layout.scanDisjoint` is that condition as a concrete check on the template. -/

/-- Whether every opcode boundary of `code` lies outside every site. -/
def Layout.scanDisjoint (layout : Layout) (code : ByteArray) : Bool :=
  (opcodePositions code).all fun i => layout.disjoint i (i + 1)

theorem Layout.validJumpDestinations_runtime {layout : Layout} {template : ByteArray}
    {words : String → U256} (hbound : layout.inBoundsN template = true)
    (hscan : layout.scanDisjoint template = true) :
    validJumpDestinations (layout.runtime template words) = validJumpDestinations template :=
  (validJumpDestinations_eq_of_agree (Layout.runtime_size_of_boundsN hbound).symm fun q hq =>
    (Layout.byteAtOrZero_runtime_of_disjoint hbound (List.all_eq_true.mp hscan q hq)).symm).symm

/-! ## The runtime as constructor memory writes

A solc constructor copies the template to memory and MSTOREs each immutable at its site.  For a
layout of word sites inside the template, the runtime is exactly that cascade of writes. -/

/-- The writes of a layout, as MSTOREs: each site's offset and its key's word. -/
def Layout.writes (layout : Layout) (words : String → U256) : List (U256 × U256) :=
  layout.sites.map (fun (off, _, key) => (BitVec.ofNat 256 off, words key))

theorem Layout.runtime_eq_writeCascade {layout : Layout} {template : ByteArray}
    {words : String → U256} (hbound : layout.inBounds template = true)
    (hsize : template.size < 2 ^ 256) :
    layout.runtime template words = writeCascade template (layout.writes words) := by
  have hw := Layout.widths32_of_inBounds hbound
  have hb := Layout.boundAt hbound
  unfold Layout.runtime Layout.writes
  clear hbound
  generalize layout.sites = sites at hw hb ⊢
  induction sites generalizing template with
  | nil => rfl
  | cons site rest ih =>
      obtain ⟨off, width, key⟩ := site
      have hw0 : width = 32 := hw _ List.mem_cons_self
      have hb0 : off + 32 ≤ template.size := hb _ List.mem_cons_self
      subst hw0
      have hoff : (BitVec.ofNat 256 off).toNat = off := ulit_toNat' _ (by omega)
      have hstep : Layout.writeSite template (off, 32, key) words =
          writeWord template (BitVec.ofNat 256 off) (words key) := by
        rw [writeWord_of_le (words key) (by rw [hoff]; exact hb0), hoff]
        show memoryWrite template off (Layout.siteBytes 32 (words key)) = _
        rw [Layout.siteBytes32]
      have hsz : (Layout.writeSite template (off, 32, key) words).size = template.size :=
        Layout.writeSite_size _ _ _ (Nat.le_refl _) hb0
      simp only [List.foldl_cons, List.map_cons, writeCascade_cons]
      rw [← hstep]
      apply ih
      · rw [hsz]; exact hsize
      · exact fun s hs => hw s (List.mem_cons_of_mem _ hs)
      · intro s hs; rw [hsz]; exact hb s (List.mem_cons_of_mem _ hs)

theorem Layout.windowDisjoint {layout : Layout} {template : ByteArray}
    {words : String → U256} {lo hi : Nat}
    (hbound : layout.inBounds template = true) (hsize : template.size < 2 ^ 256)
    (hdisj : layout.disjoint lo hi = true) (hlo : lo ≤ hi) :
    WindowDisjointFromWrites lo (hi - lo) (layout.writes words) := by
  have hw := Layout.widths32_of_inBounds hbound
  have hb := Layout.boundAt hbound
  have hd : ∀ site ∈ layout.sites, hi ≤ site.1 ∨ site.1 + site.2.1 ≤ lo :=
    fun site hs => decide_eq_true_eq.mp (List.all_eq_true.mp hdisj site hs)
  unfold Layout.writes
  generalize layout.sites = sites at hw hb hd ⊢
  induction sites with
  | nil => trivial
  | cons site rest ih =>
      obtain ⟨off, width, key⟩ := site
      have hoff : (BitVec.ofNat 256 off).toNat = off :=
        ulit_toNat' _ (by have := hb _ List.mem_cons_self; simp only at this; omega)
      have hw0 : width = 32 := hw _ List.mem_cons_self
      refine ⟨?_, ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
        (fun s hs => hb s (List.mem_cons_of_mem _ hs))
        (fun s hs => hd s (List.mem_cons_of_mem _ hs))⟩
      rw [hoff]
      rcases hd _ List.mem_cons_self with h | h <;> simp only at h <;> omega

/-! ## Immutable words from Stele immutables

Generated runtime summaries quantify the patched words as a `String → U256` map.  `wordsOf`
supplies that map from a Stele immutables store, encoding each value with Stele's own `valueToWord`,
and `Layout.deployed` is the runtime a constructor deploys for a store: the template with every
layout site patched with its immutable's word.  `Layout.deployed` is contract-independent, so it
serves directly as the `runtimeCodeOf` of `contractRefinement.of_runtime`.
-/

/-- The word of each immutable in `imms` (zero for a missing or word-less value). -/
def wordsOf (imms : Store) : String → U256 :=
  fun k => ((imms.get? k).bind valueToWord).getD 0

/-- The runtime deployed for the immutables `imms`: the template, patched at every site. -/
def Layout.deployed (layout : Layout) (template : ByteArray) (imms : Store) : ByteArray :=
  layout.runtime template (wordsOf imms)

theorem wordsOf_of_get {imms : Store} {k : String} {v : Value} {w : U256}
    (h : imms.get? k = some v) (hw : valueToWord v = some w) : wordsOf imms k = w := by
  unfold wordsOf
  rw [h]
  simp [hw]

/-- The runtime only reads the words of the layout's keys. -/
theorem Layout.runtime_congr {layout : Layout} {template : ByteArray} {w₁ w₂ : String → U256}
    (h : ∀ site ∈ layout.sites, w₁ site.2.2 = w₂ site.2.2) :
    layout.runtime template w₁ = layout.runtime template w₂ := by
  unfold Layout.runtime
  apply List.foldl_ext
  intro code site hs
  unfold Layout.writeSite
  rw [h site hs]

theorem restrictImmutables_get?_foldl (imms : Store) (decls : List ImmutableDecl) (n : Ident) :
    ∀ acc : Store,
      (decls.foldl (fun acc d =>
        match imms.get? d.name with
        | some v => acc.insert d.name v
        | none => acc) acc).get? n =
        if n ∈ decls.map (·.name) then (imms.get? n).or (acc.get? n) else acc.get? n := by
  induction decls with
  | nil => intro acc; simp
  | cons d rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [Std.HashMap.get?_eq_getElem?] at *
      by_cases hd : d.name = n
      · subst hd
        cases himm : imms[d.name]? <;> simp
      · cases himm : imms[d.name]? <;> simp [Std.HashMap.getElem?_insert, hd, Ne.symm hd]

/-- A declared immutable keeps its value under `restrictImmutables`. -/
theorem restrictImmutables_get? {contract : ContractDecl} {imms : Store} {n : Ident}
    (h : n ∈ contract.immutables.map (·.name)) :
    (restrictImmutables contract imms).get? n = imms.get? n := by
  refine (restrictImmutables_get?_foldl imms contract.immutables n ∅).trans ?_
  rw [if_pos h]
  cases imms.get? n <;> simp [Std.HashMap.get?_eq_getElem?]

/-- When every layout key is a declared immutable, restricting the immutables does not change the
    deployed runtime. -/
theorem Layout.deployed_restrict {layout : Layout} {template : ByteArray}
    {contract : ContractDecl} {imms : Store}
    (hkeys : ∀ site ∈ layout.sites, site.2.2 ∈ contract.immutables.map (·.name)) :
    layout.deployed template (restrictImmutables contract imms) = layout.deployed template imms := by
  unfold Layout.deployed
  exact Layout.runtime_congr fun site hsite => by
    simp only [wordsOf, restrictImmutables_get? (hkeys site hsite)]

end Reasoning.Immutables
