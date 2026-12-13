import Examples.StringStoreLite.Common

/-!
# StringStoreLite — shared bytecode runs

The runs every path shares, composed from the generated block summaries: the non-payable guard and
the selector arms (pc 0–63), solc's string-header decoder at pc 869 (it returns the length word to
its caller, or panics with `0x22` exactly when `solidityDecodeBytesLengthHeader` reverts), and the
`uint256` return encoder (pc 744 → 729 → 720 → 738 → 763, entered from the return sites 93, 123,
153).
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.StringStoreLite.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## The header decoder -/

/-- The length word solc's decoder computes from a header: `(h / 2) & 127` for a short (flag `0`)
    header, `h / 2` for a long one. -/
def hdrLen (h : U256) : U256 :=
  if bitwiseAnd h 1 = 0 then bitwiseAnd (div h 2) 127 else div h 2

/-- The decoder's validity word: zero exactly when the header is malformed. -/
def hdrValid (h : U256) : U256 := bitwiseAnd h 1 - lessThan (hdrLen h) 32

/-- Stele's header decoder is solc's, word for word. -/
theorem decodeHeader_eq (h : U256) :
    solidityDecodeBytesLengthHeader h =
      if hdrValid h = 0 then .revert else .ok (hdrLen h).toNat := by
  unfold solidityDecodeBytesLengthHeader hdrValid hdrLen
  simp only [div_two_eq, lessThan_eq_ite, bitwiseAnd]

theorem decodeHeader_ok {h : U256} {n : Nat} (hd : solidityDecodeBytesLengthHeader h = .ok n) :
    hdrValid h ≠ 0 ∧ BitVec.ofNat 256 n = hdrLen h := by
  rw [decodeHeader_eq] at hd
  split at hd
  · cases hd
  · cases hd; exact ⟨by assumption, u256_ofNat_toNat _⟩

theorem decodeHeader_revert {h : U256} (hd : solidityDecodeBytesLengthHeader h = .revert) :
    hdrValid h = 0 := by
  rw [decodeHeader_eq] at hd
  split at hd
  · assumption
  · cases hd

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {mem rdata : ByteArray} {st : TransactionState}
include hF

/-- The decoder at pc 869 on header `h`, called with return address `ret`, before its validity
    check (pc 892): the flag and the length word on the stack. -/
theorem lenRoutineAt892 {h ret : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 869 (h :: ret :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 892
      (bitwiseAnd h 1 :: hdrLen h :: h :: ret :: R) mem rdata st C' := by
  by_cases hf : bitwiseAnd h 1 = 0
  · have r := ssl_block_886 hF (by simp; omega) (ssl_block_869_fallthrough hF (by simp; omega) hf hrd)
    rw [show hdrLen h = bitwiseAnd (div h 2) 127 from ite_eq_left hf]
    exact ⟨_, r⟩
  · have r := ssl_block_869_taken hF (by simp; omega) hf hrd
    rw [show hdrLen h = div h 2 from ite_eq_right hf]
    exact ⟨_, r⟩

/-- The decoder returns the length to its caller on a well-formed header. -/
theorem lenRoutine_ok {h ret : U256} {R : List U256} {C n : Nat} (hR : R.length + 16 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) ret.toNat = true)
    (hd : solidityDecodeBytesLengthHeader h = .ok n)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 869 (h :: ret :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 ret.toNat (BitVec.ofNat 256 n :: R) mem rdata
      st C' := by
  obtain ⟨hv, hn⟩ := decodeHeader_ok hd
  obtain ⟨_, r⟩ := lenRoutineAt892 hF hR hrd
  have r911 := ssl_block_892_taken hF (by simp; omega) hv r
  rw [hn]
  exact ⟨_, ssl_block_911 hF hvalid r911⟩

/-- The decoder panics (`0x22`) on a malformed header. -/
theorem lenRoutine_rev {h ret : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hd : solidityDecodeBytesLengthHeader h = .revert)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 869 (h :: ret :: R) mem rdata st C) :
    RDrev fork msg e0 := by
  obtain ⟨_, r⟩ := lenRoutineAt892 hF hR hrd
  have r903 := ssl_block_892_fallthrough hF (by simp; omega) (decodeHeader_revert hd) r
  exact ssl_block_824 hF (by simp; omega) (ssl_block_903 hF (by simp; omega) r903)

/-- The return encoder (pc 744 → 763): stores `v` at the free pointer `fp` and jumps to `ret` with
    the end of the encoding on the stack. -/
theorem retEncoder {fp v ret : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hvalid : isValidJumpDest (validJumpDestinations stringStoreLiteBytecode) ret.toNat = true)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 744 (fp :: v :: ret :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 ret.toNat ((fp + 32) :: R) (writeWord mem fp v)
      rdata st C' := by
  have r729 := ssl_block_744 hF (by simp; omega) hrd
  have r720 := ssl_block_729 hF (by simp; omega) r729
  have r738 := ssl_block_720 hF (by simp; omega) (by jump_dest) r720
  have r763 := ssl_block_738 hF (by simp; omega) (by jump_dest) r738
  have r := ssl_block_763 hF hvalid r763
  have e : fp + (0 : U256) = fp := by simp
  simp only [ssl_block_763_stack, ssl_block_738_memory, e] at r
  exact ⟨_, r⟩

/-- Memory the return encoder can use: word-aligned, the free pointer `fp` (at or past `0x60`)
    stored at `0x40`. -/
structure RetMem (mem : ByteArray) (fp : U256) : Prop where
  mod : mem.size % 32 = 0
  holds64 : Holds mem 64 (wordBytes fp)
  lo : 96 ≤ fp.toNat
  hi : fp.toNat + 32 < 2 ^ 256

omit hF in
theorem RetMem.out {mem : ByteArray} {fp : U256} (h : RetMem mem fp) (v : U256) :
    Holds (writeWord mem fp v) 64 (wordBytes fp) ∧ Holds (writeWord mem fp v) fp.toNat (wordBytes v)
      ∧ ((fp + 32) - fp).toNat = (wordBytes v).size := by
  refine ⟨h.holds64.writeWord h.mod v (by simp [size_wordBytes]; have := h.lo; omega),
    holds_writeWord h.mod fp v, ?_⟩
  rw [size_wordBytes, BitVec.add_comm, BitVec.add_sub_cancel]; rfl

/-- `currentLength()`'s return site (pc 123): returns the word `v`. -/
theorem ret123 {fp v : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hm : RetMem mem fp)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 123 (v :: R) mem rdata st C) :
    RDret fork msg e0 st (wordBytes v) := by
  obtain ⟨_, r⟩ := retEncoder hF (by simp; omega) (by jump_dest)
    (ssl_block_123 hF (by simp; omega) hm.holds64 hrd)
  obtain ⟨h64, hv, hsz⟩ := hm.out v
  exact ssl_block_136 hF (by simp; omega) h64 hv hsz.symm r

/-- `clearCurrent()`'s return site (pc 153). -/
theorem ret153 {fp v : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hm : RetMem mem fp)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 153 (v :: R) mem rdata st C) :
    RDret fork msg e0 st (wordBytes v) := by
  obtain ⟨_, r⟩ := retEncoder hF (by simp; omega) (by jump_dest)
    (ssl_block_153 hF (by simp; omega) hm.holds64 hrd)
  obtain ⟨h64, hv, hsz⟩ := hm.out v
  exact ssl_block_166 hF (by simp; omega) h64 hv hsz.symm r

/-- `set(string)`'s return site (pc 93). -/
theorem ret93 {fp v : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hm : RetMem mem fp)
    (hrd : RD fork stringStoreLiteBytecode msg g e0 93 (v :: R) mem rdata st C) :
    RDret fork msg e0 st (wordBytes v) := by
  obtain ⟨_, r⟩ := retEncoder hF (by simp; omega) (by jump_dest)
    (ssl_block_93 hF (by simp; omega) hm.holds64 hrd)
  obtain ⟨h64, hv, hsz⟩ := hm.out v
  exact ssl_block_106 hF (by simp; omega) h64 hv hsz.symm r

/-! ## The dispatcher -/

variable {state : TransactionState} {substate : Substate}

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem sslX_callvalue_ne (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  ssl_block_12 hF (by simp)
    (ssl_block_0_fallthrough hF (by simp) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: past the guard, at the size check. -/
theorem sslGuard (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 15 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, ssl_block_0_taken hF (by simp) (by rw [hwv, isZero_zero]; decide) (RD.initState hcode hg)⟩

/-- Call data shorter than a selector: the size check reverts. -/
theorem sslX_short (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := sslGuard hF (state := state) (substate := substate) hcode hg hwv
  ssl_block_63 hF (by simp) (ssl_block_15_taken hF (by simp) (lt_four_ne_zero_of_lt hsz) h)

/-- Past the size check, at the selector load (pc 25). -/
theorem sslAtSelector (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 25 []
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := sslGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, ssl_block_15_fallthrough hF (by simp) (lt_four_eq_zero_of_ge hsz hsize) h⟩

omit hF in
theorem sslSelector (msg : Message fork) (hsz : 4 ≤ msg.data.size) (i : Nat) (w : U256)
    (hw : w = BitVec.ofNat 256 (ByteOrder.ofBE (stringStoreLiteSelBytes i).data.toList))
    (hsel : (stringStoreLiteSelBytes i).size = 4) :
    equal w (solcSelectorWord msg) =
      if (stringStoreLiteSelBytes i == msg.data.extract 0 4) then 1 else 0 := by
  subst hw; exact solcSelectorWord_equal msg hsz (sel := stringStoreLiteSelBytes i) hsel

omit hF in
theorem sslSel_set (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (1322485854 : U256) (solcSelectorWord msg) =
      if (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) then 1 else 0 :=
  sslSelector msg hsz 0 _ (by decide) rfl

omit hF in
theorem sslSel_clearCurrent (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (2799673954 : U256) (solcSelectorWord msg) =
      if (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) then 1 else 0 :=
  sslSelector msg hsz 1 _ (by decide) rfl

omit hF in
theorem sslSel_currentLength (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (2748538678 : U256) (solcSelectorWord msg) =
      if (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) then 1 else 0 :=
  sslSelector msg hsz 2 _ (by decide) rfl

omit hF in
theorem sel_ne_of_beq {b : Bool} (h : b = true) : (if b then (1 : U256) else 0) ≠ 0 := by
  subst h; decide

omit hF in
theorem sel_eq_of_beq {b : Bool} (h : b = false) : (if b then (1 : U256) else 0) = 0 := by
  subst h; rfl

/-- A selector matching none of the three: the dispatcher falls through to its revert. -/
theorem sslX_nomatch (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hnm : ∀ i, i < 3 → (stringStoreLiteSelBytes i == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := sslAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  have r41 := ssl_block_25_fallthrough hF (by simp)
    ((sslSel_set msg hsz).trans (sel_eq_of_beq (hnm 0 (by omega)))) h
  have r52 := ssl_block_41_fallthrough hF (by simp)
    ((sslSel_currentLength msg hsz).trans (sel_eq_of_beq (hnm 2 (by omega)))) r41
  have r63 := ssl_block_52_fallthrough hF (by simp)
    ((sslSel_clearCurrent msg hsz).trans (sel_eq_of_beq (hnm 1 (by omega)))) r52
  exact ssl_block_63 hF (by simp) r63

/-- `set(string)` selected: at the arm's body (pc 67). -/
theorem sslX_dispSet (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hm : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = true) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 67
      [solcSelectorWord msg] solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := sslAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, ssl_block_25_taken hF (by simp)
    (ne_of_eq_of_ne (sslSel_set msg hsz) (sel_ne_of_beq hm)) h⟩

/-- `currentLength()` selected: at the arm's body (pc 115). -/
theorem sslX_dispCurrentLength (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = true) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 115
      [solcSelectorWord msg] solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := sslAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  have r41 := ssl_block_25_fallthrough hF (by simp) ((sslSel_set msg hsz).trans (sel_eq_of_beq h0)) h
  exact ⟨_, ssl_block_41_taken hF (by simp)
    (ne_of_eq_of_ne (sslSel_currentLength msg hsz) (sel_ne_of_beq hm)) r41⟩

/-- `clearCurrent()` selected: at the arm's body (pc 145). -/
theorem sslX_dispClearCurrent (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) = true) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 145
      [solcSelectorWord msg] solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := sslAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  have r41 := ssl_block_25_fallthrough hF (by simp) ((sslSel_set msg hsz).trans (sel_eq_of_beq h0)) h
  have r52 := ssl_block_41_fallthrough hF (by simp)
    ((sslSel_currentLength msg hsz).trans (sel_eq_of_beq h2)) r41
  exact ⟨_, ssl_block_52_taken hF (by simp)
    (ne_of_eq_of_ne (sslSel_clearCurrent msg hsz) (sel_ne_of_beq hm)) r52⟩

/-! ## `currentLength()` -/

omit hF in
theorem solcFreePtrMem_retMem : RetMem solcFreePtrMem 128 :=
  ⟨solcFreePtrMem_mod, solcFreePtrMem_holds64, by decide, by decide⟩

/-- `currentLength()`: decodes the header of slot 0 and returns its length. -/
theorem sslX_currentLength_ok (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = true) {n : Nat}
    (hd : solidityDecodeBytesLengthHeader (solcSlotWord state msg 0) = .ok n) :
    RDret fork msg (startFrame msg state substate g) state (wordBytes (BitVec.ofNat 256 n)) := by
  obtain ⟨_, h⟩ := sslX_dispCurrentLength hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize h0 hm
  obtain ⟨_, -, r869⟩ := ssl_block_273 hF (by simp) (ssl_block_115 hF (by simp) h)
  obtain ⟨_, r286⟩ := lenRoutine_ok hF (by simp) (by jump_dest) hd r869
  exact ret123 hF (by simp) solcFreePtrMem_retMem (ssl_block_286 hF (by jump_dest) r286)

/-- `currentLength()` on a malformed header: the decoder panics. -/
theorem sslX_currentLength_rev (hcode : msg.code = stringStoreLiteBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = true)
    (hd : solidityDecodeBytesLengthHeader (solcSlotWord state msg 0) = .revert) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := sslX_dispCurrentLength hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize h0 hm
  obtain ⟨_, -, r869⟩ := ssl_block_273 hF (by simp) (ssl_block_115 hF (by simp) h)
  exact lenRoutine_rev hF (by simp) hd r869

end Runs

end StringStoreLite
