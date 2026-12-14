import Examples.Ballot.RuntimeBlocks_001
import Examples.Ballot.RuntimeBlocks_002
import Examples.Ballot.RuntimeBlocks_003
import Examples.Ballot.Spec
import Examples.Ballot.Selectors
import Examples.Ballot.Lemmas
import Reasoning.ABI
import Reasoning.ABIViews
import Reasoning.Dispatch
import Reasoning.Solc
import Reasoning.SolcRoutines
import Reasoning.SteleBody
import Reasoning.Storage
import Reasoning.Memory

/-!
# Ballot — the dispatcher and the shared routines of the runtime bytecode

solc emits each ABI decoder, the checked addition, the panics and the `Error(string)` tail once and
jumps to them from every function.  The lemmas here compose the generated block summaries of
`RuntimeBlocks_00*.lean` through each routine, so the function files chain one lemma per routine.

The dispatcher is a binary search: block 25 compares the selector word with the pivot
`0x609ff1bd`; a smaller selector jumps to the low arms at 88 (`vote`, `proposals`, `chairperson`,
`delegate`), a larger or equal one falls into the high arms at 41 (`winningProposal`,
`giveRightToVote`, `voters`, `winnerName`).  Each half ends in a `REVERT` (133, 85).
-/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Examples.Ballot.RuntimeBlocks
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Memory

Between routines solc's memory is word-aligned and holds the free pointer `0x80` at `0x40`
(`MemOk`).  The hash scratch words (`0x00`, `0x20`) and the heap (from `0x80`) are written; the
free pointer is not. -/

/-- solc's memory discipline: word-aligned, the free pointer `0x80` at `0x40`. -/
def MemOk (mem : ByteArray) : Prop :=
  mem.size % 32 = 0 ∧ Holds mem 64 (wordBytes 128)

theorem memOk_solcFreePtrMem : MemOk solcFreePtrMem :=
  ⟨solcFreePtrMem_mod, solcFreePtrMem_holds64⟩

theorem MemOk.writeWord {mem : ByteArray} (h : MemOk mem) {a : U256} (w : U256)
    (ha : a.toNat + 32 ≤ 64 ∨ 96 ≤ a.toNat) : MemOk (Reasoning.Theory.writeWord mem a w) :=
  ⟨size_writeWord_mod h.1 a w, h.2.writeWord h.1 w (by rw [size_wordBytes]; omega)⟩

/-- Discharge `MemOk` of a stack of word writes at scratch or heap addresses. -/
macro "mem_ok" : tactic =>
  `(tactic| (repeat' (first | with_reducible exact memOk_solcFreePtrMem |
      with_reducible assumption | refine MemOk.writeWord ?_ _ (by decide))))

/-- Writing both hash words keeps `MemOk`. -/
theorem MemOk.hash {mem : ByteArray} (h : MemOk mem) (k s : U256) :
    MemOk (Reasoning.Theory.writeWord (Reasoning.Theory.writeWord mem 0 k) 32 s) :=
  (h.writeWord (a := 0) k (by decide)).writeWord (a := 32) s (by decide)

/-- The two hash words `key ++ slot`, written key first at `0x00` and `0x20`. -/
theorem hashHolds {mem : ByteArray} (hm : MemOk mem) (k s : U256) :
    Holds (writeWord (writeWord mem 0 k) 32 s) 0 (wordBytes k ++ wordBytes s) :=
  holds_writeWord_key_slot hm.1

theorem hashSize (k s : U256) : (wordBytes k ++ wordBytes s).size = 64 := by
  rw [ByteArray.size_append, size_wordBytes, size_wordBytes]

/-! ## Address words -/

/-- A canonical address word masked by the bytecode is itself. -/
theorem maskL {w : U256} (hw : w.toNat < 2 ^ 160) :
    bitwiseAnd (bitwiseShl (160 : U256) (1 : U256) - (1 : U256)) w = w := by
  rw [solcAddrMask_build', solcAddrMask_clean_left hw]

theorem maskR {w : U256} (hw : w.toNat < 2 ^ 160) :
    bitwiseAnd w (bitwiseShl (160 : U256) (1 : U256) - (1 : U256)) = w := by
  rw [solcAddrMask_build', solcAddrMask_clean hw]

/-- A canonical word read as an address converts back to the word. -/
theorem addrWord {w : U256} (hw : w.toNat < 2 ^ 160) : (toAddressMasked w).toU256 = w :=
  toU256_toAddressMasked_of_canonical hw

/-! ## Selectors and the Stele dispatch -/

abbrev voteSel : ByteArray := ⟨#[0x01, 0x21, 0xb9, 0x3f]⟩
abbrev proposalsSel : ByteArray := ⟨#[0x01, 0x3c, 0xf0, 0x8b]⟩
abbrev chairpersonSel : ByteArray := ⟨#[0x2e, 0x41, 0x76, 0xcf]⟩
abbrev delegateSel : ByteArray := ⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩
abbrev winningProposalSel : ByteArray := ⟨#[0x60, 0x9f, 0xf1, 0xbd]⟩
abbrev giveRightToVoteSel : ByteArray := ⟨#[0x9e, 0x7b, 0x8d, 0x61]⟩
abbrev votersSel : ByteArray := ⟨#[0xa3, 0xec, 0x13, 0x8d]⟩
abbrev winnerNameSel : ByteArray := ⟨#[0xe2, 0xba, 0x53, 0xf0]⟩


theorem ballotDispatch_eq (cd : ByteArray) :
    dispatchMsg ballotContract cd =
      if voteSel == cd.extract 0 4 then some voteTransition
      else if proposalsSel == cd.extract 0 4 then some proposalsGetter
      else if chairpersonSel == cd.extract 0 4 then some chairpersonGetter
      else if delegateSel == cd.extract 0 4 then some delegateTransition
      else if winningProposalSel == cd.extract 0 4 then some winningProposalTransition
      else if giveRightToVoteSel == cd.extract 0 4 then some giveRightToVoteTransition
      else if votersSel == cd.extract 0 4 then some votersGetter
      else if winnerNameSel == cd.extract 0 4 then some winnerNameTransition
      else none := by
  rw [dispatchMsg_eq_dispatchList ballotContract cd rfl rfl]
  simp only [ballotContract, dispatchList_cons, dispatchList_nil, selectorOf,
    ballotVoteSelectorBytes, ballotProposalsSelectorBytes, ballotChairpersonSelectorBytes,
    ballotDelegateSelectorBytes, ballotWinningProposalSelectorBytes,
    ballotGiveRightToVoteSelectorBytes, ballotVotersSelectorBytes, ballotWinnerNameSelectorBytes]

theorem ballotDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg ballotContract cd = none := by
  have hf : ∀ sel : ByteArray, sel.size = 4 → (sel == cd.extract 0 4) = false := by
    intro sel hs
    apply Bool.eq_false_iff.mpr
    intro hc
    have := byteArray_size_eq_of_beq hc
    rw [hs, ByteArray.size_extract] at this
    omega
  rw [ballotDispatch_eq, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl,
    hf _ rfl]
  rfl

theorem ballotDispatch_none_nomatch {cd : ByteArray}
    (h0 : (voteSel == cd.extract 0 4) = false) (h1 : (proposalsSel == cd.extract 0 4) = false)
    (h2 : (chairpersonSel == cd.extract 0 4) = false)
    (h3 : (delegateSel == cd.extract 0 4) = false)
    (h4 : (winningProposalSel == cd.extract 0 4) = false)
    (h5 : (giveRightToVoteSel == cd.extract 0 4) = false)
    (h6 : (votersSel == cd.extract 0 4) = false)
    (h7 : (winnerNameSel == cd.extract 0 4) = false) :
    dispatchMsg ballotContract cd = none := by
  rw [ballotDispatch_eq, h0, h1, h2, h3, h4, h5, h6, h7]; rfl

/-- Every transition opens with the non-payable guard. -/
theorem ballotBodyReverts_nonPayable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (t : TransitionDecl) (ht : t ∈ ballotContract.transitions)
    (evm : Evm fork Meter) (locals : Store) (hwv : evm.message.value ≠ 0) :
    ExecTransitionBody fork ballotConfig ballotContract evm locals t.body .reverted imms := by
  simp only [ballotContract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact bodyReverts_nonPayable hwv

/-! ## The bytecode dispatcher -/

/-- The entry of a matched function: the arm's jump target, the selector word on the stack. -/
abbrev AtEntry (fork : Fork) (msg : Message fork) (state : TransactionState) (substate : Substate)
    (g pc : Nat) : Prop :=
  ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) pc
    [solcSelectorWord msg] solcFreePtrMem .empty state C

section Dispatcher

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue ≠ 0`: the guard reverts. -/
theorem ballotCallvalueRevert (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  ballot_block_12 hF (by rd_ov)
    (ballot_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: past the guard, at the size check (pc 15). -/
theorem ballotGuard (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 15 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, ballot_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState hcode hg)⟩

/-- Call data shorter than a selector: the size check reverts. -/
theorem ballotShortRevert (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotGuard hF (state := state) (substate := substate) hcode hg hwv
  ballot_block_133 hF (by rd_ov) (ballot_block_15_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

/-- A selector: past the size check, at the pivot comparison (pc 25). -/
theorem ballotAtSelector (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 25 [] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := ballotGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, ballot_block_15_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

/-- A low-half selector: at the low arms (pc 88). -/
theorem ballotAtLow (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hp : greaterThan (1621094845 : U256) (solcSelectorWord msg) ≠ 0) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 88
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := ballotAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  ⟨_, ballot_block_25_taken hF (by rd_ov) hp h⟩

/-- A high-half selector: at the high arms (pc 41). -/
theorem ballotAtHigh (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hp : greaterThan (1621094845 : U256) (solcSelectorWord msg) = 0) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 41
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := ballotAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  ⟨_, ballot_block_25_fallthrough hF (by rd_ov) hp h⟩

theorem ballotReachVote (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg voteSel) :
    AtEntry fork msg state substate g 137 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtLow hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_88_taken hF (by rd_ov) (by rw [hw]; decide) h⟩

theorem ballotReachProposals (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg proposalsSel) :
    AtEntry fork msg state substate g 158 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtLow hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_100_taken hF (by rd_ov) (by rw [hw]; decide)
    (ballot_block_88_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)⟩

theorem ballotReachChairperson (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg chairpersonSel) :
    AtEntry fork msg state substate g 203 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtLow hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_111_taken hF (by rd_ov) (by rw [hw]; decide)
    (ballot_block_100_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (ballot_block_88_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))⟩

theorem ballotReachDelegate (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg delegateSel) :
    AtEntry fork msg state substate g 245 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtLow hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_122_taken hF (by rd_ov) (by rw [hw]; decide)
    (ballot_block_111_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (ballot_block_100_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (ballot_block_88_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)))⟩

theorem ballotReachWinningProposal (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256)
    (hsel : selIs msg winningProposalSel) :
    AtEntry fork msg state substate g 264 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtHigh hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_41_taken hF (by rd_ov) (by rw [hw]; decide) h⟩

theorem ballotReachGiveRightToVote (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256)
    (hsel : selIs msg giveRightToVoteSel) :
    AtEntry fork msg state substate g 286 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtHigh hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_52_taken hF (by rd_ov) (by rw [hw]; decide)
    (ballot_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)⟩

theorem ballotReachVoters (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg votersSel) :
    AtEntry fork msg state substate g 305 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtHigh hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_63_taken hF (by rd_ov) (by rw [hw]; decide)
    (ballot_block_52_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (ballot_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))⟩

theorem ballotReachWinnerName (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg winnerNameSel) :
    AtEntry fork msg state substate g 417 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := ballotAtHigh hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, ballot_block_74_taken hF (by rd_ov) (by rw [hw]; decide)
    (ballot_block_63_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (ballot_block_52_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (ballot_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)))⟩

/-- No selector matches: every arm of the half the pivot picks misses, and its tail reverts. -/
theorem ballotNoMatchRevert (hcode : msg.code = ballotBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (voteSel == msg.data.extract 0 4) = false)
    (h1 : (proposalsSel == msg.data.extract 0 4) = false)
    (h2 : (chairpersonSel == msg.data.extract 0 4) = false)
    (h3 : (delegateSel == msg.data.extract 0 4) = false)
    (h4 : (winningProposalSel == msg.data.extract 0 4) = false)
    (h5 : (giveRightToVoteSel == msg.data.extract 0 4) = false)
    (h6 : (votersSel == msg.data.extract 0 4) = false)
    (h7 : (winnerNameSel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) := by
  by_cases hp : greaterThan (1621094845 : U256) (solcSelectorWord msg) = 0
  · obtain ⟨_, h⟩ := ballotAtHigh hF (state := state) (substate := substate) hcode hg hwv hsz
      hsize hp
    exact ballot_block_85 hF (by rd_ov)
      (ballot_block_74_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h7)
        (ballot_block_63_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h6)
          (ballot_block_52_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h5)
            (ballot_block_41_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h4) h))))
  · obtain ⟨_, h⟩ := ballotAtLow hF (state := state) (substate := substate) hcode hg hwv hsz
      hsize hp
    exact ballot_block_133 hF (by rd_ov)
      (ballot_block_122_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h3)
        (ballot_block_111_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h2)
          (ballot_block_100_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h1)
            (ballot_block_88_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h0) h))))

end Dispatcher

/-! ## ABI decoding of one word

Both decoders are entered with `[4, size, ret]` on the stack and return the word to `ret`. -/

/-- The decoder's length check passes when the call data holds a word after the selector. -/
theorem lenCheckOk (msg : Message fork) (hlen : 36 ≤ msg.data.size)
    (hhi : msg.data.size < 2 ^ 255 + 4) (hsz : msg.data.size < 2 ^ 256) :
    isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) ≠ 0 := by
  have h := solcCalldataStaticLenCheckOk (words := 1) hlen hhi hsz
  simp only [sub_eq_sub] at h
  rw [show (32 : U256) = BitVec.ofNat 256 (32 * 1) from rfl, h, isZero_zero]; decide

/-- The decoder's length check fails on short call data. -/
theorem lenCheckShort (msg : Message fork) (hhead : 4 ≤ msg.data.size)
    (hshort : msg.data.size < 36) (hsz : msg.data.size < 2 ^ 256) :
    isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) = 0 := by
  have h := solcCalldataStaticLenCheckShort (words := 1) hhead hshort hsz (by decide)
  simp only [sub_eq_sub] at h
  rw [show (32 : U256) = BitVec.ofNat 256 (32 * 1) from rfl, h]; decide

/-- The decoder's length check fails on call data longer than `2^255 + 4` bytes. -/
theorem lenCheckHuge (msg : Message fork) (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsz : msg.data.size < 2 ^ 256) :
    isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) = 0 := by
  have h := solcCalldataStaticLenCheckHuge (words := 1) hbig hsz (by decide)
  simp only [sub_eq_sub] at h
  rw [show (32 : U256) = BitVec.ofNat 256 (32 * 1) from rfl, h]; decide

section Routines

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {mem rdata : ByteArray} {st : TransactionState} {C : Nat}
include hF

/-- The `uint256` decoder (pc 1747) returns the word to `ret`. -/
theorem decUintOk {ret : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1747 (4 :: BitVec.ofNat 256 msg.data.size :: ret :: R)
      mem rdata st C)
    (hlen : isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) ≠ 0)
    (hret : isValidJumpDest (validJumpDestinations ballotBytecode) ret.toNat = true)
    (hov : R.length + 8 ≤ 1024) :
    ∃ C', RD fork ballotBytecode msg g e0 ret.toNat (calldataWord msg.data 4 :: R) mem rdata st
      C' := by
  have h1 := ballot_block_1763 hF hret (ballot_block_1747_taken hF (by rd_ov) hlen h)
  simp only [ballot_block_1763_stack, show (4 : U256).toNat = 4 from rfl] at h1
  exact ⟨_, h1⟩

theorem decUintShort {ret : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1747 (4 :: BitVec.ofNat 256 msg.data.size :: ret :: R)
      mem rdata st C)
    (hlen : isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) = 0)
    (hov : R.length + 8 ≤ 1024) :
    RDrev fork msg e0 :=
  ballot_block_1760 hF (by rd_ov) (ballot_block_1747_fallthrough hF (by rd_ov) hlen h)

/-- The `address` decoder (pc 1770) on a canonical word returns the word to `ret`. -/
theorem decAddrOk {ret : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1770 (4 :: BitVec.ofNat 256 msg.data.size :: ret :: R)
      mem rdata st C)
    (hlen : isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) ≠ 0)
    (hcanon : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations ballotBytecode) ret.toNat = true)
    (hov : R.length + 8 ≤ 1024) :
    ∃ C', RD fork ballotBytecode msg g e0 ret.toNat (calldataWord msg.data 4 :: R) mem rdata st
      C' := by
  have h1 := ballot_block_1770_taken hF (by rd_ov) hlen h
  have hc : equal (loadWord msg.data (4 : U256).toNat 32)
      (bitwiseAnd (loadWord msg.data (4 : U256).toNat 32)
        (bitwiseShl (160 : U256) (1 : U256) - (1 : U256))) ≠ 0 := by
    rw [show (4 : U256).toNat = 4 from rfl, solcAddrMask_build', solcAddrCanon_eq hcanon]
    decide
  have h2 := ballot_block_1808 hF hret (ballot_block_1786_taken hF (by rd_ov) hc h1)
  exact ⟨_, h2⟩

theorem decAddrShort {ret : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1770 (4 :: BitVec.ofNat 256 msg.data.size :: ret :: R)
      mem rdata st C)
    (hlen : isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) = 0)
    (hov : R.length + 8 ≤ 1024) :
    RDrev fork msg e0 :=
  ballot_block_1783 hF (by rd_ov) (ballot_block_1770_fallthrough hF (by rd_ov) hlen h)

theorem decAddrNoncanon {ret : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1770 (4 :: BitVec.ofNat 256 msg.data.size :: ret :: R)
      mem rdata st C)
    (hlen : isZero (signedLessThan (BitVec.ofNat 256 msg.data.size - 4) 32) ≠ 0)
    (hnc : ¬ (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hov : R.length + 8 ≤ 1024) :
    RDrev fork msg e0 := by
  have hc : equal (loadWord msg.data (4 : U256).toNat 32)
      (bitwiseAnd (loadWord msg.data (4 : U256).toNat 32)
        (bitwiseShl (160 : U256) (1 : U256) - (1 : U256))) = 0 := by
    rw [show (4 : U256).toNat = 4 from rfl, solcAddrMask_build']
    exact uInt256_eq_zero_of_ne fun h1 => hnc (solcAddrCanonical_of_clean h1)
  exact ballot_block_1805 hF (by rd_ov)
    (ballot_block_1786_fallthrough hF (by rd_ov) hc (ballot_block_1770_taken hF (by rd_ov) hlen h))

/-! ## Checked addition (pc 1835) -/

/-- Checked `b + a` without overflow returns the sum to `ret`. -/
theorem checkedAdd {a b ret : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1835 (a :: b :: ret :: R) mem rdata st C)
    (hfit : b.toNat + a.toNat < 2 ^ 256)
    (hret : isValidJumpDest (validJumpDestinations ballotBytecode) ret.toNat = true)
    (hov : R.length + 8 ≤ 1024) :
    ∃ C', RD fork ballotBytecode msg g e0 ret.toNat ((b + a) :: R) mem rdata st C' := by
  have hc : isZero (greaterThan a (b + a)) ≠ 0 := by
    rw [ugt_zero (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]; omega), isZero_zero]; decide
  exact ⟨_, ballot_block_1866 hF hret (ballot_block_1835_taken hF (by rd_ov) hc h)⟩

/-- Checked `b + a` with overflow panics. -/
theorem checkedAddRevert {a b : U256} {R : List U256}
    (h : RD fork ballotBytecode msg g e0 1835 (a :: b :: R) mem rdata st C)
    (hover : 2 ^ 256 ≤ b.toNat + a.toNat) (hov : R.length + 8 ≤ 1024) :
    RDrev fork msg e0 := by
  have hc : isZero (greaterThan a (b + a)) = 0 := by
    have hlt := lt_add_self_of_overflow (a := a) (b := b) (by omega)
    rw [BitVec.add_comm a b] at hlt
    have : greaterThan a (b + a) = 1 := by
      unfold lessThan at hlt; unfold greaterThan; split at hlt <;> simp_all
    rw [this]; decide
  exact ballot_block_1847 hF (by rd_ov) (ballot_block_1835_fallthrough hF (by rd_ov) hc h)

/-! ## Reverts and returns -/

/-- The `Error(string)` tail (pc 507) reverts. -/
theorem errRevert {x : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork ballotBytecode msg g e0 507 (x :: R) mem rdata st C) (hov : R.length + 8 ≤ 1024) :
    RDrev fork msg e0 :=
  ballot_block_507 hF (by rd_ov) hm.2 h

/-- A one-word return through 272 → 194 (`winningProposal`, `winnerName`). -/
theorem return272 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork ballotBytecode msg g e0 272 (v :: R) mem rdata st C) (hov : R.length + 8 ≤ 1024) :
    RDret fork msg e0 st (wordBytes v) :=
  ballot_block_194 hF (by rd_ov) (hm.writeWord (a := 128) v (by decide)).2
    (holds_writeWord hm.1 128 v) (by rw [size_wordBytes]; rfl)
    (ballot_block_272 hF (by rd_ov) hm.2 h)

end Routines

/-- A transition without return values returns empty output. -/
theorem voidReturnEquiv : returnEquiv .empty none [] :=
  .fallthrough rfl rfl (by simp [encodeReturnValues?, encodeABIValues?, abiTupleHeadSize?,
    encodeABIValuesFrom?])

end Ballot
