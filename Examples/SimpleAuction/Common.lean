import Examples.SimpleAuction.Bytecode
import Examples.SimpleAuction.RuntimeBlocks_001
import Examples.SimpleAuction.RuntimeBlocks_002
import Examples.SimpleAuction.Selectors
import Examples.SimpleAuction.Spec
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Reach
import Reasoning.Solc
import Reasoning.Storage

/-!
# SimpleAuction — the dispatcher

solc lays out a binary-search dispatcher: after the free-pointer store and the size check, the
selector word is compared with `withdraw()`'s (`GT`, pc 24).  Smaller selectors go to the low arms
(pc 76: `bid`, `auctionEnd`, `beneficiary`), the others to the high arms (pc 29: `withdraw`,
`auctionEndTime`, `highestBidder`, `highestBid`); a missed arm list falls into `REVERT`.

The runs compose the generated block summaries of `RuntimeBlocks_001.lean`.  On the Stele side,
`dispatchMsg` is the first-match scan of the seven transitions.
-/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm.Logic (Holds)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Selector bytes -/

abbrev bidSel : ByteArray := ⟨#[0x19, 0x98, 0xae, 0xef]⟩
abbrev withdrawSel : ByteArray := ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩
abbrev auctionEndSel : ByteArray := ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩
abbrev beneficiarySel : ByteArray := ⟨#[0x38, 0xaf, 0x3e, 0xed]⟩
abbrev auctionEndTimeSel : ByteArray := ⟨#[0x4b, 0x44, 0x9c, 0xba]⟩
abbrev highestBidderSel : ByteArray := ⟨#[0x91, 0xf9, 0x01, 0x57]⟩
abbrev highestBidSel : ByteArray := ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩

/-- The first four bytes of call data are `sel`. -/
abbrev selIs (msg : Message fork) (sel : ByteArray) : Prop :=
  (sel == msg.data.extract 0 4) = true

/-- A matched selector puts its number in the selector word. -/
theorem selWord_of_match {msg : Message fork} {sel : ByteArray} (hsz : 4 ≤ msg.data.size)
    (hlen : sel.size = 4) (h : (sel == msg.data.extract 0 4) = true) :
    solcSelectorWord msg = BitVec.ofNat 256 (ByteOrder.ofBE sel.data.toList) := by
  have he := solcSelectorWord_equal msg hsz hlen
  rw [h] at he
  simp only [ite_true, equal] at he
  split at he
  · exact (by assumption : _ = _).symm
  · exact absurd he (by decide)

/-- A missed selector: its arm's `EQ` pushes 0. -/
theorem equal_selWord_of_miss {msg : Message fork} {sel : ByteArray} (hsz : 4 ≤ msg.data.size)
    (hlen : sel.size = 4) (h : (sel == msg.data.extract 0 4) = false) :
    equal (BitVec.ofNat 256 (ByteOrder.ofBE sel.data.toList)) (solcSelectorWord msg) = 0 := by
  rw [solcSelectorWord_equal msg hsz hlen, h]; rfl

theorem selIs_size {msg : Message fork} {sel : ByteArray} (hlen : sel.size = 4)
    (h : (sel == msg.data.extract 0 4) = true) : 4 ≤ msg.data.size := by
  have hs := byteArray_size_eq_of_beq h
  rw [hlen, ByteArray.size_extract] at hs
  omega

/-! ## Stele dispatch -/

theorem simpleAuctionDispatch_eq (cd : ByteArray) :
    dispatchMsg simpleAuctionContract cd =
      if bidSel == cd.extract 0 4 then some bidTransition
      else if withdrawSel == cd.extract 0 4 then some withdrawTransition
      else if auctionEndSel == cd.extract 0 4 then some auctionEndTransition
      else if beneficiarySel == cd.extract 0 4 then some beneficiaryGetter
      else if auctionEndTimeSel == cd.extract 0 4 then some auctionEndTimeGetter
      else if highestBidderSel == cd.extract 0 4 then some highestBidderGetter
      else if highestBidSel == cd.extract 0 4 then some highestBidGetter
      else none := by
  rw [dispatchMsg_eq_dispatchList simpleAuctionContract cd rfl rfl]
  simp only [simpleAuctionContract, dispatchList_cons, dispatchList_nil, selectorOf,
    simpleAuctionBidSelectorBytes, simpleAuctionWithdrawSelectorBytes,
    simpleAuctionAuctionEndSelectorBytes, simpleAuctionBeneficiarySelectorBytes,
    simpleAuctionAuctionEndTimeSelectorBytes, simpleAuctionHighestBidderSelectorBytes,
    simpleAuctionHighestBidSelectorBytes]

theorem simpleAuctionDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg simpleAuctionContract cd = none := by
  have hf : ∀ sel : ByteArray, sel.size = 4 → (sel == cd.extract 0 4) = false := by
    intro sel hs
    apply Bool.eq_false_iff.mpr
    intro hc
    have := byteArray_size_eq_of_beq hc
    rw [hs, ByteArray.size_extract] at this
    omega
  rw [simpleAuctionDispatch_eq, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl,
    hf _ rfl]
  rfl

/-! ## The bytecode runs of the dispatcher -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- Call data shorter than a selector: the size check reverts. -/
theorem simpleAuctionShortRevert (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  simpleAuction_block_110 hF (by rd_ov)
    (simpleAuction_block_0_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) (RD.initState hcode hg))

/-- A selector: past the size check, at the selector load (pc 13). -/
theorem simpleAuctionAtSelector (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 13 []
      solcFreePtrMem .empty state C :=
  ⟨_, simpleAuction_block_0_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize)
    (RD.initState hcode hg)⟩

/-- The selector word on the stack, on the low side of the split (pc 76). -/
theorem simpleAuctionAtLow (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hlow : greaterThan (1020253707 : U256) (solcSelectorWord msg) ≠ 0) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 76
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := simpleAuctionAtSelector hF (state := state) (substate := substate) hcode hg hsz
    hsize
  ⟨_, simpleAuction_block_13_taken hF (by rd_ov) hlow h⟩

/-- The selector word on the stack, on the high side of the split (pc 29). -/
theorem simpleAuctionAtHigh (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hhigh : greaterThan (1020253707 : U256) (solcSelectorWord msg) = 0) :
    ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) 29
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := simpleAuctionAtSelector hF (state := state) (substate := substate) hcode hg hsz
    hsize
  ⟨_, simpleAuction_block_13_fallthrough hF (by rd_ov) hhigh h⟩

end Runs

/-- The entry of a matched function: the arm's jump target, the selector word on the stack. -/
abbrev AtEntry (fork : Fork) (msg : Message fork) (state : TransactionState) (substate : Substate)
    (g pc : Nat) : Prop :=
  ∃ C, RD fork simpleAuctionBytecode msg g (startFrame msg state substate g) pc
    [solcSelectorWord msg] solcFreePtrMem .empty state C

section Reach

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

theorem simpleAuctionReachBid (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg bidSel) :
    AtEntry fork msg state substate g 114 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_76_taken hF (by rd_ov) (by rw [hw]; decide) h⟩

theorem simpleAuctionReachAuctionEnd (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg auctionEndSel) :
    AtEntry fork msg state substate g 124 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_88_taken hF (by rd_ov) (by rw [hw]; decide)
    (simpleAuction_block_76_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)⟩

theorem simpleAuctionReachBeneficiary (hcode : msg.code = simpleAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg beneficiarySel) :
    AtEntry fork msg state substate g 144 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz hsize
    (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_99_taken hF (by rd_ov) (by rw [hw]; decide)
    (simpleAuction_block_88_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (simpleAuction_block_76_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))⟩

theorem simpleAuctionReachWithdraw (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg withdrawSel) :
    AtEntry fork msg state substate g 203 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_29_taken hF (by rd_ov) (by rw [hw]; decide) h⟩

theorem simpleAuctionReachAuctionEndTime (hcode : msg.code = simpleAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg auctionEndTimeSel) :
    AtEntry fork msg state substate g 239 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_40_taken hF (by rd_ov) (by rw [hw]; decide)
    (simpleAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)⟩

theorem simpleAuctionReachHighestBidder (hcode : msg.code = simpleAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg highestBidderSel) :
    AtEntry fork msg state substate g 274 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_51_taken hF (by rd_ov) (by rw [hw]; decide)
    (simpleAuction_block_40_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (simpleAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))⟩

theorem simpleAuctionReachHighestBid (hcode : msg.code = simpleAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg highestBidSel) :
    AtEntry fork msg state substate g 305 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := simpleAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, simpleAuction_block_62_taken hF (by rd_ov) (by rw [hw]; decide)
    (simpleAuction_block_51_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (simpleAuction_block_40_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (simpleAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)))⟩

/-- No selector matches: whichever side of the split, every arm misses and the fallthrough
    reverts. -/
theorem simpleAuctionNoMatchRevert (hcode : msg.code = simpleAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (bidSel == msg.data.extract 0 4) = false)
    (h1 : (withdrawSel == msg.data.extract 0 4) = false)
    (h2 : (auctionEndSel == msg.data.extract 0 4) = false)
    (h3 : (beneficiarySel == msg.data.extract 0 4) = false)
    (h4 : (auctionEndTimeSel == msg.data.extract 0 4) = false)
    (h5 : (highestBidderSel == msg.data.extract 0 4) = false)
    (h6 : (highestBidSel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) := by
  have e0 := equal_selWord_of_miss hsz rfl h0
  have e1 := equal_selWord_of_miss hsz rfl h1
  have e2 := equal_selWord_of_miss hsz rfl h2
  have e3 := equal_selWord_of_miss hsz rfl h3
  have e4 := equal_selWord_of_miss hsz rfl h4
  have e5 := equal_selWord_of_miss hsz rfl h5
  have e6 := equal_selWord_of_miss hsz rfl h6
  by_cases hsplit : greaterThan (1020253707 : U256) (solcSelectorWord msg) = 0
  · obtain ⟨_, h⟩ := simpleAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
      hsize hsplit
    exact simpleAuction_block_73 hF (by rd_ov)
      (simpleAuction_block_62_fallthrough hF (by rd_ov) e6
        (simpleAuction_block_51_fallthrough hF (by rd_ov) e5
          (simpleAuction_block_40_fallthrough hF (by rd_ov) e4
            (simpleAuction_block_29_fallthrough hF (by rd_ov) e1 h))))
  · obtain ⟨_, h⟩ := simpleAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
      hsize hsplit
    exact simpleAuction_block_110 hF (by rd_ov)
      (simpleAuction_block_99_fallthrough hF (by rd_ov) e3
        (simpleAuction_block_88_fallthrough hF (by rd_ov) e2
          (simpleAuction_block_76_fallthrough hF (by rd_ov) e0 h)))

end Reach

/-! ## The getters' shared return routines

The address getters jump to solc's address encoder at pc 174 with the masked word, the `uint256`
getters to its word encoder at pc 260; both store the word at the free pointer (128) and return it
through pc 194. -/

/-- The free pointer survives MSTOREs away from it. -/
theorem freePtrHolds_writeWord {mem : ByteArray} (h : Holds mem 64 (wordBytes 128))
    (hmod : mem.size % 32 = 0) {a : U256} (w : U256) (ha : 96 ≤ a.toNat ∨ a.toNat + 32 ≤ 64) :
    Holds (writeWord mem a w) 64 (wordBytes 128) :=
  h.writeWord hmod w (by rw [size_wordBytes]; omega)

section Equiv

variable {Meter : Type}

/-- An `SSTORE` on a state that reads like a frame reads like the frame's slot-map store. -/
theorem frameStoreEquiv {X : TransactionState} {E : Evm fork Meter} (h : EVM.StateEquiv X E.state)
    (k v : U256) :
    EVM.StateEquiv (sstoreState X E.message.currentTarget (U256.toBeBytes k) v)
      (setOwnStorage E ((ownStorage E).store k v)).state :=
  (StateEquiv.sstoreState h _ _ v).trans
    (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv E k v))

/-- An `SLOAD` on a state that reads like a frame is the frame's slot-map load. -/
theorem frameLoadEquiv {X : TransactionState} {E : Evm fork Meter} (h : EVM.StateEquiv X E.state)
    (k : U256) :
    X.getStorage E.message.currentTarget (U256.toBeBytes k) = (ownStorage E).load k := by
  rw [storage_load_eq_solcSlotWord]; exact h.storage _ _

end Equiv

section Returns

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {st : TransactionState} {C : Nat}
include hF

/-- The word encoder at pc 260 returns its argument. -/
theorem simpleAuctionReturnWord {w : U256} {R : List U256} (hR : R.length ≤ 2)
    (h : RD fork simpleAuctionBytecode msg g e0 260 (w :: R) solcFreePtrMem .empty st C) :
    RDret fork msg e0 st (wordBytes w) :=
  simpleAuction_block_194 hF (by simp; omega) (solcReturnMem_holds64 w)
    (solcReturnMem_holds128 w) (by simp)
    (simpleAuction_block_260 hF (by simp; omega) solcFreePtrMem_holds64 h)

/-- The address encoder at pc 174 returns its argument, masked to 160 bits. -/
theorem simpleAuctionReturnAddress {w : U256} {R : List U256} (hR : R.length ≤ 2)
    (h : RD fork simpleAuctionBytecode msg g e0 174 (w :: R) solcFreePtrMem .empty st C) :
    RDret fork msg e0 st (wordBytes (bitwiseAnd w solcAddrMask)) := by
  have h194 := simpleAuction_block_174 hF (by simp; omega) solcFreePtrMem_holds64 h
  simp only [simpleAuction_block_174_memory, simpleAuction_block_174_stack, solcAddrMask_build'] at h194
  exact simpleAuction_block_194 hF (by simp; omega) (solcReturnMem_holds64 _)
    (solcReturnMem_holds128 _) (by simp) h194

end Returns

end SimpleAuction
