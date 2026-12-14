import Examples.BlindAuction.Bytecode
import Examples.BlindAuction.RuntimeBlocks_001
import Examples.BlindAuction.Selectors
import Examples.BlindAuction.Spec
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Reach
import Reasoning.Solc
import Reasoning.Storage

/-!
# BlindAuction — the dispatcher

solc lays out a binary-search dispatcher with no call-value guard in front (`bid` is payable; the
other functions check the call value at their entries).  After the free-pointer store and the
size check, the selector word is compared with `biddingEnd()`'s (`GT`, pc 24).  Smaller selectors
go to the low arms (pc 98: `bids`, `ended`, `auctionEnd`, `beneficiary`, `withdraw`), the others
to the high arms (pc 29: `biddingEnd`, `reveal`, `highestBidder`, `bid`, `revealEnd`,
`highestBid`); a missed arm list reverts.

The runs compose the generated block summaries of `RuntimeBlocks_001.lean`.  On the Stele side,
`dispatchMsg` is the first-match scan of the eleven transitions.
-/

namespace BlindAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm.Logic (Holds)
open RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Selector bytes -/

abbrev bidSel : ByteArray := ⟨#[0x95, 0x7b, 0xb1, 0xe0]⟩
abbrev revealSel : ByteArray := ⟨#[0x90, 0x0f, 0x08, 0x0a]⟩
abbrev withdrawSel : ByteArray := ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩
abbrev auctionEndSel : ByteArray := ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩
abbrev beneficiarySel : ByteArray := ⟨#[0x38, 0xaf, 0x3e, 0xed]⟩
abbrev biddingEndSel : ByteArray := ⟨#[0x42, 0x3b, 0x21, 0x7f]⟩
abbrev revealEndSel : ByteArray := ⟨#[0xa6, 0xe6, 0x64, 0x77]⟩
abbrev endedSel : ByteArray := ⟨#[0x12, 0xfa, 0x6f, 0xeb]⟩
abbrev highestBidderSel : ByteArray := ⟨#[0x91, 0xf9, 0x01, 0x57]⟩
abbrev highestBidSel : ByteArray := ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩
abbrev bidsSel : ByteArray := ⟨#[0x01, 0x49, 0x5c, 0x1c]⟩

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

theorem blindAuctionDispatch_eq (cd : ByteArray) :
    dispatchMsg blindAuctionContract cd =
      if bidSel == cd.extract 0 4 then some bidTransition
      else if revealSel == cd.extract 0 4 then some revealTransition
      else if withdrawSel == cd.extract 0 4 then some withdrawTransition
      else if auctionEndSel == cd.extract 0 4 then some auctionEndTransition
      else if beneficiarySel == cd.extract 0 4 then some beneficiaryGetter
      else if biddingEndSel == cd.extract 0 4 then some biddingEndGetter
      else if revealEndSel == cd.extract 0 4 then some revealEndGetter
      else if endedSel == cd.extract 0 4 then some endedGetter
      else if highestBidderSel == cd.extract 0 4 then some highestBidderGetter
      else if highestBidSel == cd.extract 0 4 then some highestBidGetter
      else if bidsSel == cd.extract 0 4 then some bidsGetter
      else none := by
  rw [dispatchMsg_eq_dispatchList blindAuctionContract cd rfl rfl]
  simp only [blindAuctionContract, dispatchList_cons, dispatchList_nil, selectorOf,
    blindAuctionBidSelectorBytes, blindAuctionRevealSelectorBytes,
    blindAuctionWithdrawSelectorBytes, blindAuctionAuctionEndSelectorBytes,
    blindAuctionBeneficiarySelectorBytes, blindAuctionBiddingEndSelectorBytes,
    blindAuctionRevealEndSelectorBytes, blindAuctionEndedSelectorBytes,
    blindAuctionHighestBidderSelectorBytes, blindAuctionHighestBidSelectorBytes,
    blindAuctionBidsSelectorBytes]

theorem blindAuctionDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg blindAuctionContract cd = none := by
  have hf : ∀ sel : ByteArray, sel.size = 4 → (sel == cd.extract 0 4) = false := by
    intro sel hs
    apply Bool.eq_false_iff.mpr
    intro hc
    have := byteArray_size_eq_of_beq hc
    rw [hs, ByteArray.size_extract] at this
    omega
  rw [blindAuctionDispatch_eq, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl,
    hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl]
  rfl

/-! ## The bytecode runs of the dispatcher -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- Call data shorter than a selector: the size check reverts. -/
theorem blindAuctionShortRevert (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  blindAuction_block_154 hF (by rd_ov)
    (blindAuction_block_0_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) (RD.initState hcode hg))

/-- A selector: past the size check, at the selector load (pc 13). -/
theorem blindAuctionAtSelector (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork blindAuctionBytecode msg g (startFrame msg state substate g) 13 []
      solcFreePtrMem .empty state C :=
  ⟨_, blindAuction_block_0_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize)
    (RD.initState hcode hg)⟩

/-- The selector word on the stack, on the low side of the split (pc 98). -/
theorem blindAuctionAtLow (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hlow : greaterThan (1111171455 : U256) (solcSelectorWord msg) ≠ 0) :
    ∃ C, RD fork blindAuctionBytecode msg g (startFrame msg state substate g) 98
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := blindAuctionAtSelector hF (state := state) (substate := substate) hcode hg hsz
    hsize
  ⟨_, blindAuction_block_13_taken hF (by rd_ov) hlow h⟩

/-- The selector word on the stack, on the high side of the split (pc 29). -/
theorem blindAuctionAtHigh (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hhigh : greaterThan (1111171455 : U256) (solcSelectorWord msg) = 0) :
    ∃ C, RD fork blindAuctionBytecode msg g (startFrame msg state substate g) 29
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := blindAuctionAtSelector hF (state := state) (substate := substate) hcode hg hsz
    hsize
  ⟨_, blindAuction_block_13_fallthrough hF (by rd_ov) hhigh h⟩

end Runs

/-- The entry of a matched function: the arm's jump target, the selector word on the stack. -/
abbrev AtEntry (fork : Fork) (msg : Message fork) (state : TransactionState) (substate : Substate)
    (g pc : Nat) : Prop :=
  ∃ C, RD fork blindAuctionBytecode msg g (startFrame msg state substate g) pc
    [solcSelectorWord msg] solcFreePtrMem .empty state C

section Reach

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-! ### The low side (pc 98) -/

theorem blindAuctionReachBids (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg bidsSel) :
    AtEntry fork msg state substate g 158 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_98_taken hF (by rd_ov) (by rw [hw]; decide) h⟩

theorem blindAuctionReachEnded (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg endedSel) :
    AtEntry fork msg state substate g 215 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_110_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_98_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)⟩

theorem blindAuctionReachAuctionEnd (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg auctionEndSel) :
    AtEntry fork msg state substate g 256 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_121_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_110_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_98_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))⟩

theorem blindAuctionReachBeneficiary (hcode : msg.code = blindAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg beneficiarySel) :
    AtEntry fork msg state substate g 278 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_132_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_121_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_110_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (blindAuction_block_98_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)))⟩

theorem blindAuctionReachWithdraw (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg withdrawSel) :
    AtEntry fork msg state substate g 332 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_143_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_132_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_121_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (blindAuction_block_110_fallthrough hF (by rd_ov) (by rw [hw]; decide)
          (blindAuction_block_98_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))))⟩

/-! ### The high side (pc 29) -/

theorem blindAuctionReachBiddingEnd (hcode : msg.code = blindAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg biddingEndSel) :
    AtEntry fork msg state substate g 352 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_29_taken hF (by rd_ov) (by rw [hw]; decide) h⟩

theorem blindAuctionReachReveal (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg revealSel) :
    AtEntry fork msg state substate g 387 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_40_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)⟩

theorem blindAuctionReachHighestBidder (hcode : msg.code = blindAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg highestBidderSel) :
    AtEntry fork msg state substate g 418 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_51_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_40_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))⟩

theorem blindAuctionReachBid (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg bidSel) :
    AtEntry fork msg state substate g 449 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_62_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_51_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_40_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (blindAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)))⟩

theorem blindAuctionReachRevealEnd (hcode : msg.code = blindAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg revealEndSel) :
    AtEntry fork msg state substate g 468 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_73_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_62_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_51_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (blindAuction_block_40_fallthrough hF (by rd_ov) (by rw [hw]; decide)
          (blindAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h))))⟩

theorem blindAuctionReachHighestBid (hcode : msg.code = blindAuctionBytecode)
    (hg : g ≤ msg.gas) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg highestBidSel) :
    AtEntry fork msg state substate g 489 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
    hsize (by rw [hw]; decide)
  exact ⟨_, blindAuction_block_84_taken hF (by rd_ov) (by rw [hw]; decide)
    (blindAuction_block_73_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (blindAuction_block_62_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (blindAuction_block_51_fallthrough hF (by rd_ov) (by rw [hw]; decide)
          (blindAuction_block_40_fallthrough hF (by rd_ov) (by rw [hw]; decide)
            (blindAuction_block_29_fallthrough hF (by rd_ov) (by rw [hw]; decide) h)))))⟩

/-- No selector matches: whichever side of the split, every arm misses and the fallthrough
    reverts. -/
theorem blindAuctionNoMatchRevert (hcode : msg.code = blindAuctionBytecode) (hg : g ≤ msg.gas)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (bidSel == msg.data.extract 0 4) = false)
    (h1 : (revealSel == msg.data.extract 0 4) = false)
    (h2 : (withdrawSel == msg.data.extract 0 4) = false)
    (h3 : (auctionEndSel == msg.data.extract 0 4) = false)
    (h4 : (beneficiarySel == msg.data.extract 0 4) = false)
    (h5 : (biddingEndSel == msg.data.extract 0 4) = false)
    (h6 : (revealEndSel == msg.data.extract 0 4) = false)
    (h7 : (endedSel == msg.data.extract 0 4) = false)
    (h8 : (highestBidderSel == msg.data.extract 0 4) = false)
    (h9 : (highestBidSel == msg.data.extract 0 4) = false)
    (h10 : (bidsSel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) := by
  have e0 := equal_selWord_of_miss hsz rfl h0
  have e1 := equal_selWord_of_miss hsz rfl h1
  have e2 := equal_selWord_of_miss hsz rfl h2
  have e3 := equal_selWord_of_miss hsz rfl h3
  have e4 := equal_selWord_of_miss hsz rfl h4
  have e5 := equal_selWord_of_miss hsz rfl h5
  have e6 := equal_selWord_of_miss hsz rfl h6
  have e7 := equal_selWord_of_miss hsz rfl h7
  have e8 := equal_selWord_of_miss hsz rfl h8
  have e9 := equal_selWord_of_miss hsz rfl h9
  have e10 := equal_selWord_of_miss hsz rfl h10
  by_cases hsplit : greaterThan (1111171455 : U256) (solcSelectorWord msg) = 0
  · obtain ⟨_, h⟩ := blindAuctionAtHigh hF (state := state) (substate := substate) hcode hg hsz
      hsize hsplit
    exact blindAuction_block_95 hF (by rd_ov)
      (blindAuction_block_84_fallthrough hF (by rd_ov) e9
        (blindAuction_block_73_fallthrough hF (by rd_ov) e6
          (blindAuction_block_62_fallthrough hF (by rd_ov) e0
            (blindAuction_block_51_fallthrough hF (by rd_ov) e8
              (blindAuction_block_40_fallthrough hF (by rd_ov) e1
                (blindAuction_block_29_fallthrough hF (by rd_ov) e5 h))))))
  · obtain ⟨_, h⟩ := blindAuctionAtLow hF (state := state) (substate := substate) hcode hg hsz
      hsize hsplit
    exact blindAuction_block_154 hF (by rd_ov)
      (blindAuction_block_143_fallthrough hF (by rd_ov) e2
        (blindAuction_block_132_fallthrough hF (by rd_ov) e4
          (blindAuction_block_121_fallthrough hF (by rd_ov) e3
            (blindAuction_block_110_fallthrough hF (by rd_ov) e7
              (blindAuction_block_98_fallthrough hF (by rd_ov) e10 h)))))

end Reach

/-! ## Shared memory and state facts -/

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

/-! ## The getters' shared return routines

The `uint256` getters jump to solc's word encoder at pc 373, the address getters to its address
encoder at pc 308, `ended()` to the bool encoder at pc 240 and `bids(address,uint256)` to the
two-word encoder at pc 189; each stores at the free pointer (128) and returns through pc 206. -/

section Returns

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {st : TransactionState} {C : Nat}
include hF

/-- The word encoder at pc 373 returns its argument. -/
theorem blindAuctionReturnWord {w : U256} {R : List U256} (hR : R.length ≤ 2)
    (h : RD fork blindAuctionBytecode msg g e0 373 (w :: R) solcFreePtrMem .empty st C) :
    RDret fork msg e0 st (wordBytes w) :=
  blindAuction_block_206 hF (by simp; omega) (solcReturnMem_holds64 w)
    (solcReturnMem_holds128 w) (by simp)
    (blindAuction_block_373 hF (by simp; omega) solcFreePtrMem_holds64 h)

/-- The address encoder at pc 308 returns its argument, masked to 160 bits. -/
theorem blindAuctionReturnAddress {w : U256} {R : List U256} (hR : R.length ≤ 2)
    (h : RD fork blindAuctionBytecode msg g e0 308 (w :: R) solcFreePtrMem .empty st C) :
    RDret fork msg e0 st (wordBytes (bitwiseAnd w solcAddrMask)) := by
  have h206 := blindAuction_block_308 hF (by simp; omega) solcFreePtrMem_holds64 h
  simp only [blindAuction_block_308_memory, blindAuction_block_308_stack,
    solcAddrMask_build'] at h206
  exact blindAuction_block_206 hF (by simp; omega) (solcReturnMem_holds64 _)
    (solcReturnMem_holds128 _) (by simp) h206

/-- The bool encoder at pc 240 returns `iszero (iszero x)`. -/
theorem blindAuctionReturnBool {x : U256} {R : List U256} (hR : R.length ≤ 2)
    (h : RD fork blindAuctionBytecode msg g e0 240 (x :: R) solcFreePtrMem .empty st C) :
    RDret fork msg e0 st (wordBytes (isZero (isZero x))) :=
  blindAuction_block_206 hF (by simp; omega) (solcReturnMem_holds64 _)
    (solcReturnMem_holds128 _) (by simp)
    (blindAuction_block_240 hF (by simp; omega) solcFreePtrMem_holds64 h)

/-- The two-word encoder at pc 189 returns `x1 ‖ x0`. -/
theorem blindAuctionReturnPair {x0 x1 : U256} {R : List U256} (hR : R.length ≤ 2)
    (h : RD fork blindAuctionBytecode msg g e0 189 (x0 :: x1 :: R) solcFreePtrMem .empty st C) :
    RDret fork msg e0 st (wordBytes x1 ++ wordBytes x0) := by
  have hm := size_writeWord_mod solcFreePtrMem_mod 128 x1
  have h206 := blindAuction_block_189 hF (by simp; omega) solcFreePtrMem_holds64 h
  refine blindAuction_block_206 hF (by simp; omega)
    (freePtrHolds_writeWord (solcReturnMem_holds64 x1) hm x0 (Or.inl (by decide)))
    ?_ (by simp [ByteArray.size_append]) h206
  exact ((solcReturnMem_holds128 x1).writeWord hm x0 (by simp)).append
    (by rw [size_wordBytes]; exact holds_writeWord hm _ x0)

end Returns

end BlindAuction
