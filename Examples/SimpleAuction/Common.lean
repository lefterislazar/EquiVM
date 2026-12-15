import Examples.SimpleAuction.Selectors
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Memory
import Reasoning.Reach
import Reasoning.Solc
import Reasoning.Storage
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Examples.SimpleAuction.RuntimeBlocks_001
import Examples.SimpleAuction.RuntimeBlocks_002
import Examples.SimpleAuction.RuntimeBlocks_003
import Examples.SimpleAuction.RuntimeBlocks_004
import Examples.SimpleAuction.RuntimeBlocks_005

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace SimpleAuction

/-!
# SimpleAuction shared proof foundation

Phase 0 common facts for the one-level binary-search dispatcher.  Unlike Ballot, SimpleAuction has
a payable `bid()` entry, so the dispatcher prefix has no global callvalue guard.  The per-function
wrappers for the six non-payable entries perform their own callvalue checks.
-/

/-- The 4-byte selector word computed by `CALLDATALOAD(0); SHR 224`. -/
abbrev simpleAuctionSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- The 4-byte selector of `I`'s calldata equals `sel`. -/
abbrev selIs (I : ExecutionEnv) (sel : ByteArray) : Prop :=
  (sel == I.calldata.extract 0 4) = true

/-- Function selectors in `simpleAuctionContract.transitions` order. -/
def simpleAuctionSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x19, 0x98, 0xae, 0xef]⟩  -- bid
  | 1 => ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩  -- withdraw
  | 2 => ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩  -- auctionEnd
  | 3 => ⟨#[0x38, 0xaf, 0x3e, 0xed]⟩  -- beneficiary
  | 4 => ⟨#[0x4b, 0x44, 0x9c, 0xba]⟩  -- auctionEndTime
  | 5 => ⟨#[0x91, 0xf9, 0x01, 0x57]⟩  -- highestBidder
  | _ => ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩  -- highestBid

/-- Low selector half in bytecode arm order. -/
def simpleAuctionLowSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x19, 0x98, 0xae, 0xef]⟩  -- bid
  | 1 => ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩  -- auctionEnd
  | _ => ⟨#[0x38, 0xaf, 0x3e, 0xed]⟩  -- beneficiary

/-- High selector half in bytecode arm order. -/
def simpleAuctionHighSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩  -- withdraw
  | 1 => ⟨#[0x4b, 0x44, 0x9c, 0xba]⟩  -- auctionEndTime
  | 2 => ⟨#[0x91, 0xf9, 0x01, 0x57]⟩  -- highestBidder
  | _ => ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩  -- highestBid

/-! ## Binary-search dispatcher constants -/

abbrev simpleAuctionSplitPc : UInt256 := ⟨18⟩
abbrev simpleAuctionHighFirstArmPc : UInt256 := ⟨29⟩
abbrev simpleAuctionLowJumpdestPc : UInt256 := ⟨76⟩
abbrev simpleAuctionLowFirstArmPc : UInt256 := ⟨77⟩

theorem simpleAuctionSplitWellFormed :
    selectorSplitWellFormed simpleAuctionBytecode simpleAuctionSplitPc := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem simpleAuctionHighArmsWellFormed :
    ∀ j, j ≤ 3 → armWellFormed simpleAuctionBytecode
      (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc j) := by
  intro j hj
  interval_cases j <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem simpleAuctionLowArmsWellFormed :
    ∀ j, j ≤ 2 → armWellFormed simpleAuctionBytecode
      (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc j) := by
  intro j hj
  interval_cases j <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Shared scalar storage and return helpers -/

theorem simpleAuctionSelWord_eq_of_beq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (c0 c1 c2 c3 : UInt8) (sel : UInt256)
    (hsel : (fromBytesBigEndian [c0, c1, c2, c3] : ℕ) = sel.toNat)
    (hmatch : ((⟨#[c0, c1, c2, c3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    simpleAuctionSelWord I = sel := by
  apply u256_inj
  dsimp [simpleAuctionSelWord]
  rw [selector_toNat I.calldata hsz]
  rw [(extract4_eq_iff I.calldata c0 c1 c2 c3 hsz).mp hmatch, hsel]

theorem simpleAuctionLowArmEq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (j : ℕ) (hj : j < 3) :
    UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc j))
        (simpleAuctionSelWord I) =
      if (simpleAuctionLowSelBytes j == I.calldata.extract 0 4) then ⟨1⟩ else ⟨0⟩ := by
  interval_cases j <;> exact evmSelectorDecode hsz _ _ _ _ _ (by decide)

theorem simpleAuctionHighArmEq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (j : ℕ) (hj : j < 4) :
    UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc j))
        (simpleAuctionSelWord I) =
      if (simpleAuctionHighSelBytes j == I.calldata.extract 0 4) then ⟨1⟩ else ⟨0⟩ := by
  interval_cases j <;> exact evmSelectorDecode hsz _ _ _ _ _ (by decide)

theorem simpleAuctionLowMatches {I : ExecutionEnv} (i : ℕ) (hi : i < 3)
    (hsz : 4 ≤ I.calldata.size)
    (hsel : (simpleAuctionLowSelBytes i == I.calldata.extract 0 4) = true) :
    (∀ j, j < i →
      UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc j))
        (simpleAuctionSelWord I) = ⟨0⟩)
    ∧ UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc i))
        (simpleAuctionSelWord I) ≠ ⟨0⟩ := by
  have hci : I.calldata.extract 0 4 = simpleAuctionLowSelBytes i :=
    (byteArray_eq_of_beq hsel).symm
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [simpleAuctionLowArmEq I hsz j (by omega), hci]
    interval_cases i <;> interval_cases j <;> decide
  · rw [simpleAuctionLowArmEq I hsz i hi, hci]
    interval_cases i <;> decide

theorem simpleAuctionHighMatches {I : ExecutionEnv} (i : ℕ) (hi : i < 4)
    (hsz : 4 ≤ I.calldata.size)
    (hsel : (simpleAuctionHighSelBytes i == I.calldata.extract 0 4) = true) :
    (∀ j, j < i →
      UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc j))
        (simpleAuctionSelWord I) = ⟨0⟩)
    ∧ UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc i))
        (simpleAuctionSelWord I) ≠ ⟨0⟩ := by
  have hci : I.calldata.extract 0 4 = simpleAuctionHighSelBytes i :=
    (byteArray_eq_of_beq hsel).symm
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [simpleAuctionHighArmEq I hsz j (by omega), hci]
    interval_cases i <;> interval_cases j <;> decide
  · rw [simpleAuctionHighArmEq I hsz i hi, hci]
    interval_cases i <;> decide

theorem simpleAuctionPivotTaken {I : ExecutionEnv} (i : ℕ) (hi : i < 3)
    (hsz : 4 ≤ I.calldata.size)
    (hsel : (simpleAuctionLowSelBytes i == I.calldata.extract 0 4) = true) :
    UInt256.gt (armSelNat simpleAuctionBytecode simpleAuctionSplitPc)
      (simpleAuctionSelWord I) ≠ ⟨0⟩ := by
  interval_cases i
  · have hword : simpleAuctionSelWord I =
        armSelNat simpleAuctionBytecode simpleAuctionLowFirstArmPc :=
      simpleAuctionSelWord_eq_of_beq I hsz 0x19 0x98 0xae 0xef _ (by decide)
        (by simpa [simpleAuctionLowSelBytes] using hsel)
    rw [hword]; decide
  · have hword : simpleAuctionSelWord I =
        armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc 1) :=
      simpleAuctionSelWord_eq_of_beq I hsz 0x2a 0x24 0xf4 0x6c _ (by decide)
        (by simpa [simpleAuctionLowSelBytes] using hsel)
    rw [hword]; decide
  · have hword : simpleAuctionSelWord I =
        armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc 2) :=
      simpleAuctionSelWord_eq_of_beq I hsz 0x38 0xaf 0x3e 0xed _ (by decide)
        (by simpa [simpleAuctionLowSelBytes] using hsel)
    rw [hword]; decide

theorem simpleAuctionPivotNotTaken {I : ExecutionEnv} (i : ℕ) (hi : i < 4)
    (hsz : 4 ≤ I.calldata.size)
    (hsel : (simpleAuctionHighSelBytes i == I.calldata.extract 0 4) = true) :
    UInt256.gt (armSelNat simpleAuctionBytecode simpleAuctionSplitPc)
      (simpleAuctionSelWord I) = ⟨0⟩ := by
  interval_cases i
  · have hword : simpleAuctionSelWord I = armSelNat simpleAuctionBytecode simpleAuctionSplitPc :=
      simpleAuctionSelWord_eq_of_beq I hsz 0x3c 0xcf 0xd6 0x0b _ (by decide)
        (by simpa [simpleAuctionHighSelBytes] using hsel)
    rw [hword]; decide
  · have hword : simpleAuctionSelWord I =
        armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc 1) :=
      simpleAuctionSelWord_eq_of_beq I hsz 0x4b 0x44 0x9c 0xba _ (by decide)
        (by simpa [simpleAuctionHighSelBytes] using hsel)
    rw [hword]; decide
  · have hword : simpleAuctionSelWord I =
        armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc 2) :=
      simpleAuctionSelWord_eq_of_beq I hsz 0x91 0xf9 0x01 0x57 _ (by decide)
        (by simpa [simpleAuctionHighSelBytes] using hsel)
    rw [hword]; decide
  · have hword : simpleAuctionSelWord I =
        armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc 3) :=
      simpleAuctionSelWord_eq_of_beq I hsz 0xd5 0x7b 0xde 0x79 _ (by decide)
        (by simpa [simpleAuctionHighSelBytes] using hsel)
    rw [hword]; decide

/-! ## Payable dispatcher prefix and routing -/

/-- The free-pointer store `mstore(0x40, 0x80)` at the start of the runtime, stepped with the
    decodes of the disassembly in `Bytecode.lean`. -/
theorem simpleAuctionPayablePrologueRD {σ A I} {g : Sat256}
    (hcode : I.code = simpleAuctionBytecode) :
    RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨5⟩ []
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ 3 18 := by
  have r0 : RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 0) rfl
  have d1 := d0.next 2 rfl
  have d2 := d1.next 2 rfl
  have r := RD.genMstore ((r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)).push1
    (UInt256.ofNat 64) d1.head (by evm_ov)) d2.head (by evm_ov)
  exact RD.normalizeCounters (r.normalizePC (by decide)) rfl (by decide)

theorem simpleAuctionReachSplit {σ A I} {g : Sat256}
    (hcode : I.code = simpleAuctionBytecode)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) simpleAuctionSplitPc
        [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, h2⟩ := solcCalldataOk
    (bodyPc := (⟨5⟩ : UInt256)) (selLoadTgt := (⟨110⟩ : UInt256))
    (opR := .PUSH2) (wR := 2)
    (simpleAuctionPayablePrologueRD (fork := fork) (σ := σ)       (A := A) (I := I) (g := g) hcode)
    hsz hsize (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨k3, C3, h3⟩ := solcSelectorLoad h2 (by decide) (by decide) (by decide) (by decide)
    (by simp)
  refine ⟨k3, C3, ?_⟩
  simpa [simpleAuctionSelWord] using! h3

theorem simpleAuctionReachHighBody {σ A I} {g : Sat256}
    (i : ℕ) (hi : i ≤ 3) (bodyPC : UInt256)
    (hcode : I.code = simpleAuctionBytecode)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hpivot : UInt256.gt (armSelNat simpleAuctionBytecode simpleAuctionSplitPc)
      (simpleAuctionSelWord I) = ⟨0⟩)
    (heq0 : ∀ j, j < i →
      UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc j))
        (simpleAuctionSelWord I) = ⟨0⟩)
    (htake : UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc i))
        (simpleAuctionSelWord I) ≠ ⟨0⟩)
    (hjd : (D_J simpleAuctionBytecode 0).contains bodyPC = true)
    (hbody : armTgt simpleAuctionBytecode
        (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc i) = bodyPC) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) bodyPC
        [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, hsplit⟩ := simpleAuctionReachSplit
    (σ := σ) (A := A) (I := I) (g := g) hcode hsz hsize
  have hfirst := by
    simpa [simpleAuctionHighFirstArmPc, simpleAuctionSplitPc, selArmNextPc, armTgtWidth,
      selArmJumpiPc, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using
      RD.selectorSplitNotTakenAuto hsplit simpleAuctionSplitWellFormed hpivot (by simp)
  exact RD.dispatchTo bodyPC i hfirst
    (fun j hj => by
      simpa [simpleAuctionHighFirstArmPc, simpleAuctionSplitPc, selArmNextPc, armTgtWidth,
        selArmJumpiPc, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using!
        simpleAuctionHighArmsWellFormed j (le_trans hj hi))
    (fun j hj => by
      simpa [simpleAuctionHighFirstArmPc, simpleAuctionSplitPc, selArmNextPc, armTgtWidth,
        selArmJumpiPc, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using! heq0 j hj)
    (by
      simpa [simpleAuctionHighFirstArmPc, simpleAuctionSplitPc, selArmNextPc, armTgtWidth,
        selArmJumpiPc, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using! htake)
    (by
      change (D_J simpleAuctionBytecode 0).contains
        (armTgt simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc i)) = true
      rw [hbody]
      exact hjd)
    (by
      change armTgt simpleAuctionBytecode
        (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc i) = bodyPC
      exact hbody)
    (by simp)

theorem simpleAuctionReachLowBody {σ A I} {g : Sat256}
    (i : ℕ) (hi : i ≤ 2) (bodyPC : UInt256)
    (hcode : I.code = simpleAuctionBytecode)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hpivot : UInt256.gt (armSelNat simpleAuctionBytecode simpleAuctionSplitPc)
      (simpleAuctionSelWord I) ≠ ⟨0⟩)
    (heq0 : ∀ j, j < i →
      UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc j))
        (simpleAuctionSelWord I) = ⟨0⟩)
    (htake : UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc i))
        (simpleAuctionSelWord I) ≠ ⟨0⟩)
    (hjd : (D_J simpleAuctionBytecode 0).contains bodyPC = true)
    (hbody : armTgt simpleAuctionBytecode
        (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc i) = bodyPC) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) bodyPC
        [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, hsplit⟩ := simpleAuctionReachSplit (fork := fork)
    (σ := σ) (A := A) (I := I) (g := g) hcode hsz hsize
  have hlowJd := by
    simpa [simpleAuctionLowJumpdestPc, simpleAuctionSplitPc, armTgt, pushAt,
      selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using
      RD.selectorSplitTakenAuto (fork := fork) hsplit simpleAuctionSplitWellFormed hpivot (by jump_dest) (by simp)
  have hfirst := by
    simpa [simpleAuctionLowFirstArmPc, simpleAuctionLowJumpdestPc] using
      hlowJd.jumpdest (by decide) (by simp)
  exact RD.dispatchTo bodyPC i hfirst
    (fun j hj => by
      simpa [simpleAuctionLowFirstArmPc, simpleAuctionLowJumpdestPc, simpleAuctionSplitPc,
        armTgt, pushAt, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using!
        simpleAuctionLowArmsWellFormed j (le_trans hj hi))
    (fun j hj => by
      simpa [simpleAuctionLowFirstArmPc, simpleAuctionLowJumpdestPc, simpleAuctionSplitPc,
        armTgt, pushAt, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using! heq0 j hj)
    (by
      simpa [simpleAuctionLowFirstArmPc, simpleAuctionLowJumpdestPc, simpleAuctionSplitPc,
        armTgt, pushAt, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using! htake)
    (by
      change (D_J simpleAuctionBytecode 0).contains
        (armTgt simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc i)) = true
      rw [hbody]
      exact hjd)
    (by
      change armTgt simpleAuctionBytecode
        (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc i) = bodyPC
      exact hbody)
    (by simp)

/-! ## Shared dispatcher revert paths -/

theorem simpleAuctionDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg simpleAuctionContract cd = none := by
  rw [dispatchMsg_eq_dispatchList simpleAuctionContract cd (by rfl)]
  change dispatchList
    [bidTransition, withdrawTransition, auctionEndTransition, beneficiaryGetter,
      auctionEndTimeGetter, highestBidderGetter, highestBidGetter] cd = none
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [selectorOf, simpleAuctionBidSelectorBytes]; rfl
    · rw [selectorOf, simpleAuctionWithdrawSelectorBytes]; rfl
    · rw [selectorOf, simpleAuctionAuctionEndSelectorBytes]; rfl
    · rw [selectorOf, simpleAuctionBeneficiarySelectorBytes]; rfl
    · rw [selectorOf, simpleAuctionAuctionEndTimeSelectorBytes]; rfl
    · rw [selectorOf, simpleAuctionHighestBidderSelectorBytes]; rfl
    · rw [selectorOf, simpleAuctionHighestBidSelectorBytes]; rfl) h

theorem simpleAuctionDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 7 → (simpleAuctionSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg simpleAuctionContract cd = none := by
  apply dispatchMsg_none_of_all_ne (hfallback := by rfl)
  intro t ht
  simp [simpleAuctionContract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, simpleAuctionBidSelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 0 (by omega)
  · rw [selectorOf, simpleAuctionWithdrawSelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 1 (by omega)
  · rw [selectorOf, simpleAuctionAuctionEndSelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 2 (by omega)
  · rw [selectorOf, simpleAuctionBeneficiarySelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 3 (by omega)
  · rw [selectorOf, simpleAuctionAuctionEndTimeSelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 4 (by omega)
  · rw [selectorOf, simpleAuctionHighestBidderSelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 5 (by omega)
  · rw [selectorOf, simpleAuctionHighestBidSelectorBytes]
    simpa [simpleAuctionSelBytes] using hnm 6 (by omega)

theorem simpleAuctionX_short {σ A I} {g : Sat256}
    (hcode : I.code = simpleAuctionBytecode) (hsz : I.calldata.size < 4) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  have r0 : RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact simpleAuctionBlocks.simpleAuction_block_110 (by rd_stack)
    (simpleAuctionBlocks.simpleAuction_block_0_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r0)

theorem simpleAuctionX_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = simpleAuctionBytecode)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 7 → (simpleAuctionSelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  have heqLow0 : ∀ j, j < 3 →
      UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionLowFirstArmPc j))
        (simpleAuctionSelWord I) = ⟨0⟩ := by
    intro j hj
    interval_cases j
    · have h := hnm 0 (by omega)
      have hf : (simpleAuctionLowSelBytes 0 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionLowSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionLowArmEq I hsz 0 (by omega), hf]
      rfl
    · have h := hnm 2 (by omega)
      have hf : (simpleAuctionLowSelBytes 1 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionLowSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionLowArmEq I hsz 1 (by omega), hf]
      rfl
    · have h := hnm 3 (by omega)
      have hf : (simpleAuctionLowSelBytes 2 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionLowSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionLowArmEq I hsz 2 (by omega), hf]
      rfl
  have heqHigh0 : ∀ j, j < 4 →
      UInt256.eq
        (armSelNat simpleAuctionBytecode
          (nthArmPc simpleAuctionBytecode simpleAuctionHighFirstArmPc j))
        (simpleAuctionSelWord I) = ⟨0⟩ := by
    intro j hj
    interval_cases j
    · have h := hnm 1 (by omega)
      have hf : (simpleAuctionHighSelBytes 0 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionHighSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionHighArmEq I hsz 0 (by omega), hf]
      rfl
    · have h := hnm 4 (by omega)
      have hf : (simpleAuctionHighSelBytes 1 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionHighSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionHighArmEq I hsz 1 (by omega), hf]
      rfl
    · have h := hnm 5 (by omega)
      have hf : (simpleAuctionHighSelBytes 2 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionHighSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionHighArmEq I hsz 2 (by omega), hf]
      rfl
    · have h := hnm 6 (by omega)
      have hf : (simpleAuctionHighSelBytes 3 == I.calldata.extract 0 4) = false := by
        simpa [simpleAuctionHighSelBytes, simpleAuctionSelBytes] using h
      rw [simpleAuctionHighArmEq I hsz 3 (by omega), hf]
      rfl
  obtain ⟨kS, CS, hsplit⟩ := simpleAuctionReachSplit (fork := fork)
    (σ := σ) (A := A) (I := I) (g := g) hcode hsz hsize
  by_cases hpivot : UInt256.gt (armSelNat simpleAuctionBytecode simpleAuctionSplitPc)
      (simpleAuctionSelWord I) = ⟨0⟩
  · have h29 := RD.selectorSplitNotTakenAuto (fork := fork) hsplit simpleAuctionSplitWellFormed hpivot (by simp)
    have h73 := h29
      |>.selectorArmNotTakenAuto (simpleAuctionHighArmsWellFormed 0 (by omega))
          (heqHigh0 0 (by omega)) (by simp)
      |>.selectorArmNotTakenAuto (simpleAuctionHighArmsWellFormed 1 (by omega))
          (heqHigh0 1 (by omega)) (by simp)
      |>.selectorArmNotTakenAuto (simpleAuctionHighArmsWellFormed 2 (by omega))
          (heqHigh0 2 (by omega)) (by simp)
      |>.selectorArmNotTakenAuto (simpleAuctionHighArmsWellFormed 3 (by omega))
          (heqHigh0 3 (by omega)) (by simp)
    have h73' : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨73⟩
        [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
      refine ⟨kS + 5 + 5 + 5 + 5 + 5, CS + 22 + 22 + 22 + 22 + 22, ?_⟩
      simpa [simpleAuctionHighFirstArmPc, simpleAuctionSplitPc, nthArmPc, selArmNextPc,
        armTgtWidth, selArmJumpiPc, selArmPushTgtPc, selArmEqPc, selArmPush4Pc] using! h73
    obtain ⟨_, _, h73rd⟩ := h73'
    exact simpleAuctionBlocks.simpleAuction_block_73 (by rd_stack) h73rd
  · have h76 := RD.selectorSplitTakenAuto hsplit simpleAuctionSplitWellFormed hpivot
      (by jump_dest) (by simp)
    have h77 := h76.jumpdest (by decide) (by simp)
    have h110 := h77
      |>.selectorArmNotTakenAuto (simpleAuctionLowArmsWellFormed 0 (by omega))
          (heqLow0 0 (by omega)) (by simp)
      |>.selectorArmNotTakenAuto (simpleAuctionLowArmsWellFormed 1 (by omega))
          (heqLow0 1 (by omega)) (by simp)
      |>.selectorArmNotTakenAuto (simpleAuctionLowArmsWellFormed 2 (by omega))
          (heqLow0 2 (by omega)) (by simp)
    have h110' : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨110⟩
        [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
      refine ⟨kS + 5 + 1 + 5 + 5 + 5, CS + 22 + 1 + 22 + 22 + 22, ?_⟩
      simpa [simpleAuctionLowFirstArmPc, simpleAuctionLowJumpdestPc, simpleAuctionSplitPc,
        nthArmPc, selArmNextPc, armTgtWidth, armTgt, pushAt, selArmJumpiPc, selArmPushTgtPc,
        selArmEqPc, selArmPush4Pc] using! h110
    obtain ⟨_, _, h110rd⟩ := h110'
    exact simpleAuctionBlocks.simpleAuction_block_110 (by rd_stack) h110rd

end SimpleAuction

namespace SimpleAuction

/-! ## Shared routines over the generated block summaries

The EVM traces chain the block summaries of `RuntimeBlocks_00*.lean` (generated by
`scripts/scaffold.py blocks`); their decodes come from the kernel-checked disassembly in
`Bytecode.lean`. -/

/-- Restate a cursor's stack, memory, active words and accounts (typically the unfolded
    `@[rd_block]` results of a block summary) in the proof's own vocabulary. -/
theorem _root_.Reasoning.Reach.RD.saCast {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {stk stk' : List UInt256} {mem mem' : ByteArray}
    {aw aw' : UInt256} {rdata : ByteArray} {acc acc' : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C) (hs : stk = stk') (hm : mem = mem')
    (hw : aw = aw') (ha : acc = acc') :
    RD fork code ee g s0 pc stk' mem' aw' rdata acc' k C :=
  hs ▸ hm ▸ hw ▸ ha ▸ h

/-- The address mask as solc computes it, `(1 << 160) - 1`. -/
theorem sa_addrMask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
    (UInt256.ofNat 1) = solcAddrMask := by decide

theorem memLoad64_solcFreePtrMem : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ :=
  solcFreePtrMem_mload64

theorem memLoad64_solcReturnMem (val : UInt256) :
    memLoad (UInt256.ofNat 64) (val.toByteArray.write 0 solcFreePtrMem (⟨128⟩ : UInt256).toNat 32)
      = ⟨128⟩ :=
  solcReturnMem_mload64 val

/-- The return data of the solc `RETURN` epilogue (pc 194) after one word `val` was encoded at
    the free pointer `0x80`. -/
theorem sa_returnData (val : UInt256) :
    ((val.toByteArray.write 0 solcFreePtrMem (⟨128⟩ : UInt256).toNat 32).readWithPadding
      (⟨128⟩ : UInt256).toNat (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat)
      = val.toByteArray := by
  rw [show (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat = 32 from by decide]
  exact solcReturnMem_read128 val

open simpleAuctionBlocks in
/-- The solc `address` return encoder (pc 174) and the `RETURN` epilogue (pc 194): returns the
    masked word `val`. -/
theorem simpleAuctionReturnAddress {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val : UInt256} {R : List UInt256} {aw : UInt256} {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 174) (val :: R) solcFreePtrMem aw
      rdata acc k C)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork simpleAuctionBytecode g s0 acc (UInt256.land val solcAddrMask).toByteArray := by
  have r := simpleAuction_block_194 (by rd_stack) (simpleAuction_block_174 hov h)
  simp only [rd_block, memLoad64_solcFreePtrMem, sa_addrMask] at r
  rwa [memLoad64_solcReturnMem, sa_returnData] at r

open simpleAuctionBlocks in
/-- The solc `uint256` return encoder (pc 260) and the `RETURN` epilogue (pc 194). -/
theorem simpleAuctionReturnWord {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val : UInt256} {R : List UInt256} {aw : UInt256} {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 260) (val :: R) solcFreePtrMem aw
      rdata acc k C)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork simpleAuctionBytecode g s0 acc val.toByteArray := by
  have r := simpleAuction_block_194 (by rd_stack) (simpleAuction_block_260 (by rd_stack) h)
  simp only [rd_block, memLoad64_solcFreePtrMem] at r
  rwa [memLoad64_solcReturnMem, sa_returnData] at r

end SimpleAuction
