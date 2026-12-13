import Reasoning.Dispatch
import Reasoning.Solc
import Reasoning.SteleBody
import Reasoning.Storage

/-!
# ERC20 — generic lemmas not (yet) in `Reasoning`

Contract-independent facts the ERC20 proofs need; candidates for promotion to `Reasoning`.

* `checkedSubSourceOk` / `checkedSubSourceUnderflow`: Solidity's checked `uint256` subtraction
  (`.inRange uint256 (a - b)`), next to `checkedAddSourceOk` / `checkedAddSourceOverflow`.
* `selWord_of_match` / `equal_selWord_of_miss` / `selIs_size`: a solc dispatcher arm's `EQ` against
  a 4-byte selector (also restated locally in `Examples/SimpleAuction/Common.lean`).
* `storeEquiv` / `loadEquiv`: an `SSTORE` (an `SLOAD`) on a state that reads like a Stele frame is
  that frame's slot-map store (load) (also restated locally in `Examples/SimpleAuction/Bid.lean`).
-/

namespace Reasoning.Reach

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- Checked `a - b` without underflow evaluates to the word difference. -/
theorem checkedSubSourceOk {cfg stele} {evm : Evm fork Meter} {lhs rhs} {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (.int (Int.ofNat (BitVec.toNat a))))
    (hb : evalExpr? cfg stele evm rhs = .ok (.int (Int.ofNat (BitVec.toNat b))))
    (hn : b.toNat ≤ a.toNat) :
    evalExpr? cfg stele evm (.inRange (.uint ⟨256, by decide⟩) (.binary .sub lhs rhs)) =
      .ok (.int (Int.ofNat (a - b).toNat)) :=
  uint256RangeSourceOk (subSourceOk ha hb hn) (a - b).isLt

/-- Checked `a - b` with underflow reverts. -/
theorem checkedSubSourceUnderflow {cfg stele} {evm : Evm fork Meter} {lhs rhs} {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (.int (Int.ofNat (BitVec.toNat a))))
    (hb : evalExpr? cfg stele evm rhs = .ok (.int (Int.ofNat (BitVec.toNat b))))
    (hlt : a.toNat < b.toNat) :
    evalExpr? cfg stele evm (.inRange (.uint ⟨256, by decide⟩) (.binary .sub lhs rhs)) =
      .revert := by
  have hi : Int.ofNat a.toNat - Int.ofNat b.toNat < 0 := by
    simp only [Int.ofNat_eq_natCast]; omega
  simp only [evalExpr?, ha, hb, bind, EvalResult.bind, evalBinaryOp?, hi, decide_true,
    Bool.true_or, if_true]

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

/-- An `SSTORE` on a state that reads like a frame reads like the frame's slot-map store. -/
theorem storeEquiv {X : TransactionState} {E : Evm fork Meter} (h : EVM.StateEquiv X E.state)
    (k v : U256) :
    EVM.StateEquiv (sstoreState X E.message.currentTarget (U256.toBeBytes k) v)
      (setOwnStorage E ((ownStorage E).store k v)).state :=
  (StateEquiv.sstoreState h _ _ v).trans
    (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv E k v))

/-- An `SLOAD` on a state that reads like a frame is the frame's slot-map load. -/
theorem loadEquiv {X : TransactionState} {E : Evm fork Meter} (h : EVM.StateEquiv X E.state)
    (k : U256) :
    X.getStorage E.message.currentTarget (U256.toBeBytes k) = (ownStorage E).load k := by
  rw [storage_load_eq_solcSlotWord]; exact h.storage _ _

end Reasoning.Reach

namespace Reasoning.Reach

open EthLib.Execution.Evm.Logic (Holds)

/-- Bytes held by the first part of a concatenation (also restated locally in
    `Examples/CtorStore/Correct.lean`). -/
theorem holds_append_left {a b bytes : ByteArray} {off : Nat} (h : Holds a off bytes) :
    Holds (a ++ b) off bytes :=
  Holds.of_byteAtOrZero (by rw [ByteArray.size_append]; have := h.1; omega) fun i hi => by
    rw [EthLib.Base.byteAtOrZero_append, ite_eq_left (by have := h.1; omega)]
    exact h.byteAtOrZero_eq hi

end Reasoning.Reach
