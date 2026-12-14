import Examples.Ballot.Vote
import Examples.Ballot.WinningProposal

/-! # Ballot — `delegate(address)`, the Stele side

The chain walk `to := voters[to].delegate` is modelled by `dnext s t` (the masked `delegate` word of
`voters[t]` on the slot map `s`) and its iterates `diter s t n`.  The walk stops at the first `t`
with `dstop`: its delegate is `address(0)` (the loop exits with `to = t`) or the caller (the
`require(to != msg.sender)` in the loop body reverts).  A chain that never stops does not terminate
in Stele; the bytecode runs out of gas on it (`Delegate.lean`). -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## The chain -/

/-- `voters[t].delegate` as a word. -/
abbrev dnext (s : SlotMap) (t : U256) : U256 :=
  bitwiseAnd (div (s.load (packedSlot (.address (toAddressMasked t)))) (256 : U256)) solcAddrMask

/-- The walk stops at `t`: its delegate is `address(0)` or the caller. -/
abbrev dstop (s : SlotMap) (c : Address) (t : U256) : Prop :=
  dnext s t = 0 ∨ dnext s t = c.toU256

/-- `t` after `n` steps of the walk. -/
abbrev diter (s : SlotMap) (t : U256) (n : Nat) : U256 := (dnext s)^[n] t

theorem dnext_canon (s : SlotMap) (t : U256) : (dnext s t).toNat < 2 ^ 160 :=
  solcAddrMask_result_canonical _

theorem diter_canon (s : SlotMap) {t : U256} (ht : t.toNat < 2 ^ 160) :
    ∀ n, (diter s t n).toNat < 2 ^ 160
  | 0 => ht
  | n + 1 => by
    rw [diter, Function.iterate_succ_apply']; exact dnext_canon s _

theorem toAddressMasked_inj {a b : U256} (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160) :
    toAddressMasked a = toAddressMasked b ↔ a = b := by
  constructor
  · intro h
    rw [← toU256_toAddressMasked_of_canonical ha, ← toU256_toAddressMasked_of_canonical hb, h]
  · intro h; rw [h]

theorem addr_eq_toAddressMasked_iff (c : Address) {a : U256} (ha : a.toNat < 2 ^ 160) :
    toAddressMasked a = c ↔ a = c.toU256 := by
  constructor
  · intro h; rw [← h, toU256_toAddressMasked_of_canonical ha]
  · intro h; rw [h, toAddressMasked_toU256]

/-! ## Arguments -/

/-- The `to` argument. -/
abbrev dArgWord (cd : ByteArray) : U256 := calldataWord cd 4

abbrev dStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "to" (.address (toAddressMasked (dArgWord cd)))

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The locals after `Voter storage sender = voters[msg.sender]`. -/
abbrev dL1 (evm : Evm fork Meter) (cd : ByteArray) : Store :=
  (dStore cd).insert "sender" (.storageRef (voterER (vSender evm)) voterStructTy)

/-- Locals during the walk: `to = t`, everything else as in `L1`. -/
def Lok (L1 L : Store) (t : U256) : Prop :=
  L.get? "to" = some (.address (toAddressMasked t)) ∧ ∀ k, k ≠ "to" → L.get? k = L1.get? k

theorem evalExpr_zeroAddr {F : Frame} {evm : Evm fork Meter} :
    evalExpr? ballotConfig F evm zeroAddr = .ok (.address (toAddressMasked 0)) := by
  rw [← toBE_twenty_eq_toAddressMasked]
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.ofOption, bind, EvalResult.bind, pure]

/-- `voters[to].delegate`, with `to = t`. -/
theorem evalExpr_toDelegate {L1 L : Store} {evm : Evm fork Meter} {t : U256} (hl : Lok L1 L t)
    (hv : L1.get? "voters" = none) :
    evalExpr? ballotConfig (BF L imms) evm (.storage (voterF (.var "to") "delegate")) =
      .ok (.address (toAddressMasked (dnext (ownStorage evm) t))) :=
  evalStorage_of (resolve_voterF ((hl.2 "voters" (by decide)).trans hv) (evalVar hl.1)
    (tyAt_delegate _)) (read_delegate _ _)

theorem evalExpr_whileCond {L1 L : Store} {evm : Evm fork Meter} {t : U256} (hl : Lok L1 L t)
    (hv : L1.get? "voters" = none) :
    evalExpr? ballotConfig (BF L imms) evm
        (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr) =
      .ok (.bool (decide (dnext (ownStorage evm) t ≠ 0))) := by
  rw [evalExpr_ne_addr (evalExpr_toDelegate hl hv) evalExpr_zeroAddr]
  simp only [ne_eq, toAddressMasked_inj (dnext_canon _ _) (show (0 : U256).toNat < 2 ^ 160 by decide)]

/-- One pass of the loop body: `to = voters[to].delegate; require(to != msg.sender)`. -/
theorem dWhileBody {L1 L : Store} {evm : Evm fork Meter} {t : U256} (hl : Lok L1 L t)
    (hv : L1.get? "voters" = none) :
    ExecBlock fork ballotConfig (BF L imms) evm
      [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
        .require (.binary .ne (.var "to") sender) ]
      (if dnext (ownStorage evm) t = evm.message.caller.toU256 then .reverted else
        .ok (BF (L.insert "to" (.address (toAddressMasked (dnext (ownStorage evm) t)))) imms)
          evm) := by
  have hne := evalExpr_ne_addr
    (F := BF (L.insert "to" (.address (toAddressMasked (dnext (ownStorage evm) t)))) imms)
    (evm := evm) (evalVar gi_same) evalExpr_sender
  refine ExecBlock.consNormal (ExecStmt.assign (Or.inl rfl) (evalExpr_toDelegate hl hv)
    (assignLocal hl.1)) ?_
  split
  · next h =>
    refine ExecBlock.consRevert (ExecStmt.requireFalse ?_)
    rw [hne]; simp [h, toAddressMasked_toU256]
  · next h =>
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ExecBlock.nil
    rw [hne]; simp [addr_eq_toAddressMasked_iff _ (dnext_canon _ _), h]

theorem Lok_step {L1 L : Store} {t : U256} (hl : Lok L1 L t) (t' : U256) :
    Lok L1 (L.insert "to" (.address (toAddressMasked t'))) t' :=
  ⟨gi_same, fun k hk => (gi_other (Ne.symm hk)).trans (hl.2 k hk)⟩

/-- The `while` loop on a chain that stops after `n` steps. -/
theorem dWhile {L1 : Store} {evm : Evm fork Meter} (hv : L1.get? "voters" = none) :
    ∀ (n : Nat) (L : Store) (t : U256), t.toNat < 2 ^ 160 → Lok L1 L t →
      (∀ j < n, ¬ dstop (ownStorage evm) evm.message.caller (diter (ownStorage evm) t j)) →
      dstop (ownStorage evm) evm.message.caller (diter (ownStorage evm) t n) →
      (dnext (ownStorage evm) (diter (ownStorage evm) t n) = 0 →
        ∃ L', ExecStmt fork ballotConfig (BF L imms) evm
            (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
              [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
                .require (.binary .ne (.var "to") sender) ])
            (.ok (BF L' imms) evm) ∧ Lok L1 L' (diter (ownStorage evm) t n)) ∧
      (dnext (ownStorage evm) (diter (ownStorage evm) t n) ≠ 0 →
        ExecStmt fork ballotConfig (BF L imms) evm
            (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
              [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
                .require (.binary .ne (.var "to") sender) ])
            .reverted) := by
  intro n
  induction n with
  | zero =>
    intro L t _ hl _ hstop
    refine ⟨fun h0 => ⟨L, ExecStmt.whileFalse ?_, hl⟩, fun hn0 => ?_⟩
    · rw [evalExpr_whileCond hl hv]; simp only [diter, Function.iterate_zero, id] at h0
      rw [decide_eq_false (not_not.mpr h0)]
    · simp only [diter, Function.iterate_zero, id] at hn0 hstop
      have hc := hstop.resolve_left hn0
      have hb := dWhileBody (imms := imms) (evm := evm) hl hv
      simp only [hc, if_true] at hb
      exact ExecStmt.whileRevert (by rw [evalExpr_whileCond hl hv, decide_eq_true hn0]) hb
  | succ n ih =>
    intro L t ht hl hpre hstop
    have h0 := hpre 0 (Nat.succ_pos _)
    simp only [diter, Function.iterate_zero, id, not_or] at h0
    have hb := dWhileBody (imms := imms) (evm := evm) hl hv
    simp only [h0.2, if_false] at hb
    have hcond : evalExpr? ballotConfig (BF L imms) evm
        (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr) = .ok (.bool true) := by
      rw [evalExpr_whileCond hl hv, decide_eq_true h0.1]
    obtain ⟨hA, hB⟩ := ih _ (dnext (ownStorage evm) t) (dnext_canon _ _) (Lok_step hl _)
      (fun j hj => by
        have := hpre (j + 1) (by omega)
        simpa only [diter, Function.iterate_succ_apply] using this)
      (by simpa only [diter, Function.iterate_succ_apply] using hstop)
    refine ⟨fun hz => ?_, fun hnz => ?_⟩
    · obtain ⟨L', hw, hl'⟩ := hA (by simpa only [diter, Function.iterate_succ_apply] using hz)
      exact ⟨L', ExecStmt.whileTrue hcond hb hw,
        by simpa only [diter, Function.iterate_succ_apply] using hl'⟩
    · exact ExecStmt.whileTrue hcond hb
        (hB (by simpa only [diter, Function.iterate_succ_apply] using hnz))

/-! ## After the loop -/

/-- After `sender.voted = true`. -/
abbrev dS1 (evm : Evm fork Meter) : Evm fork Meter := voteS1 evm

/-- After `sender.delegate = to` (one packed word: `voted` and `delegate`). -/
abbrev dS2 (evm : Evm fork Meter) (t : U256) : Evm fork Meter :=
  setOwnStorage (dS1 evm) ((ownStorage evm).store (packedSlot (vSender evm))
    (packedDelegateWord ((ownStorage evm).load (packedSlot (vSender evm))) t))

abbrev dKey (t : U256) : KeyValue := .address (toAddressMasked t)

/-- The words the tail reads, after the packed write. -/
abbrev dS2load (evm : Evm fork Meter) (t k : U256) : U256 := (ownStorage (dS2 evm t)).load k
abbrev dWS (evm : Evm fork Meter) (t : U256) : U256 := dS2load evm t (voterBase (vSender evm))
abbrev dWD (evm : Evm fork Meter) (t : U256) : U256 := dS2load evm t (voterBase (dKey t))
abbrev dVote (evm : Evm fork Meter) (t : U256) : U256 :=
  dS2load evm t (voterBase (dKey t) + BitVec.ofNat 256 2)
abbrev dVcSlot (evm : Evm fork Meter) (t : U256) : U256 :=
  proposalElemSlot (.int (Int.ofNat (dVote evm t).toNat)) + BitVec.ofNat 256 1
abbrev dVc (evm : Evm fork Meter) (t : U256) : U256 := dS2load evm t (dVcSlot evm t)

/-- `delegate_.voted` after the packed write. -/
abbrev dDVoted (evm : Evm fork Meter) (t : U256) : Prop :=
  bitwiseAnd (dS2load evm t (packedSlot (dKey t))) (255 : U256) ≠ 0

/-- The final states of the two branches. -/
abbrev dS3voted (evm : Evm fork Meter) (t : U256) : Evm fork Meter :=
  setOwnStorage (dS2 evm t) ((ownStorage (dS2 evm t)).store (dVcSlot evm t) (dVc evm t + dWS evm t))
abbrev dS3weight (evm : Evm fork Meter) (t : U256) : Evm fork Meter :=
  setOwnStorage (dS2 evm t) ((ownStorage (dS2 evm t)).store (voterBase (dKey t))
    (dWD evm t + dWS evm t))

/-- The locals of the tail: after the loop and `Voter storage delegate_ = voters[to]`. -/
abbrev dL3 (L : Store) (t : U256) : Store :=
  L.insert "delegate_" (.storageRef (voterER (dKey t)) voterStructTy)

/-- The tail of the body after the loop. -/
abbrev dTail : List Stmt := delegateTransition.body.drop 6

omit [LawfulGasMeter Meter] in
theorem dS1_store (evm : Evm fork Meter) :
    ownStorage (dS1 evm) = (ownStorage evm).store (packedSlot (vSender evm))
      (votedTrueWord ((ownStorage evm).load (packedSlot (vSender evm)))) :=
  ownStorage_setOwnStorage_of_noZero _ ((noZero_ownStorage _ _).store _ _)

/-- Everything the tail needs about the locals after the loop. -/
structure TailLocals (evm : Evm fork Meter) (L : Store) (t : U256) : Prop where
  hSender : L.get? "sender" = some (.storageRef (voterER (vSender evm)) voterStructTy)
  hTo : L.get? "to" = some (.address (toAddressMasked t))
  hVoters : L.get? "voters" = none
  hProposals : L.get? "proposals" = none
  hCanon : t.toNat < 2 ^ 160

section Tail

variable {evm : Evm fork Meter} {L : Store} {t : U256} (hL : TailLocals evm L t)
include hL

theorem tl_sender : (dL3 L t).get? "sender" =
    some (.storageRef (voterER (vSender evm)) voterStructTy) := by
  rw [gi_other (by decide)]; exact hL.hSender

theorem tl_delegate : (dL3 L t).get? "delegate_" =
    some (.storageRef (voterER (dKey t)) voterStructTy) := gi_same

theorem tl_proposals : (dL3 L t).get? "proposals" = none := by
  rw [gi_other (by decide)]; exact hL.hProposals

theorem dLetDelegate :
    ExecStmt fork ballotConfig (BF L imms) evm (.letStorage "delegate_" (voterRef (.var "to")))
      (.ok (BF (dL3 L t) imms) evm) :=
  ExecStmt.letStorage (resolve_voterRef hL.hVoters (evalVar hL.hTo))

theorem dWeightCond (e : Evm fork Meter) :
    evalExpr? ballotConfig (BF (dL3 L t) imms) e
        (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) =
      .ok (.bool (decide ((ownStorage e).load (voterBase (dKey t)) ≠ 0))) :=
  evalExpr_ge_one (evalStorage_of (resolve_aliasF (tl_delegate hL) ty_weight) (read_weight _ _))

theorem dAssignVoted :
    assignStorageRef? ballotConfig (BF (dL3 L t) imms) evm .storage (aliasF "sender" "voted")
      (.bool true) = .ok (BF (dL3 L t) imms, dS1 evm) :=
  assignStorage_of (resolve_aliasF (tl_sender hL) ty_voted) (write_voted_true _ _)

theorem dAssignDelegate :
    assignStorageRef? ballotConfig (BF (dL3 L t) imms) (dS1 evm) .storage
      (aliasF "sender" "delegate") (.address (toAddressMasked t)) =
      .ok (BF (dL3 L t) imms, dS2 evm t) := by
  refine assignStorage_of (resolve_aliasF (tl_sender hL) ty_delegate) ?_
  rw [dS1_store, write_delegate_after_voted _ _ _ hL.hCanon, SlotMap.store_store_self]

theorem dEvalTo (e : Evm fork Meter) :
    evalExpr? ballotConfig (BF (dL3 L t) imms) e (.var "to") =
      .ok (.address (toAddressMasked t)) :=
  evalVar (by rw [gi_other (by decide)]; exact hL.hTo)

/-- The tail up to the `if`, with the two writes. -/
theorem dTailWrites {r : ExecResult fork Meter} (hw : (ownStorage evm).load (voterBase (dKey t)) ≠ 0)
    (hs : evm.message.isStatic = false)
    (hrest : ExecBlock fork ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (dTail.drop 4) r) :
    ExecBlock fork ballotConfig (BF L imms) evm dTail r :=
  ExecBlock.consNormal (dLetDelegate hL) <|
  ExecBlock.consNormal (ExecStmt.requireTrue (by rw [dWeightCond hL, decide_eq_true hw])) <|
  ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (by simp [evalExpr?]; rfl) (dAssignVoted hL)) <|
  ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (dEvalTo hL _) (dAssignDelegate hL)) hrest

theorem dTailWeightRevert (hw : ¬ (ownStorage evm).load (voterBase (dKey t)) ≠ 0) :
    ExecBlock fork ballotConfig (BF L imms) evm dTail .reverted :=
  ExecBlock.consNormal (dLetDelegate hL) <|
  ExecBlock.consRevert (ExecStmt.requireFalse (by rw [dWeightCond hL, decide_eq_false hw]))

theorem dTailStatic (hw : (ownStorage evm).load (voterBase (dKey t)) ≠ 0)
    (hs : evm.message.isStatic = true) :
    ExecBlock fork ballotConfig (BF L imms) evm dTail .staticViolation :=
  ExecBlock.consNormal (dLetDelegate hL) <|
  ExecBlock.consNormal (ExecStmt.requireTrue (by rw [dWeightCond hL, decide_eq_true hw])) <|
  ExecBlock.consStatic (ExecStmt.assignStatic (by simp [evalExpr?]; rfl) (dAssignVoted hL) hs)

theorem dEvalDVoted :
    evalExpr? ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (.storage (aliasF "delegate_" "voted")) =
      .ok (.bool (!decide (bitwiseAnd (dS2load evm t (packedSlot (dKey t))) (255 : U256) = 0))) := by
  rw [evalStorage_of (resolve_aliasF (tl_delegate hL) ty_voted) (read_voted _ _), wordToElemBool]

theorem dEvalWS :
    evalExpr? ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (.storage (aliasF "sender" "weight")) =
      .ok (.int (Int.ofNat (dWS evm t).toNat)) :=
  evalStorage_of (resolve_aliasF (tl_sender hL) ty_weight) (read_weight _ _)

theorem dEvalVote :
    evalExpr? ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (.storage (aliasF "delegate_" "vote")) =
      .ok (.int (Int.ofNat (dVote evm t).toNat)) :=
  evalStorage_of (resolve_aliasF (tl_delegate hL) ty_vote) (read_vote _ _)

theorem dEvalWD :
    evalExpr? ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (.storage (aliasF "delegate_" "weight")) =
      .ok (.int (Int.ofNat (dWD evm t).toNat)) :=
  evalStorage_of (resolve_aliasF (tl_delegate hL) ty_weight) (read_weight _ _)

/-- Delegate already voted: the vote's count grows. -/
theorem dBranchVoted (hs : evm.message.isStatic = false) (hd : dDVoted evm t)
    (hb : (dVote evm t).toNat < (dS2load evm t 2).toNat)
    (hfit : (dVc evm t).toNat + (dWS evm t).toNat < 2 ^ 256) :
    ExecBlock fork ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (dTail.drop 4)
      (.ok (BF (dL3 L t) imms) (dS3voted evm t)) := by
  have hr := resolve_proposalF (imms := imms) (tl_proposals hL) (dEvalVote hL) hb (tyAt_voteCount _)
  refine ExecBlock.consNormal (ExecStmt.iteTrue
    (by rw [dEvalDVoted hL, decide_eq_false hd]; rfl) ?_) ExecBlock.nil
  exact ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
    (checkedAddSourceOk (evalStorage_of hr (read_voteCount _ _)) (dEvalWS hL) hfit)
    (assignStorage_of hr (write_voteCount _ _ _))) ExecBlock.nil

theorem dBranchVotedOob (hd : dDVoted evm t)
    (hb : ¬ (dVote evm t).toNat < (dS2load evm t 2).toNat) :
    ExecBlock fork ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (dTail.drop 4) .reverted := by
  have hr := resolve_proposalF_revert (imms := imms) (f := "voteCount") (tl_proposals hL)
    (dEvalVote hL) hb
  refine ExecBlock.consRevert (ExecStmt.iteTrue
    (by rw [dEvalDVoted hL, decide_eq_false hd]; rfl) ?_)
  refine ExecBlock.consRevert (ExecStmt.assignExprRevert ?_)
  simp only [u256, evalExpr?, evalStorage_revert hr, bind, EvalResult.bind]

theorem dBranchVotedOverflow (hd : dDVoted evm t)
    (hb : (dVote evm t).toNat < (dS2load evm t 2).toNat)
    (hover : 2 ^ 256 ≤ (dVc evm t).toNat + (dWS evm t).toNat) :
    ExecBlock fork ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (dTail.drop 4) .reverted := by
  have hr := resolve_proposalF (imms := imms) (tl_proposals hL) (dEvalVote hL) hb (tyAt_voteCount _)
  refine ExecBlock.consRevert (ExecStmt.iteTrue
    (by rw [dEvalDVoted hL, decide_eq_false hd]; rfl) ?_)
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (checkedAddSourceOverflow (evalStorage_of hr (read_voteCount _ _)) (dEvalWS hL) hover))

/-- Delegate has not voted: its weight grows. -/
theorem dBranchWeight (hs : evm.message.isStatic = false) (hd : ¬ dDVoted evm t)
    (hfit : (dWD evm t).toNat + (dWS evm t).toNat < 2 ^ 256) :
    ExecBlock fork ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (dTail.drop 4)
      (.ok (BF (dL3 L t) imms) (dS3weight evm t)) := by
  refine ExecBlock.consNormal (ExecStmt.iteFalse
    (by rw [dEvalDVoted hL, decide_eq_true (not_not.mp hd)]; rfl) ?_) ExecBlock.nil
  exact ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
    (checkedAddSourceOk (dEvalWD hL) (dEvalWS hL) hfit)
    (assignStorage_of (resolve_aliasF (tl_delegate hL) ty_weight) (write_weight _ _ _)))
    ExecBlock.nil

theorem dBranchWeightOverflow (hd : ¬ dDVoted evm t)
    (hover : 2 ^ 256 ≤ (dWD evm t).toNat + (dWS evm t).toNat) :
    ExecBlock fork ballotConfig (BF (dL3 L t) imms) (dS2 evm t) (dTail.drop 4) .reverted := by
  refine ExecBlock.consRevert (ExecStmt.iteFalse
    (by rw [dEvalDVoted hL, decide_eq_true (not_not.mp hd)]; rfl) ?_)
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (checkedAddSourceOverflow (dEvalWD hL) (dEvalWS hL) hover))

end Tail

/-! ## The whole body -/

/-- The `require`s before the loop, all passing. -/
theorem dPrefix {evm : Evm fork Meter} {cd : ByteArray} {r : ExecResult fork Meter}
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hcanon : (dArgWord cd).toNat < 2 ^ 160) (hne : dArgWord cd ≠ evm.message.caller.toU256)
    (hrest : ExecBlock fork ballotConfig (BF (dL1 evm cd) imms) evm
      (delegateTransition.body.drop 5) r) :
    ExecBlock fork ballotConfig (BF (dStore cd) imms) evm delegateTransition.body r := by
  have hto : (dL1 evm cd).get? "to" = some (.address (toAddressMasked (dArgWord cd))) := by
    rw [gi_other (by decide)]; exact gi_same
  have hsg : (dL1 evm cd).get? "sender" =
      some (.storageRef (voterER (vSender evm)) voterStructTy) := gi_same
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue ?_) <|
    ExecBlock.consNormal (ExecStmt.requireTrue ?_) <|
    ExecBlock.consNormal (ExecStmt.requireTrue ?_) hrest
  · rw [evalExpr_ne_zero (evalStorage_of (resolve_aliasF hsg ty_weight) (read_weight _ _)),
      decide_eq_true hw]
  · rw [evalExpr_not_boolWord (evalStorage_of (resolve_aliasF hsg ty_voted) (read_voted _ _)),
      decide_eq_true hv]
  · rw [evalExpr_ne_addr (evalVar hto) evalExpr_sender]
    simp [addr_eq_toAddressMasked_iff _ hcanon, hne]

theorem dPrefixRevert_weight {evm : Evm fork Meter} {cd : ByteArray} (hwv : evm.message.value = 0)
    (hw : ¬ (ownStorage evm).load (voterBase (vSender evm)) ≠ 0) :
    ExecBlock fork ballotConfig (BF (dStore cd) imms) evm delegateTransition.body .reverted := by
  have hsg : (dL1 evm cd).get? "sender" =
      some (.storageRef (voterER (vSender evm)) voterStructTy) := gi_same
  exact ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
    ExecBlock.consRevert (ExecStmt.requireFalse (by
      rw [evalExpr_ne_zero (evalStorage_of (resolve_aliasF hsg ty_weight) (read_weight _ _)),
        decide_eq_false hw]))

theorem dPrefixRevert_voted {evm : Evm fork Meter} {cd : ByteArray} (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : ¬ bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0) :
    ExecBlock fork ballotConfig (BF (dStore cd) imms) evm delegateTransition.body .reverted := by
  have hsg : (dL1 evm cd).get? "sender" =
      some (.storageRef (voterER (vSender evm)) voterStructTy) := gi_same
  exact ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue (by
      rw [evalExpr_ne_zero (evalStorage_of (resolve_aliasF hsg ty_weight) (read_weight _ _)),
        decide_eq_true hw])) <|
    ExecBlock.consRevert (ExecStmt.requireFalse (by
      rw [evalExpr_not_boolWord (evalStorage_of (resolve_aliasF hsg ty_voted) (read_voted _ _)),
        decide_eq_false hv]))

theorem dPrefixRevert_self {evm : Evm fork Meter} {cd : ByteArray} (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hcanon : (dArgWord cd).toNat < 2 ^ 160) (hne : dArgWord cd = evm.message.caller.toU256) :
    ExecBlock fork ballotConfig (BF (dStore cd) imms) evm delegateTransition.body .reverted := by
  have hto : (dL1 evm cd).get? "to" = some (.address (toAddressMasked (dArgWord cd))) := by
    rw [gi_other (by decide)]; exact gi_same
  have hsg : (dL1 evm cd).get? "sender" =
      some (.storageRef (voterER (vSender evm)) voterStructTy) := gi_same
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue ?_) <|
    ExecBlock.consNormal (ExecStmt.requireTrue ?_) <|
    ExecBlock.consRevert (ExecStmt.requireFalse ?_)
  · rw [evalExpr_ne_zero (evalStorage_of (resolve_aliasF hsg ty_weight) (read_weight _ _)),
      decide_eq_true hw]
  · rw [evalExpr_not_boolWord (evalStorage_of (resolve_aliasF hsg ty_voted) (read_voted _ _)),
      decide_eq_true hv]
  · rw [evalExpr_ne_addr (evalVar hto) evalExpr_sender]
    simp [hne, toAddressMasked_toU256]

theorem dL1_voters (evm : Evm fork Meter) (cd : ByteArray) : (dL1 evm cd).get? "voters" = none := by
  rw [gi_other (by decide), gi_other (by decide)]; simp

theorem dTailLocals {evm : Evm fork Meter} {cd : ByteArray} {L : Store} {t : U256}
    (hl : Lok (dL1 evm cd) L t) (ht : t.toNat < 2 ^ 160) : TailLocals evm L t where
  hSender := (hl.2 "sender" (by decide)).trans gi_same
  hTo := hl.1
  hVoters := (hl.2 "voters" (by decide)).trans (dL1_voters evm cd)
  hProposals := by
    rw [hl.2 "proposals" (by decide), gi_other (by decide), gi_other (by decide)]; simp
  hCanon := ht

/-- The walk stops after `n` steps at `to = diter … n`, whose delegate is `address(0)`: the body
    runs the tail there, from locals `L`. -/
theorem dBodyExit {evm : Evm fork Meter} {cd : ByteArray}
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hcanon : (dArgWord cd).toNat < 2 ^ 160) (hne : dArgWord cd ≠ evm.message.caller.toU256)
    (n : Nat)
    (hpre : ∀ j < n, ¬ dstop (ownStorage evm) evm.message.caller
      (diter (ownStorage evm) (dArgWord cd) j))
    (hz : dnext (ownStorage evm) (diter (ownStorage evm) (dArgWord cd) n) = 0) :
    ∃ L, TailLocals evm L (diter (ownStorage evm) (dArgWord cd) n) ∧
      ∀ r : ExecResult fork Meter, ExecBlock fork ballotConfig (BF L imms) evm dTail r →
        ExecBlock fork ballotConfig (BF (dStore cd) imms) evm delegateTransition.body r := by
  have hl0 : Lok (dL1 evm cd) (dL1 evm cd) (dArgWord cd) :=
    ⟨by rw [gi_other (by decide)]; exact gi_same, fun _ _ => rfl⟩
  obtain ⟨L', hwh, hl'⟩ := (dWhile (imms := imms) (dL1_voters evm cd) n _ _ hcanon hl0 hpre
    (Or.inl hz)).1 hz
  exact ⟨L', dTailLocals hl' (diter_canon _ hcanon n), fun _ ht =>
    dPrefix hwv hw hv hcanon hne <| ExecBlock.consNormal hwh ht⟩

/-- The walk reaches the caller after `n + 1` steps: the loop reverts. -/
theorem dBodyLoopRevert {evm : Evm fork Meter} {cd : ByteArray}
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hcanon : (dArgWord cd).toNat < 2 ^ 160) (hne : dArgWord cd ≠ evm.message.caller.toU256)
    (n : Nat)
    (hpre : ∀ j < n, ¬ dstop (ownStorage evm) evm.message.caller
      (diter (ownStorage evm) (dArgWord cd) j))
    (hstop : dstop (ownStorage evm) evm.message.caller (diter (ownStorage evm) (dArgWord cd) n))
    (hnz : dnext (ownStorage evm) (diter (ownStorage evm) (dArgWord cd) n) ≠ 0) :
    ExecBlock fork ballotConfig (BF (dStore cd) imms) evm delegateTransition.body .reverted := by
  have hl0 : Lok (dL1 evm cd) (dL1 evm cd) (dArgWord cd) :=
    ⟨by rw [gi_other (by decide)]; exact gi_same, fun _ _ => rfl⟩
  exact dPrefix hwv hw hv hcanon hne <| ExecBlock.consRevert <|
    (dWhile (imms := imms) (dL1_voters evm cd) n _ _ hcanon hl0 hpre hstop).2 hnz

end Stele

end Ballot
