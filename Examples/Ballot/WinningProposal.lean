import Examples.Ballot.Common
import Examples.Ballot.SteleKit

/-! # Ballot — `winningProposal()`

The argmax loop is shared with `winnerName()`, which reaches it through an internal call.  Both
sides are proved against `wpAux s n`, the pair `(winningProposal_, winningVoteCount)` after the
first `n` iterations on the slot map `s`:

* Stele: `wpForLoop` runs the `for` loop with `execFor_var`;
* bytecode: `wpLoopRun` runs the loop at pc 1319 (blocks 1319–1412) with `RD.whileLoopCarry`,
  generated block summaries throughout.

`winningProposal()` itself is 264 → 1315 → the loop → 1420 → 272 → 194 `RETURN`. -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000


variable {fork : Fork}

/-! ## The argmax -/

/-- `proposals[i].voteCount` on a slot map. -/
abbrev vcAt (s : SlotMap) (i : Nat) : U256 :=
  s.load (proposalElemSlot (.int (Int.ofNat i)) + BitVec.ofNat 256 1)

/-- `(winningProposal_, winningVoteCount)` after the first `n` iterations. -/
def wpAux (s : SlotMap) : Nat → U256 × U256
  | 0 => (0, 0)
  | n + 1 =>
    if (wpAux s n).2.toNat < (vcAt s n).toNat then (BitVec.ofNat 256 n, vcAt s n) else wpAux s n

/-- `proposals.length`. -/
abbrev wpLen (s : SlotMap) : Nat := (s.load 2).toNat

/-- `winningProposal()`'s result. -/
abbrev wpResult (s : SlotMap) : U256 := (wpAux s (wpLen s)).1

theorem wpAux_take (s : SlotMap) (n : Nat) (h : (wpAux s n).2.toNat < (vcAt s n).toNat) :
    wpAux s (n + 1) = (BitVec.ofNat 256 n, vcAt s n) := by
  rw [wpAux, ite_eq_left_iff.mpr (fun h' => absurd h h')]

theorem wpAux_skip (s : SlotMap) (n : Nat) (h : ¬ (wpAux s n).2.toNat < (vcAt s n).toNat) :
    wpAux s (n + 1) = wpAux s n := by
  rw [wpAux, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

theorem toNat_ofNat_of_lt {i : Nat} (h : i < 2 ^ 256) : (BitVec.ofNat 256 i).toNat = i := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-! ## The Stele side -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

abbrev intV (w : U256) : Value := .int (Int.ofNat w.toNat)

theorem evalExpr_proposalsLength {L : Store} {evm : Evm fork Meter}
    (hL : L.get? "proposals" = none) :
    evalExpr? ballotConfig (BF L imms) evm (.arrayLength .storage proposalsRef) =
      .ok (.int (Int.ofNat (wpLen (ownStorage evm)))) := by
  have hr : resolveStorageRef? ballotConfig (BF L imms) evm proposalsRef =
      .ok ({ base := "proposals", steps := [] }, .dynamicArray proposalStructTy) :=
    resolveStorageRef?_ok hL
      (by simp [evalStorageRef, evalStorageRefSteps, proposalsRef, EvalResult.bind, bind, pure]) rfl
  simp only [evalExpr?, hr, bind, EvalResult.bind, proposals_length, pure]
  rfl

/-- The loop invariant: `v` iterations to go. -/
def wpInv (s : SlotMap) (v : Nat) (L : Store) : Prop :=
  ∃ i, i + v = wpLen s ∧ L.get? "p" = some (.int (Int.ofNat i)) ∧
    L.get? "winningProposal_" = some (intV (wpAux s i).1) ∧
    L.get? "winningVoteCount" = some (intV (wpAux s i).2) ∧ L.get? "proposals" = none

theorem wpLoopCond {evm : Evm fork Meter} {v : Nat} {L : Store} (h : wpInv (ownStorage evm) v L) :
    evalExpr? ballotConfig (BF L imms) evm
        (.binary .lt (.var "p") (.arrayLength .storage proposalsRef)) =
      .ok (.bool (decide (0 < v))) := by
  obtain ⟨i, hi, hp, -, -, hL⟩ := h
  rw [evalExpr_binary_nonshort (by decide) (by decide)]
  simp only [evalVar hp, evalExpr_proposalsLength hL, bind, EvalResult.bind, evalBinaryOp?]
  congr 2
  apply decide_eq_decide.mpr
  simp only [Int.ofNat_eq_natCast]
  omega

theorem wpLoopStep {evm : Evm fork Meter} {v : Nat} {L : Store}
    (h : wpInv (ownStorage evm) (v + 1) L) :
    ∃ L1, ExecBlock fork ballotConfig (BF L imms) evm
        [.ite (.binary .gt (.storage (proposalF (.var "p") "voteCount"))
            (.var "winningVoteCount"))
          [ .assign .localVar { base := "winningVoteCount" }
              (.storage (proposalF (.var "p") "voteCount")),
            .assign .localVar { base := "winningProposal_" } (.var "p") ]
          []]
        (.ok (BF L1 imms) evm) ∧
      ∃ L', ExecBlock fork ballotConfig (BF L1 imms) evm
          [.assign .localVar { base := "p" } (.binary .add (.var "p") (.intLit 1))]
          (.ok (BF L' imms) evm) ∧ wpInv (ownStorage evm) v L' := by
  obtain ⟨i, hi, hp, hwp, hwvc, hL⟩ := h
  have hlt : i < wpLen (ownStorage evm) := by omega
  have hlt' : i < 2 ^ 256 := lt_of_lt_of_le hlt (Nat.le_of_lt (BitVec.isLt _))
  have hw : (BitVec.ofNat 256 i).toNat = i := toNat_ofNat_of_lt hlt'
  have hpw : evalExpr? ballotConfig (BF L imms) evm (.var "p") =
      .ok (.int (Int.ofNat (BitVec.ofNat 256 i).toNat)) := by rw [hw]; exact evalVar hp
  have hvc : evalExpr? ballotConfig (BF L imms) evm (.storage (proposalF (.var "p") "voteCount")) =
      .ok (intV (vcAt (ownStorage evm) i)) := by
    have := evalStorage_of (resolve_proposalF hL hpw (by rw [hw]; exact hlt) (tyAt_voteCount _))
      (read_voteCount _ _)
    rw [hw] at this; exact this
  have hgt : evalExpr? ballotConfig (BF L imms) evm
      (.binary .gt (.storage (proposalF (.var "p") "voteCount")) (.var "winningVoteCount")) =
      .ok (.bool (decide ((wpAux (ownStorage evm) i).2.toNat <
        (vcAt (ownStorage evm) i).toNat))) := by
    rw [evalExpr_binary_nonshort (by decide) (by decide)]
    simp only [hvc, evalVar hwvc, bind, EvalResult.bind, evalBinaryOp?]
    congr 2
    apply decide_eq_decide.mpr
    simp only [Int.ofNat_eq_natCast]
    omega
  -- the post statement, from any locals with `p` and `proposals` unchanged
  have hpost : ∀ L1 : Store, L1.get? "p" = some (.int (Int.ofNat i)) →
      ExecBlock fork ballotConfig (BF L1 imms) evm
        [.assign .localVar { base := "p" } (.binary .add (.var "p") (.intLit 1))]
        (.ok (BF (L1.insert "p" (.int (Int.ofNat (i + 1)))) imms) evm) := by
    intro L1 h1
    refine ExecBlock.consNormal (ExecStmt.assign (Or.inl rfl) ?_ (assignLocal h1)) ExecBlock.nil
    rw [evalExpr_binary_nonshort (by decide) (by decide)]
    simp only [evalVar h1, evalExpr?, bind, EvalResult.bind, pure, evalBinaryOp?]
    rfl
  by_cases hc : (wpAux (ownStorage evm) i).2.toNat < (vcAt (ownStorage evm) i).toNat
  · have hL1p : ((L.insert "winningVoteCount" (intV (vcAt (ownStorage evm) i))).get? "p") =
        some (.int (Int.ofNat i)) := by gis; exact hp
    refine ⟨((L.insert "winningVoteCount" (intV (vcAt (ownStorage evm) i))).insert
        "winningProposal_" (.int (Int.ofNat i))), ?_, _, hpost _ (by gis; exact hp), ?_⟩
    · refine ExecBlock.consNormal (ExecStmt.iteTrue (by rw [hgt, decide_eq_true hc]) ?_)
        ExecBlock.nil
      refine ExecBlock.consNormal (ExecStmt.assign (Or.inl rfl) hvc (assignLocal hwvc)) ?_
      refine ExecBlock.consNormal (ExecStmt.assign (Or.inl rfl) (evalVar (imms := imms) (evm := evm) hL1p)
        (assignLocal (name := "winningProposal_") (old := intV (wpAux (ownStorage evm) i).1)
          (by gis; exact hwp))) ?_
      exact ExecBlock.nil
    · refine ⟨i + 1, by omega, by simp, ?_, ?_, by gis; exact hL⟩
      · rw [wpAux_take _ _ hc]; gis; rw [intV, hw]
      · rw [wpAux_take _ _ hc]; gis
  · refine ⟨L, ?_, _, hpost _ hp, ?_⟩
    · exact ExecBlock.consNormal (ExecStmt.iteFalse (by rw [hgt, decide_eq_false hc])
        ExecBlock.nil) ExecBlock.nil
    · refine ⟨i + 1, by omega, by simp, ?_, ?_, by gis; exact hL⟩
      · rw [wpAux_skip _ _ hc]; gis; exact hwp
      · rw [wpAux_skip _ _ hc]; gis; exact hwvc

/-- The `for` loop leaves `winningProposal_ = wpResult`. -/
theorem wpForLoop {evm : Evm fork Meter} {L : Store} (hL : L.get? "proposals" = none)
    (hwp : L.get? "winningProposal_" = some (intV 0))
    (hwvc : L.get? "winningVoteCount" = some (intV 0)) :
    ∃ L', ExecStmt fork ballotConfig (BF L imms) evm
        (winningProposalTransition.body.drop 3).head!
        (.ok (BF L' imms) evm) ∧
      L'.get? "winningProposal_" = some (intV (wpResult (ownStorage evm))) := by
  have hinit : wpInv (ownStorage evm) (wpLen (ownStorage evm))
      (L.insert "p" (.int (Int.ofNat 0))) :=
    ⟨0, by omega, by simp, by gis; exact hwp,
      by gis; exact hwvc, by gis; exact hL⟩
  obtain ⟨L', hloop, hP⟩ := execFor_var (cfg := ballotConfig) (C := ballotContract) (imms := imms)
    (evm := evm) (wpInv (ownStorage evm))
    (fun L h => by rw [wpLoopCond (imms := imms) h]; rfl)
    (fun v L h => by rw [wpLoopCond (imms := imms) h]; simp)
    (fun v L h => wpLoopStep h) _ _ hinit
  obtain ⟨i, hi, -, hres, -, -⟩ := hP
  refine ⟨L', ExecStmt.for (ExecBlock.consNormal (ExecStmt.letDecl (by simp [evalExpr?]; rfl))
    ExecBlock.nil) hloop, ?_⟩
  rw [hres, show i = wpLen (ownStorage evm) by omega]

/-- The whole body, from any locals without the names it binds. -/
theorem wpBodyReturns {evm : Evm fork Meter} {L : Store} (hwv : evm.message.value = 0)
    (hL : L.get? "proposals" = none) :
    ∃ F', ExecFuncBody fork ballotConfig (BF L imms) evm winningProposalTransition.body
      (.returned F' evm (some [intV (wpResult (ownStorage evm))])) := by
  obtain ⟨L', hfor, hres⟩ := wpForLoop (imms := imms) (evm := evm)
    (L := (L.insert "winningProposal_" (.int 0)).insert "winningVoteCount" (.int 0))
    (by gis; exact hL) (by gis; rfl)
    (by gis; rfl)
  exact ⟨_, ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (by simp [evalExpr?]; rfl)) <|
    ExecBlock.consNormal (ExecStmt.letDecl (by simp [evalExpr?]; rfl)) <|
    ExecBlock.consNormal hfor <|
    ExecBlock.consReturn (ExecStmt.return (by
      simp only [evalExprs?, evalVar hres, bind, EvalResult.bind, pure]))⟩

end Stele

/-! ## The bytecode loop -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

omit hF in
theorem wp_load (k : U256) :
    state.getStorage msg.currentTarget (U256.toBeBytes k) =
      (ownStorage (startFrame msg state substate g)).load k :=
  (storage_initState_load state substate g msg k).symm

omit hF in
theorem wp_slot {i : Nat} (hi : i < 2 ^ 256) :
    (1 : U256) + ((2 : U256) * BitVec.ofNat 256 i + keccak (wordBytes 2)) =
      proposalElemSlot (.int (Int.ofNat i)) + BitVec.ofNat 256 1 := by
  have h := proposalElemSlot_eq (BitVec.ofNat 256 i)
  rw [toNat_ofNat_of_lt hi] at h
  rw [h, BitVec.add_comm]; rfl

omit hF in
theorem one_add_ofNat (i : Nat) : (1 : U256) + BitVec.ofNat 256 i = BitVec.ofNat 256 (i + 1) := by
  rw [BitVec.add_comm]; exact (BitVec.ofNat_add_ofNat (n := 256) i 1).symm ▸ rfl

/-- The loop at pc 1319, from its entry `(0, 0, 0)` to the `JUMP` back to `ret`. -/
theorem wpLoopRun {ret : U256} {R : List U256} {mem rdata : ByteArray} {C : Nat}
    (hret : isValidJumpDest (validJumpDestinations ballotBytecode) ret.toNat = true)
    (hov : R.length + 10 ≤ 1024) (hm : MemOk mem)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 1319
      (0 :: 0 :: 0 :: ret :: R) mem rdata state C) :
    ∃ mem' C', MemOk mem' ∧ RD fork ballotBytecode msg g (startFrame msg state substate g)
      ret.toNat (wpResult (ownStorage (startFrame msg state substate g)) :: R) mem' rdata state C' := by
  let s := ownStorage (startFrame msg state substate g)
  let stk : Nat × ByteArray → List U256 := fun a =>
    BitVec.ofNat 256 a.1 :: (wpAux s a.1).2 :: (wpAux s a.1).1 :: ret :: R
  let Inv : Nat → Nat × ByteArray → Prop := fun v a => a.1 + v = wpLen s ∧ MemOk a.2
  have hlen : wpLen s < 2 ^ 256 := BitVec.isLt _
  have hexit : ∀ a, Inv 0 a → ∀ C, RD fork ballotBytecode msg g (startFrame msg state substate g)
      1319 (stk a) a.2 rdata state C → ∃ C', RD fork ballotBytecode msg g
        (startFrame msg state substate g) 1420 (stk a) a.2 rdata state C' := by
    rintro ⟨i, m⟩ ⟨hi, -⟩ C h
    simp only [Nat.add_zero] at hi
    obtain ⟨_, -, h1⟩ := ballot_block_1319_taken hF (by simp only [stk]; rd_ov)
      (by
        rw [wp_load, ult_zero (by rw [hi, toNat_ofNat_of_lt hlen])]; decide) h
    exact ⟨_, h1⟩
  have hbody : ∀ v a, Inv (v + 1) a → ∀ C, RD fork ballotBytecode msg g
      (startFrame msg state substate g) 1319 (stk a) a.2 rdata state C →
      ∃ a' C', Inv v a' ∧ RD fork ballotBytecode msg g (startFrame msg state substate g) 1319
        (stk a') a'.2 rdata state C' := by
    rintro v ⟨i, m⟩ ⟨hi, hm⟩ C h
    have hlt : i < wpLen s := by simp only at hi; omega
    have hi' : i < 2 ^ 256 := by omega
    have hw : (BitVec.ofNat 256 i).toNat = i := toNat_ofNat_of_lt hi'
    have hbd : lessThan (BitVec.ofNat 256 i) (state.getStorage msg.currentTarget
        (U256.toBeBytes (2 : U256))) = 1 := by
      rw [wp_load]; exact ult_one (by rw [hw]; exact hlt)
    simp only [stk] at h
    obtain ⟨_, -, h1⟩ := ballot_block_1319_fallthrough hF (by rd_ov) (by rw [hbd]; decide) h
    obtain ⟨_, -, h2⟩ := ballot_block_1330_taken hF (by rd_ov) (by rw [hbd]; decide) h1
    simp only [ballot_block_1330_taken_stack] at h2
    have hvc : state.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) +
        ((2 : U256) * BitVec.ofNat 256 i + keccak (wordBytes 2)))) = vcAt s i := by
      rw [wp_load, wp_slot hi']
    have m1 : MemOk (writeWord m 0 2) := hm.writeWord (a := 0) _ (by decide)
    by_cases hc : (wpAux s i).2.toNat < (vcAt s i).toNat
    · obtain ⟨_, -, h3⟩ := ballot_block_1349_fallthrough hF (by rd_ov)
        (holds_writeWord hm.1 0 2) (size_wordBytes _)
        (by rw [hvc, ugt_one hc]; decide) h2
      simp only [ballot_block_1349_fallthrough_stack, ballot_block_1349_fallthrough_memory] at h3
      obtain ⟨_, -, h4⟩ := ballot_block_1372_taken hF (by rd_ov) (by rw [hbd]; decide) h3
      simp only [ballot_block_1372_taken_stack] at h4
      obtain ⟨_, -, h5⟩ := ballot_block_1390 hF (by rd_ov) (holds_writeWord m1.1 0 2)
        (size_wordBytes _) h4
      simp only [ballot_block_1390_stack, ballot_block_1390_memory, hvc] at h5
      have h6 := ballot_block_1412 hF (by rd_ov) h5
      simp only [ballot_block_1412_stack, one_add_ofNat] at h6
      exact ⟨(i + 1, writeWord (writeWord m 0 2) 0 2), _, ⟨by simp only; omega,
        m1.writeWord (a := 0) _ (by decide)⟩, by simp only [stk, wpAux_take _ _ hc]; exact h6⟩
    · obtain ⟨_, -, h3⟩ := ballot_block_1349_taken hF (by rd_ov)
        (holds_writeWord hm.1 0 2) (size_wordBytes _)
        (by rw [hvc, ugt_zero (Nat.le_of_not_lt hc)]; decide) h2
      simp only [ballot_block_1349_taken_stack, ballot_block_1349_taken_memory] at h3
      have h6 := ballot_block_1412 hF (by rd_ov) h3
      simp only [ballot_block_1412_stack, one_add_ofNat] at h6
      exact ⟨(i + 1, writeWord m 0 2), _, ⟨by simp only; omega, m1⟩,
        by simp only [stk, wpAux_skip _ _ hc]; exact h6⟩
  obtain ⟨⟨i, m⟩, C', ⟨hi, hm'⟩, h1⟩ := RD.whileLoopCarry 1319 1420 Inv stk (fun a => a.2) stk
    hexit hbody (wpLen s) (0, mem) ⟨by simp, hm⟩ C (by simp only [stk]; exact h)
  simp only [stk] at h1
  have h2 := ballot_block_1420 hF hret h1
  simp only [ballot_block_1420_stack, Nat.add_zero] at h2 hi
  rw [hi] at h2
  exact ⟨m, _, hm', h2⟩

theorem ballotX_winningProposal (hreach : AtEntry fork msg state substate g 264) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (wpResult (ownStorage (startFrame msg state substate g)))) := by
  obtain ⟨_, h⟩ := hreach
  have h1 := ballot_block_1315 hF (by rd_ov) (ballot_block_264 hF (by rd_ov) h)
  obtain ⟨_, _, hm, h2⟩ := wpLoopRun hF (ret := 272) (by jump_dest) (by simp)
    memOk_solcFreePtrMem h1
  exact return272 hF hm h2 (by simp)

end Runs

/-! ## Refinement -/

theorem ballotDispatch_winningProposal {cd : ByteArray}
    (hsel : (winningProposalSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some winningProposalTransition := by
  have hcd : cd.extract 0 4 = winningProposalSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

theorem ballotDecode_winningProposal {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (winningProposalTransition.params.map Param.name)
      (transitionSignature winningProposalTransition).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- `winningProposal()` refines its transition. -/
theorem ballotWinningProposalBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256)
    (hsel : selIs msg winningProposalSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachWinningProposal hF (state := state) (substate := substate) hcode held
    hwv hsize hsel
  obtain ⟨_, hbody⟩ := wpBodyReturns (imms := ∅) (evm := startFrame msg state substate g)
    (L := ∅) hwv (by simp)
  exact (ballotX_winningProposal hF hreach).reEquivExecution (ballotDispatch_winningProposal hsel)
    (ballotDecode_winningProposal (selIs_size rfl hsel)) hbody
    (returnEquiv_of_encode (uint256ReturnEncoding _))

end Ballot
