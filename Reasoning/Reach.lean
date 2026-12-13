import Stele.Refine
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Proofs.Evm.Step
import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
import EthLib.Execution.Proofs.Evm.Logic.Reach
import EthLib.Execution.Proofs.Evm.Instructions.ControlFlow
import EthLib.Execution.Proofs.Evm.Instructions.StackOnly
import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
import EthLib.Execution.Proofs.Evm.Instructions.Return
import EthLib.Execution.Proofs.Evm.Instructions.AccountData
import EthLib.Execution.Proofs.Evm.Instructions.Storage
import EthLib.Execution.Proofs.Evm.Machine.Memory
import EthLib.Execution.Proofs.Evm.Instructions.LogData
import EthLib.Execution.Proofs.Evm.Logic.Route
import EthLib.Execution.Proofs.Evm.Logic.Call
import EthLib.Execution.Proofs.Evm.Call.MessageCall

/-!
# Reach — the `RD` reach-cursor over EthLib's frame loop

`RD fork code msg g e0 pc stk mem rdata st C` says that the run of the frame `e0` (the loop
`runFrame` of EthLib, with the bound `msg.gas` that `EVM.Ξ` uses) either ends `unconstrained`
(out of gas, or an error that aborts the run), or equals the run of a frame `e` that is
*pinned* at the cursor: code `code`, message `msg`, program counter `pc`, stack `stk`,
memory `mem`, return data `rdata`, transaction state `st`, running with no error, and gas
`g - C` with `C ≤ g`.

The per-opcode combinators `RD.<op>` move the cursor across one instruction, adding its cost to
`C`. Terminals (`RDret`, `RDrev`, `RDstatic`, `RDinvalid`) record how the whole run ends, and the
`reEquiv*` eliminators turn them into `runtimeRefinementFor` cases.

The meter is EthLib's single counter `Nat`, the meter of every fork up to Glamsterdam, and the
one EthLib's own program logic proves at.
-/

namespace Reasoning.Reach

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Stele (unconstrained)
open GasCosts

variable {fork : Fork}

/-! ## The run of a frame -/

/-- The run of a frame to its end, by EthLib's loop with no observer, under the bound `bound` on
    the gas of the messages it sends.  A frame holding more than `bound` is not run. -/
def run (fork : Fork) (bound : Nat) (e : Evm fork Nat) : Except EvmError (Evm fork Nat) :=
  if h : GasMeter.gasHeld e.gas ≤ bound then
    runFrame (step fork) (step_decreases fork) bound (EVM.runChild fork bound) e h
  else .error .outOfGas

theorem run_eq {bound : Nat} {e : Evm fork Nat} (h : GasMeter.gasHeld e.gas ≤ bound) :
    run fork bound e = runFrame (step fork) (step_decreases fork) bound (EVM.runChild fork bound) e h := by
  simp [run, h]

/-- `EVM.Ξ` at the `Nat` meter is the run of the frame the message starts with. -/
theorem Ξ_eq_run (message : Message fork) (state : TransactionState) (substate : Substate)
    (g : Nat) (held : GasMeter.gasHeld g ≤ message.gas) :
    EVM.Ξ fork message state substate g held =
      run fork message.gas (startFrame message state substate g) := by
  rw [run_eq (e := startFrame message state substate g) held]
  rfl

/-- A step that gives the next frame: the run goes on from it. -/
theorem run_of_step_next {bound : Nat} {e e' : Evm fork Nat} (hb : e.gas ≤ bound)
    (hrun : e.running = true) (hs : step fork e = .ok (.next e')) :
    run fork bound e = run fork bound e' := by
  have hle : e'.gas ≤ e.gas := Logic.Step.gasHeld_le (Logic.Step.next hrun hs)
  rw [run_eq (e := e) hb, run_eq (e := e') (Nat.le_trans hle hb)]
  exact runFrame_of_step_eq_next hrun hs

/-- A step that fails without aborting: the run ends in the exceptional halt of the frame. -/
theorem run_of_step_error {bound : Nat} {e : Evm fork Nat} {err : EvmError} (hb : e.gas ≤ bound)
    (hrun : e.running = true) (hs : step fork e = .error err) (hab : err.aborts = false) :
    run fork bound e = .ok (exceptionalHalt e err) := by
  rw [run_eq (e := e) hb]
  exact runFrame_of_step_eq_error hrun hs hab

/-- A step that fails with an error that aborts: the whole run fails with it. -/
theorem run_of_step_abort {bound : Nat} {e : Evm fork Nat} {err : EvmError} (hb : e.gas ≤ bound)
    (hrun : e.running = true) (hs : step fork e = .error err) (hab : err.aborts = true) :
    run fork bound e = .error err := by
  rw [run_eq (e := e) hb]
  exact runFrame_of_step_eq_abort hrun hs hab

/-- A stopped frame is its own run. -/
theorem run_of_stopped {bound : Nat} {e : Evm fork Nat} (hb : e.gas ≤ bound)
    (hstop : e.running = false) : run fork bound e = .ok e := by
  rw [run_eq (e := e) hb]
  exact runFrame_of_running_eq_false hstop

/-! ## Cursors -/

/-- A transaction state without its EIP-7928 read records (`accountReads`, `storageReads`).
    Reads are recorded by every access, at every fork, and no refinement observes them, so the
    cursor pins the state only up to them. -/
def dropReads (st : TransactionState) : TransactionState :=
  { st with accountReads := ∅, storageReads := ∅ }

@[simp] theorem dropReads_recordStorageRead (st : TransactionState) (a : Address) (k : Bytes32) :
    dropReads (st.recordStorageRead a k) = dropReads st := rfl

@[simp] theorem dropReads_recordAccountRead (st : TransactionState) (a : Address) :
    dropReads (st.recordAccountRead a) = dropReads st := rfl

@[simp] theorem dropReads_dropReads (st : TransactionState) : dropReads (dropReads st) = dropReads st :=
  rfl

theorem getStorage_dropReads (st : TransactionState) (a : Address) (k : Bytes32) :
    (dropReads st).getStorage a k = st.getStorage a k := rfl

theorem getTransientStorage_dropReads (st : TransactionState) (a : Address) (k : Bytes32) :
    (dropReads st).getTransientStorage a k = st.getTransientStorage a k := rfl

/-- States equal up to reads read the same storage. -/
theorem getStorage_of_dropReads {a b : TransactionState} (h : dropReads a = dropReads b)
    (addr : Address) (k : Bytes32) : a.getStorage addr k = b.getStorage addr k := by
  rw [← getStorage_dropReads a, h, getStorage_dropReads]

theorem getTransientStorage_of_dropReads {a b : TransactionState} (h : dropReads a = dropReads b)
    (addr : Address) (k : Bytes32) : a.getTransientStorage addr k = b.getTransientStorage addr k := by
  rw [← getTransientStorage_dropReads a, h, getTransientStorage_dropReads]

theorem getAccount_dropReads (st : TransactionState) (a : Address) :
    (dropReads st).getAccount a = st.getAccount a := rfl

theorem getAccount_of_dropReads {a b : TransactionState} (h : dropReads a = dropReads b)
    (addr : Address) : a.getAccount addr = b.getAccount addr := by
  rw [← getAccount_dropReads a, h, getAccount_dropReads]

/-- States equal up to reads are equivalent for every refinement. -/
theorem stateEquiv_of_dropReads {a b : TransactionState} (h : dropReads a = dropReads b) :
    EVM.StateEquiv a b where
  accounts x := by have := congrArg (fun s : TransactionState => s.getAccountOptional x) h; exact this
  storage x k := by have := congrArg (fun s : TransactionState => s.getStorage x k) h; exact this
  original x k := by have := congrArg (fun s : TransactionState => s.getStorageOriginal x k) h; exact this
  code x := by have := congrArg (fun s : TransactionState => s.getCode x) h; exact this
  transient x k := by have := congrArg (fun s : TransactionState => s.getTransientStorage x k) h; exact this
  created := by have := congrArg (fun s : TransactionState => s.createdAccounts) h; exact this

/-- The opcode at `pc` of `code`, at `fork`; none past the end of the code. -/
def opAt (fork : Fork) (code : ByteArray) (pc : Nat) : Option Op :=
  if h : pc < code.size then Op.ofByte fork code[pc] else none

/-- An opcode decodes only from the fork that adds it. -/
theorem since_le_of_opAt {code : ByteArray} {pc : Nat} {op : Op} (h : opAt fork code pc = some op) :
    op.since ≤ fork := by
  unfold opAt at h
  split at h
  · simp only [Op.ofByte, Option.filter_eq_some_iff] at h
    exact of_decide_eq_true h.2
  · cases h

theorem lt_size_of_opAt {code : ByteArray} {pc : Nat} {op : Op} (h : opAt fork code pc = some op) :
    pc < code.size := by
  unfold opAt at h
  split at h
  · assumption
  · cases h

theorem ofByte_of_opAt {code : ByteArray} {pc : Nat} {op : Op} (h : opAt fork code pc = some op) :
    Op.ofByte fork (code[pc]'(lt_size_of_opAt h)) = some op := by
  unfold opAt at h
  split at h
  · exact h
  · cases h

/-- An opcode decoded at a fork decodes at every later fork. -/
theorem opAt_mono {F : Fork} {code : ByteArray} {pc : Nat} {op : Op} (hF : F ≤ fork)
    (h : opAt F code pc = some op) : opAt fork code pc = some op := by
  have hlt := lt_size_of_opAt h
  have hb := ofByte_of_opAt h
  simp only [Op.ofByte, Option.filter_eq_some_iff, decide_eq_true_eq] at hb
  simp only [opAt, dite_eq_left hlt, Op.ofByte, Option.filter_eq_some_iff, decide_eq_true_eq]
  exact ⟨hb.1, Nat.le_trans hb.2 hF⟩

/-- A running frame with no error, pinned at a cursor (all its fields but the gas and the
    substate).  The substate is not pinned: warm/cold access sets and logs ride along. -/
structure Pinned (code : ByteArray) (msg : Message fork) (pc : Nat) (stk : List U256)
    (mem rdata : ByteArray) (st : TransactionState) (e : Evm fork Nat) : Prop where
  hCode : e.code = code
  hJumps : e.validJumpDestinations = validJumpDestinations code
  hMessage : e.message = msg
  hPc : e.pc = pc
  hStack : e.stack.val = stk
  hMemory : e.memory = mem
  hReturnData : e.returnData = rdata
  hState : dropReads e.state = dropReads st
  hRunning : e.running = true
  hError : e.error = none
  hOutput : e.output = .empty

/-- The reach-cursor: the run of `e0` is unconstrained, or is the run of a frame pinned at the
    cursor with gas `g - C`. -/
def RD (fork : Fork) (code : ByteArray) (msg : Message fork) (g : Nat) (e0 : Evm fork Nat)
    (pc : Nat) (stk : List U256) (mem rdata : ByteArray) (st : TransactionState) (C : Nat) :
    Prop :=
  unconstrained (run fork msg.gas e0)
  ∨ ∃ e : Evm fork Nat, run fork msg.gas e0 = run fork msg.gas e
      ∧ Pinned code msg pc stk mem rdata st e ∧ e.gas = g - C ∧ C ≤ g ∧ g ≤ msg.gas

/-- The cursor's fields as one record. -/
structure Cursor where
  pc : Nat
  stack : List U256
  mem : ByteArray
  rdata : ByteArray
  state : TransactionState

/-- `RD` indexed by a `Cursor`. -/
def RDc (fork : Fork) (code : ByteArray) (msg : Message fork) (g : Nat) (e0 : Evm fork Nat)
    (cur : Cursor) (C : Nat) : Prop :=
  RD fork code msg g e0 cur.pc cur.stack cur.mem cur.rdata cur.state C

section Basic

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {stk : List U256} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- Open the fold at a reached frame. -/
theorem RD.start {e : Evm fork Nat} (hrun : run fork msg.gas e0 = run fork msg.gas e)
    (hp : Pinned code msg pc stk mem rdata st e) (hgas : e.gas = g - C) (hC : C ≤ g)
    (hg : g ≤ msg.gas) :
    RD fork code msg g e0 pc stk mem rdata st C :=
  Or.inr ⟨e, hrun, hp, hgas, hC, hg⟩

/-- Open the fold at the frame that a message starts with: pc 0, an empty stack, memory and return
    data, all of the gas. -/
theorem RD.initState {state : TransactionState} {substate : Substate}
    (hcode : msg.code = code) (hg : g ≤ msg.gas) :
    RD fork code msg g (startFrame msg state substate g) 0 [] .empty .empty state 0 := by
  subst hcode
  refine RD.start rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ (Nat.zero_le _) hg
  simp [startFrame]

theorem RD.pack (h : RD fork code msg g e0 pc stk mem rdata st C) :
    ∃ C', RD fork code msg g e0 pc stk mem rdata st C' :=
  ⟨C, h⟩

theorem RD.normalizePC {pc' : Nat} (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hpc : pc = pc') : RD fork code msg g e0 pc' stk mem rdata st C := hpc ▸ h

theorem RD.normalizeCounters {C' : Nat} (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hC : C = C') : RD fork code msg g e0 pc stk mem rdata st C' := hC ▸ h

/-- Rewrite the cursor's carried fields by equations. -/
theorem RD.congr {pc' : Nat} {stk' : List U256} {mem' rdata' : ByteArray} {st' : TransactionState}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hpc : pc = pc') (hstk : stk = stk') (hmem : mem = mem') (hrd : rdata = rdata')
    (hst : st = st') : RD fork code msg g e0 pc' stk' mem' rdata' st' C := by
  subst hpc hstk hmem hrd hst; exact h

/-! ## Generic steppers -/

/-- One instruction that runs out of gas below `cost`; else it steps to a frame pinned at the
    next cursor with `cost` less gas, or fails with an error that aborts the run. -/
theorem RD.advance {cost : Nat} {pc' : Nat} {stk' : List U256} {mem' rdata' : ByteArray}
    {st' : TransactionState}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hstep : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e → e.gas = g - C →
      (e.gas < cost → step fork e = .error .outOfGas) ∧
      (cost ≤ e.gas →
        (∃ e', step fork e = .ok (.next e') ∧
          Pinned code msg pc' stk' mem' rdata' st' e' ∧ e'.gas = e.gas - cost) ∨
        (∃ err, step fork e = .error err ∧ err.aborts = true))) :
    RD fork code msg g e0 pc' stk' mem' rdata' st' (C + cost) := by
  rcases h with hu | ⟨e, hrun, hp, hgas, hC, hg⟩
  · exact Or.inl hu
  have hb : e.gas ≤ msg.gas := by omega
  obtain ⟨hoog, hok⟩ := hstep e hp hgas
  by_cases gg : g < C + cost
  · left
    left
    refine ⟨exceptionalHalt e .outOfGas, ?_, rfl⟩
    rw [hrun, run_of_step_error hb hp.hRunning (hoog (by omega)) rfl]
  · rcases hok (by omega) with ⟨e', hs, hp', hgas'⟩ | ⟨err, hs, hab⟩
    · exact Or.inr ⟨e', hrun.trans (run_of_step_next hb hp.hRunning hs), hp',
        by rw [hgas', hgas]; omega, by omega, hg⟩
    · left
      right
      exact ⟨err, by rw [hrun, run_of_step_abort hb hp.hRunning hs hab], hab⟩

/-- The step of a pinned frame runs the instruction of its opcode. -/
theorem step_of_pinned {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    {e : Evm fork Nat} (hp : Pinned code msg pc stk mem rdata st e)
    (hdec : opAt fork code pc = some op) (hrun : instruction fork op = some run) :
    step fork e = .next <$> run e := by
  have hlt : e.pc < e.code.size := by rw [hp.hPc, hp.hCode]; exact lt_size_of_opAt hdec
  have hdec' : Op.ofByte fork e.code[e.pc] = some op := by
    have := ofByte_of_opAt hdec
    simp only [hp.hPc, hp.hCode]
    exact this
  exact step_of_instruction hlt hdec' hrun

/-- An instruction whose run on a pinned frame is a charge of `cost` mapped to the next frame —
    the shape of EthLib's `*Step_cons` lemmas. -/
theorem RD.charged {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {cost : Nat}
    {pc' : Nat} {stk' : List U256} {mem' rdata' : ByteArray} {st' : TransactionState}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some op) (hrun : instruction fork op = some run)
    (heq : ∀ e, Pinned code msg pc stk mem rdata st e → e.gas = g - C →
      ∃ f : Nat → Evm fork Nat, run e = (GasMeter.charge e.gas cost).map f ∧
        ∀ gas, gas = e.gas - cost →
          Pinned code msg pc' stk' mem' rdata' st' (f gas) ∧ (f gas).gas = gas) :
    RD fork code msg g e0 pc' stk' mem' rdata' st' (C + cost) := by
  refine RD.advance h fun e hp hgas => ?_
  have hs := step_of_pinned hp hdec hrun
  obtain ⟨f, hf, hpost⟩ := heq e hp hgas
  rw [hf] at hs
  constructor
  · intro hlt'
    rw [hs]
    simp [GasMeter.charge, hlt', Except.map, Functor.map]
  · intro hle
    have hc : GasMeter.charge e.gas cost = .ok (e.gas - cost) := by
      simp [GasMeter.charge, Nat.not_lt.mpr hle]
    refine Or.inl ⟨f (e.gas - cost), ?_, (hpost _ rfl).1, (hpost _ rfl).2⟩
    rw [hs, hc]
    rfl

/-- The most general stepper: the run of each pinned frame is unconstrained, or is the run of a
    frame pinned at the next cursor holding at most its gas.  The new counter is existential:
    it serves instructions whose price depends on what the cursor does not pin (the warm/cold
    access sets of the substate). -/
theorem RD.exists_next {pc' : Nat} {stk' : List U256} {mem' rdata' : ByteArray}
    {st' : TransactionState}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hstep : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e → e.gas = g - C →
      e.gas ≤ msg.gas →
      unconstrained (run fork msg.gas e) ∨
      ∃ e', run fork msg.gas e = run fork msg.gas e' ∧
        Pinned code msg pc' stk' mem' rdata' st' e' ∧ e'.gas ≤ e.gas) :
    ∃ C', C ≤ C' ∧ RD fork code msg g e0 pc' stk' mem' rdata' st' C' := by
  rcases h with hu | ⟨e, hrun, hp, hgas, hC, hg⟩
  · exact ⟨C, Nat.le_refl C, Or.inl hu⟩
  rcases hstep e hp hgas (by omega) with hu | ⟨e', hrun', hp', hle⟩
  · exact ⟨C, Nat.le_refl C, Or.inl (by rw [hrun]; exact hu)⟩
  · exact ⟨g - e'.gas, by omega, Or.inr ⟨e', hrun.trans hrun', hp', by omega, by omega, hg⟩⟩

/-- A step to the next frame, as a fact about runs. -/
theorem run_next_of_step {e e' : Evm fork Nat} (hb : e.gas ≤ msg.gas) (hrun : e.running = true)
    (hs : step fork e = .ok (.next e')) :
    run fork msg.gas e = run fork msg.gas e' ∧ e'.gas ≤ e.gas :=
  ⟨run_of_step_next hb hrun hs, Logic.Step.gasHeld_le (Logic.Step.next hrun hs)⟩

end Basic

/-- Discharge a stepper's stack-depth bound: reduce concrete `length`s then `omega` (which also
    picks up a variable tail's bound from context). -/
macro "rd_ov" : tactic =>
  `(tactic| first | (simp only [List.length_cons, List.length_nil]; omega) | omega | simp)

/-- Discharge `opAt fork code pc = some op` for concrete code and pc, given `hF : F ≤ fork` for a
    concrete fork `F`: evaluate the decode at `F` in the kernel and lift it (`opAt_mono`). -/
syntax "op_at " term : tactic
macro_rules
  | `(tactic| op_at $hF) => `(tactic| exact opAt_mono $hF (by decide +kernel))

/-- Term form of the `op_at` tactic, for a stepper's decode argument. -/
syntax "op_at " term:max : term
macro_rules
  | `(op_at $hF) => `(opAt_mono $hF (by decide +kernel))

/-- `instruction fork op` for a concrete opcode, by unfolding the table. -/
macro "instr_table" : tactic =>
  `(tactic| simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;> rfl)

/-- The post-frame of a charged instruction is pinned: each field is the old one, or given. -/
syntax "pinned_post " term : tactic
macro_rules
  | `(tactic| pinned_post $cons) =>
    `(tactic| (intro e hp _; exact ⟨_, $cons hp.hStack, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp, by simp [hp.hMemory],
        hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩))

section Ops

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-! ## Stack-only instructions -/

/-- A one-operand instruction `unaryOp cost f`. -/
theorem RD.unop {op : Op} {cost : Nat} {f : U256 → U256} {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some op) (hins : instruction (Meter := Nat) fork op = some (unaryOp cost f)) :
    RD fork code msg g e0 (pc + 1) (f a :: t) mem rdata st (C + cost) :=
  RD.charged h hdec hins (by pinned_post unaryOp_cons)

/-- A two-operand instruction `binaryOp cost f`. -/
theorem RD.binop {op : Op} {cost : Nat} {f : U256 → U256 → U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some op) (hins : instruction (Meter := Nat) fork op = some (binaryOp cost f)) :
    RD fork code msg g e0 (pc + 1) (f a b :: t) mem rdata st (C + cost) :=
  RD.charged h hdec hins (by pinned_post binaryOp_cons)

/-- A three-operand instruction `ternaryOp cost f`. -/
theorem RD.triop {op : Op} {cost : Nat} {f : U256 → U256 → U256 → U256} {a b c : U256}
    {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some op) (hins : instruction (Meter := Nat) fork op = some (ternaryOp cost f)) :
    RD fork code msg g e0 (pc + 1) (f a b c :: t) mem rdata st (C + cost) :=
  RD.charged h hdec hins (by pinned_post ternaryOp_cons)

/-! ### Named stack-only instructions

The first operand is the top of the stack, as in EthLib's `binaryOp`. -/

theorem RD.add {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .add) :
    RD fork code msg g e0 (pc + 1) ((a + b) :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.mul {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mul) :
    RD fork code msg g e0 (pc + 1) (a * b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.sub {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sub) :
    RD fork code msg g e0 (pc + 1) ((a - b) :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.div {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .div) :
    RD fork code msg g e0 (pc + 1) (div a b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.sdiv {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sdiv) :
    RD fork code msg g e0 (pc + 1) (sdiv a b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.mod {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mod) :
    RD fork code msg g e0 (pc + 1) (mod a b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.smod {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .smod) :
    RD fork code msg g e0 (pc + 1) (smod a b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.signextend {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .signextend) :
    RD fork code msg g e0 (pc + 1) (signextend a b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.lt {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .lt) :
    RD fork code msg g e0 (pc + 1) (lessThan a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.gt {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .gt) :
    RD fork code msg g e0 (pc + 1) (greaterThan a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.slt {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .slt) :
    RD fork code msg g e0 (pc + 1) (signedLessThan a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.sgt {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sgt) :
    RD fork code msg g e0 (pc + 1) (signedGreaterThan a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.eq {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .eq) :
    RD fork code msg g e0 (pc + 1) (equal a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.and {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .and) :
    RD fork code msg g e0 (pc + 1) (bitwiseAnd a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.or {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .or) :
    RD fork code msg g e0 (pc + 1) (bitwiseOr a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.xor {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .xor) :
    RD fork code msg g e0 (pc + 1) (bitwiseXor a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.byte {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .byte) :
    RD fork code msg g e0 (pc + 1) (getByte a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.shl {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .shl) :
    RD fork code msg g e0 (pc + 1) (bitwiseShl a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.shr {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .shr) :
    RD fork code msg g e0 (pc + 1) (bitwiseShr a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.sar {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sar) :
    RD fork code msg g e0 (pc + 1) (bitwiseSar a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.iszero {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .iszero) :
    RD fork code msg g e0 (pc + 1) (isZero a :: t) mem rdata st (C + 3) :=
  RD.unop h hdec (by instr_table)

theorem RD.not {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .not) :
    RD fork code msg g e0 (pc + 1) (bitwiseNot a :: t) mem rdata st (C + 3) :=
  RD.unop h hdec (by instr_table)

theorem RD.clz {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .clz) :
    RD fork code msg g e0 (pc + 1) (countLeadingZeros a :: t) mem rdata st (C + 5) :=
  RD.unop h hdec (by instr_table)

theorem RD.addmod {a b c : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .addmod) :
    RD fork code msg g e0 (pc + 1) (addmod a b c :: t) mem rdata st (C + 8) :=
  RD.triop h hdec (by instr_table)

theorem RD.mulmod {a b c : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mulmod) :
    RD fork code msg g e0 (pc + 1) (mulmod a b c :: t) mem rdata st (C + 8) :=
  RD.triop h hdec (by instr_table)

/-! ### Memory growth -/

/-- Memory after growing to hold `ranges` (EthLib's `chargeGasAndMemory`). -/
def grow (mem : ByteArray) (ranges : List (U256 × U256)) : ByteArray :=
  memoryExtend mem (extendMemory mem.size ranges).expandBy

/-- The gas price of growing memory to hold `ranges`. -/
def growCost (mem : ByteArray) (ranges : List (U256 × U256)) : Nat :=
  (extendMemory mem.size ranges).cost

/-- A stack with room for one more word. -/
theorem room_of {e : Evm fork Nat} {stk : List U256} (hs : e.stack.val = stk)
    (hov : stk.length + 1 ≤ 1024) : e.stack.val.length < STACK_LIMIT := by
  rw [hs]; simp only [STACK_LIMIT]; omega

/-! ### Pushes, duplicates, swaps and pops -/

theorem RD.pop {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .pop) :
    RD fork code msg g e0 (pc + 1) t mem rdata st (C + 2) :=
  RD.charged h hdec (by instr_table) (by pinned_post popStep_cons)

/-- PUSHn, for every width `n` from 0 to 32: push the next `n` bytes of code. -/
theorem RD.push {n : Fin 33} {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push n)) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + (1 + n.val)) (pushData code pc n :: stk) mem rdata st
      (C + if n.val = 0 then 2 else 3) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, pushN_of_length_lt (room_of hp.hStack hov), fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hStack, hp.hCode, hp.hPc],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- PUSHn with `n ≥ 1`, with its immediate given as `argv`. -/
theorem RD.pushConst {n : Fin 33} {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push n)) (hn : n.val ≠ 0)
    (harg : pushData code pc n = argv) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + (1 + n.val)) (argv :: stk) mem rdata st (C + 3) := by
  have := RD.push h hdec hov
  simp only [hn, ite_false, harg] at this
  exact this

/-- PUSH0 pushes zero (EIP-3855). -/
theorem RD.push0 {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 0)) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (0 :: stk) mem rdata st (C + 2) := by
  have := RD.push h hdec hov
  have h0 : pushData code pc 0 = 0 := by
    have hl : bufferRead code (pc + 1) 0 = [] :=
      List.eq_nil_of_length_eq_zero (bufferRead_length _ _ _)
    unfold pushData; rw [hl]; rfl
  simp only [Fin.isValue, Fin.val_zero, ite_true, Nat.add_zero, h0] at this
  exact this

/-- DUP(n + 1): copy the word at depth `n`. -/
theorem RD.dup (n : Fin 16) {x : U256} {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.dup n)) (hx : stk[n.val]? = some x)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x :: stk) mem rdata st (C + 3) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, dupN_of_getElem? (by rw [hp.hStack]; exact hx) (room_of hp.hStack hov), fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hStack],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- SWAP(n + 1): exchange the top with the word at depth `n + 1`. -/
theorem RD.swap (n : Fin 16) {top x : U256} {rest : List U256}
    (h : RD fork code msg g e0 pc (top :: rest) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap n)) (hx : rest[n.val]? = some x) :
    RD fork code msg g e0 (pc + 1) (x :: rest.set n.val top) mem rdata st (C + 3) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, swapN_of_getElem? hp.hStack hx, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-! ### Control flow -/

theorem RD.jumpdest {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .jumpdest) :
    RD fork code msg g e0 (pc + 1) stk mem rdata st (C + 1) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpdestStep_eq e, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hStack],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- JUMP to a valid destination, as a charge. -/
theorem jumpStep_charged {e : Evm fork Nat} {d : U256} {rest : List U256}
    (h : e.stack.val = d :: rest)
    (valid : isValidJumpDest e.validJumpDestinations d.toNat = true) :
    jumpStep e = (GasMeter.charge e.gas OPCODE_JUMP).map fun gas =>
      { e with
        stack := ⟨rest, by have := e.stack.property; rw [h, List.length_cons] at this; omega⟩,
        gas, pc := d.toNat } := by
  have hstack : e.stack = ⟨d :: rest, h ▸ e.stack.property⟩ := Subtype.ext h
  simp only [jumpStep, popWord, chargeGas, hstack, Stack.pop]
  rcases hc : GasMeter.charge e.gas OPCODE_JUMP with _ | _ <;>
    simp [hc, valid, bind, Except.bind, pure, Except.pure, Except.map]

/-- JUMPI with a nonzero condition, to a valid destination, as a charge. -/
theorem jumpiStep_charged {e : Evm fork Nat} {d b : U256} {rest : List U256}
    (h : e.stack.val = d :: b :: rest) (hb : b ≠ 0)
    (valid : isValidJumpDest e.validJumpDestinations d.toNat = true) :
    jumpiStep e = (GasMeter.charge e.gas OPCODE_JUMPI).map fun gas =>
      { e with
        stack := ⟨rest, by
          have := e.stack.property; rw [h, List.length_cons, List.length_cons] at this; omega⟩,
        gas, pc := d.toNat } := by
  have hstack : e.stack = ⟨d :: b :: rest, h ▸ e.stack.property⟩ := Subtype.ext h
  have nz : ¬b = 0#256 := hb
  simp only [jumpiStep, popWord, chargeGas, hstack, Stack.pop]
  rcases hc : GasMeter.charge e.gas OPCODE_JUMPI with _ | _ <;>
    simp [hc, valid, nz, bind, Except.bind, pure, Except.pure, Except.map]

/-- JUMP to a destination that is a JUMPDEST of the code. -/
theorem RD.jump {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .jump)
    (hjd : isValidJumpDest (validJumpDestinations code) a.toNat = true) :
    RD fork code msg g e0 a.toNat t mem rdata st (C + 8) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpStep_charged hp.hStack (by rw [hp.hJumps]; exact hjd), fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, rfl, rfl,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- JUMPI **taken** (condition `b ≠ 0`) to a valid destination `a`. -/
theorem RD.jumpiT {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .jumpi) (hb : b ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) a.toNat = true) :
    RD fork code msg g e0 a.toNat t mem rdata st (C + 10) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpiStep_charged hp.hStack hb (by rw [hp.hJumps]; exact hjd), fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, rfl, rfl,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- JUMPI **not taken** (condition `b = 0`): falls through to `pc + 1`. -/
theorem RD.jumpiNT {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .jumpi) (hb : b = 0) :
    RD fork code msg g e0 (pc + 1) t mem rdata st (C + 10) := by
  subst hb
  exact RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpiStep_zero hp.hStack, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-! ### EXP and KECCAK256 -/

theorem RD.exp {a b : U256} {t : List U256} (hfork : fork ≥ .spuriousDragon)
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .exp) :
    RD fork code msg g e0 (pc + 1) (exp a b :: t) mem rdata st
      (C + (10 + 50 * exponentBytes b)) :=
  RD.charged h hdec (by instr_table) (by pinned_post (expStep_cons hfork))

theorem RD.keccak256 {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .keccak256) :
    RD fork code msg g e0 (pc + 1)
      (keccak (memoryReadBytes (grow mem [(a, b)]) a.toNat b.toNat) :: t)
      (grow mem [(a, b)]) rdata st (C + (keccak256Cost b + growCost mem [(a, b)])) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    have hq := keccak256Step_cons hp.hStack
    rw [hp.hMemory] at hq
    exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-! ### Memory words -/

theorem RD.genMload {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mload) :
    RD fork code msg g e0 (pc + 1)
      (loadWord (memoryReadBytes (grow mem [(a, 32)]) a.toNat 32) 0 32 :: t)
      (grow mem [(a, 32)]) rdata st (C + (3 + growCost mem [(a, 32)])) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    have hq := mloadStep_cons hp.hStack
    rw [hp.hMemory] at hq
    exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.genMstore {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mstore) :
    RD fork code msg g e0 (pc + 1) t
      (memoryWrite (grow mem [(a, 32)]) a.toNat (wordBytes b)) rdata st
      (C + (3 + growCost mem [(a, 32)])) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    have hq := mstoreStep_cons hp.hStack
    rw [hp.hMemory] at hq
    exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.genMstore8 {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mstore8) :
    RD fork code msg g e0 (pc + 1) t
      (memoryWrite (grow mem [(a, 1)]) a.toNat ⟨#[UInt8.ofNat b.toNat]⟩) rdata st
      (C + (3 + growCost mem [(a, 1)])) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    have hq := mstore8Step_cons hp.hStack
    rw [hp.hMemory] at hq
    exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.calldataload {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .calldataload) :
    RD fork code msg g e0 (pc + 1) (loadWord msg.data a.toNat 32 :: t) mem rdata st (C + 3) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, calldataloadStep_cons hp.hStack, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hMessage],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-! ### Reads of the frame -/

/-- An instruction `readFrame cost value` whose value, on a pinned frame, is `v`. -/
theorem RD.read {op : Op} {cost : Nat} {value : Evm fork Nat → U256} {v : U256}
    {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some op)
    (hins : instruction (Meter := Nat) fork op = some (readFrame cost value))
    (hval : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e → e.gas = g - C →
      value { e with gas := e.gas - cost } = v)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (v :: stk) mem rdata st (C + cost) :=
  RD.charged h hdec hins fun e hp hgas =>
    ⟨_, readFrame_of_length_lt (room_of hp.hStack hov), fun gas hgas' =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc],
        by subst hgas'; simp [hp.hStack, hval e hp hgas],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.callvalue {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .callvalue) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (msg.value :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.caller {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .caller) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (msg.caller.toU256 :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.address {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .address) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (msg.currentTarget.toU256 :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.origin {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .origin) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (msg.txEnv.origin.toU256 :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.coinbase {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .coinbase) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (msg.blockEnv.coinbase.toU256 :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.timestamp {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .timestamp) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (msg.blockEnv.timestamp :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.calldatasize {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .calldatasize) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 msg.data.size :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.codesize {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .codesize) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 code.size :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.returndatasize {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .returndatasize) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 rdata.size :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov

theorem RD.msize {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .msize) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 mem.size :: stk) mem rdata st (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp _ => by
    simp [hp.hMessage, hp.hCode, hp.hReturnData, hp.hMemory, hp.hPc]) hov


/-- GAS pushes the gas left after its own price. -/
theorem RD.gas {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .gas) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 (g - (C + 2)) :: stk) mem rdata st
      (C + 2) :=
  RD.read h hdec (by instr_table) (fun e hp hgas => by
    simp [GasMeter.gasLeft, hgas, Nat.sub_sub]) hov

/-- CHAINID (from Istanbul). -/
theorem RD.chainid {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .chainid) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 msg.blockEnv.chainId.toNat :: stk) mem
      rdata st (C + 2) := by
  have hfork : (.istanbul : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.read h hdec (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, hfork, HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;> rfl) (fun e hp _ => by simp [hp.hMessage]) hov

/-- PREVRANDAO (from Paris). -/
theorem RD.prevrandao {stk : List U256} (hfork : .paris ≤ fork)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .prevrandao) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (U256.fromBeBytes (msg.blockEnv.prevRandao hfork) :: stk) mem
      rdata st (C + 2) :=
  RD.read h hdec (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, hfork, HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;> rfl) (fun e hp _ => by simp [hp.hMessage]) hov

end Ops

/-! ## Terminals -/

/-- The run of `e0` is unconstrained, or ends in a frame with `P`. -/
def RDend (fork : Fork) (msg : Message fork) (e0 : Evm fork Nat) (P : Evm fork Nat → Prop) :
    Prop :=
  unconstrained (run fork msg.gas e0) ∨ ∃ r, run fork msg.gas e0 = .ok r ∧ P r

/-- Halting success with output `o` and final state `st`. -/
def RDret (fork : Fork) (msg : Message fork) (e0 : Evm fork Nat) (st : TransactionState)
    (o : ByteArray) : Prop :=
  RDend fork msg e0 fun r => r.error = none ∧ r.output = o ∧ dropReads r.state = dropReads st

/-- Halting revert. -/
def RDrev (fork : Fork) (msg : Message fork) (e0 : Evm fork Nat) : Prop :=
  RDend fork msg e0 fun r => r.error = some .revert

/-- Halting on a state change in a static frame. -/
def RDstatic (fork : Fork) (msg : Message fork) (e0 : Evm fork Nat) : Prop :=
  RDend fork msg e0 fun r => r.error = some .writeInStaticContext

/-! A trace segment that contains a path's first state change is stated as a static split:
`(msg.isStatic = false ∧ P) ∨ (msg.isStatic = true ∧ RDstatic fork …)`, where `P` is the segment's
ordinary conclusion.  The projections below select the live side. -/

theorem staticSplit_live {msg : Message fork} {P Q : Prop} (hs : msg.isStatic = false)
    (h : (msg.isStatic = false ∧ P) ∨ (msg.isStatic = true ∧ Q)) : P :=
  h.elim (·.2) (fun ⟨ht, _⟩ => by rw [ht] at hs; cases hs)

theorem staticSplit_static {msg : Message fork} {P Q : Prop} (hs : msg.isStatic = true)
    (h : (msg.isStatic = false ∧ P) ∨ (msg.isStatic = true ∧ Q)) : Q :=
  h.elim (fun ⟨hf, _⟩ => by rw [hf] at hs; cases hs) (·.2)

/-- Continue the live side of a static split. -/
theorem staticSplit_bind {msg : Message fork} {P P' Q : Prop}
    (h : (msg.isStatic = false ∧ P) ∨ (msg.isStatic = true ∧ Q))
    (f : msg.isStatic = false → P → P') :
    (msg.isStatic = false ∧ P') ∨ (msg.isStatic = true ∧ Q) :=
  h.imp (fun ⟨hp, x⟩ => ⟨hp, f hp x⟩) id

/-- A segment that may change nothing (a loop running zero iterations) concludes
    `P ∨ (msg.isStatic = true ∧ Q)`; a later unconditional change completes the split. -/
theorem staticOr_bind {msg : Message fork} {P P' Q : Prop}
    (h : P ∨ (msg.isStatic = true ∧ Q))
    (f : P → (msg.isStatic = false ∧ P') ∨ (msg.isStatic = true ∧ Q)) :
    (msg.isStatic = false ∧ P') ∨ (msg.isStatic = true ∧ Q) :=
  h.elim f Or.inr

/-- Halting on `INVALID` (`0xFE`). -/
def RDinvalid (fork : Fork) (msg : Message fork) (e0 : Evm fork Nat) : Prop :=
  RDend fork msg e0 fun r => r.error = some (.invalidOpcode 0xFE)

section Terminals

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {stk : List U256} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

theorem RDend.mono {P Q : Evm fork Nat → Prop} (h : RDend fork msg e0 P)
    (hpq : ∀ r, P r → Q r) : RDend fork msg e0 Q :=
  h.imp id fun ⟨r, hr, hp⟩ => ⟨r, hr, hpq r hp⟩

/-- End the fold: a pinned frame's run is unconstrained or ends with `P`. -/
theorem RD.finish {P : Evm fork Nat → Prop}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hend : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e → e.gas = g - C →
      e.gas ≤ msg.gas →
      unconstrained (run fork msg.gas e) ∨ ∃ r, run fork msg.gas e = .ok r ∧ P r) :
    RDend fork msg e0 P := by
  rcases h with hu | ⟨e, hrun, hp, hgas, hC, hg⟩
  · exact Or.inl hu
  · rw [RDend, hrun]; exact hend e hp hgas (by omega)

/-- A halting instruction: out of gas below `cost`, else a step to a stopped frame with `P`. -/
theorem RD.halt {cost : Nat} {P : Evm fork Nat → Prop}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hstep : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e →
      (e.gas < cost → step fork e = .error .outOfGas) ∧
      (cost ≤ e.gas → ∃ e', step fork e = .ok (.next e') ∧ e'.running = false ∧ P e')) :
    RDend fork msg e0 P := by
  refine RD.finish h fun e hp _ hb => ?_
  obtain ⟨hoog, hok⟩ := hstep e hp
  by_cases gg : e.gas < cost
  · exact Or.inl (Or.inl ⟨_, run_of_step_error hb hp.hRunning (hoog gg) rfl, rfl⟩)
  · obtain ⟨e', hs, hstop, hP⟩ := hok (by omega)
    have hle : e'.gas ≤ e.gas := Logic.Step.gasHeld_le (Logic.Step.next hp.hRunning hs)
    exact Or.inr ⟨e', (run_of_step_next hb hp.hRunning hs).trans
      (run_of_stopped (by omega) hstop), hP⟩

/-- An instruction that fails without aborting, so the frame halts exceptionally. -/
theorem RD.fail {err : EvmError} {P : Evm fork Nat → Prop}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hstep : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e →
      step fork e = .error err ∨ step fork e = .error .outOfGas)
    (hab : err.aborts = false) (hP : ∀ e : Evm fork Nat, P (exceptionalHalt e err)) :
    RDend fork msg e0 P := by
  refine RD.finish h fun e hp _ hb => ?_
  rcases hstep e hp with hs | hs
  · exact Or.inr ⟨_, run_of_step_error hb hp.hRunning hs hab, hP e⟩
  · exact Or.inl (Or.inl ⟨_, run_of_step_error hb hp.hRunning hs rfl, rfl⟩)

/-- A halting instruction whose run is a charge of `cost` mapped to a stopped frame. -/
theorem RD.chargedHalt {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    {cost : Nat} {P : Evm fork Nat → Prop}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some op) (hrun : instruction fork op = some run)
    (heq : ∀ e, Pinned code msg pc stk mem rdata st e →
      ∃ f : Nat → Evm fork Nat, run e = (GasMeter.charge e.gas cost).map f ∧
        ∀ gas, (f gas).running = false ∧ P (f gas)) :
    RDend fork msg e0 P := by
  refine RD.halt (cost := cost) h fun e hp => ?_
  have hs := step_of_pinned hp hdec hrun
  obtain ⟨f, hf, hpost⟩ := heq e hp
  rw [hf] at hs
  constructor
  · intro hlt'
    rw [hs]
    simp [GasMeter.charge, hlt', Except.map, Functor.map]
  · intro hle
    have hc : GasMeter.charge e.gas cost = .ok (e.gas - cost) := by
      simp [GasMeter.charge, Nat.not_lt.mpr hle]
    refine ⟨f (e.gas - cost), ?_, (hpost _).1, (hpost _).2⟩
    rw [hs, hc]
    rfl

/-- RETURN: halting success with the bytes of (grown) memory at `[off, off + len)`. -/
theorem RD.genRet {off len : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (off :: len :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .return) :
    RDret fork msg e0 st (memoryReadBytes (grow mem [(off, len)]) off.toNat len.toNat) :=
  RD.chargedHalt (cost := growCost mem [(off, len)]) h hdec (by instr_table) fun e hp => by
    have hq := returnStep_cons hp.hStack
    rw [hp.hMemory] at hq
    exact ⟨_, hq, fun _ => ⟨rfl, hp.hError, rfl, hp.hState⟩⟩

/-- RETURN, with its output given as `o`. -/
theorem RD.ret {off len : U256} {t : List U256} (o : ByteArray)
    (h : RD fork code msg g e0 pc (off :: len :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .return)
    (ho : memoryReadBytes (grow mem [(off, len)]) off.toNat len.toNat = o) :
    RDret fork msg e0 st o :=
  ho ▸ RD.genRet h hdec

/-- STOP: halting success with empty output. -/
theorem RD.stop (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .stop) :
    RDret fork msg e0 st .empty :=
  RD.chargedHalt (cost := 0) h hdec (by instr_table) fun e hp =>
    ⟨fun _ => { e with running := false, pc := e.pc + 1 },
      by simp [stopStep_eq, GasMeter.charge, Except.map], fun _ =>
      ⟨rfl, hp.hError, hp.hOutput, hp.hState⟩⟩

/-- REVERT (from Byzantium). -/
theorem RD.genRev {off len : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (off :: len :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .revert) :
    RDrev fork msg e0 := by
  have hfork : (.byzantium : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.chargedHalt (run := revertStep) (cost := growCost mem [(off, len)]) h hdec
    (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep, hfork,
      HOrElse.hOrElse, OrElse.orElse, Option.orElse])
    fun e hp => by
      have hq := returnStep_cons hp.hStack
      rw [hp.hMemory] at hq
      obtain ⟨f, hf, hstop⟩ : ∃ f : Nat → Evm fork Nat,
          returnStep e = (GasMeter.charge e.gas (growCost mem [(off, len)])).map f ∧
            ∀ gas, (f gas).running = false := ⟨_, hq, fun _ => rfl⟩
      refine ⟨fun gas => { f gas with error := some .revert }, ?_, fun gas => ⟨hstop gas, rfl⟩⟩
      rw [revertStep_eq, hf]
      cases GasMeter.charge e.gas (growCost mem [(off, len)]) <;> rfl

theorem RD.rev {off len : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (off :: len :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .revert) :
    RDrev fork msg e0 :=
  RD.genRev h hdec

/-- The byte `0xFE` is no opcode at any fork. -/
theorem ofByte_fe : Op.ofByte fork 0xFE = none := by
  have hd : Op.decode 0xFE = none := by decide
  simp [Op.ofByte, hd]

/-- INVALID (`0xFE`): the frame halts exceptionally with `invalidOpcode 0xFE`. -/
theorem RD.invalid (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xFE) :
    RDinvalid fork msg e0 :=
  RD.fail h (fun e hp => by
    left
    have hlt' : e.pc < e.code.size := by rw [hp.hPc, hp.hCode]; exact hlt
    have hb : e.code[e.pc] = 0xFE := by simp only [hp.hPc, hp.hCode]; exact hbyte
    rw [step_of_ofByte_eq_none hlt' (by rw [hb]; exact ofByte_fe), hb]) rfl (fun _ => rfl)

end Terminals

/-! ## From terminals to Stele refinement

At the `Nat` meter, `EVM.Ξ` is the run of the frame the message starts with (`Ξ_eq_run`), so a
terminal over `startFrame msg state substate g` is a fact about `Ξ`.  The eliminators fold the
`unconstrained` alternative into `runtimeRefinementFor.unconstrained` once. -/

section Refine

open Stele

variable {cfg : Config} {contract : ContractDecl} {immutables : Store}
  {msg : Message fork} {state : TransactionState} {substate : Substate} {g : Nat}
  {held : GasMeter.gasHeld g ≤ msg.gas}

/-- When a contract has no `receive`/`fallback`, a successful `dispatchMsg` is a successful
    selector dispatch. -/
theorem selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some
    {calldata : ByteArray} {transition : TransitionDecl}
    (hreceive : contract.receive = none) (hfallback : contract.fallback = none)
    (h : dispatchMsg contract calldata = some transition) :
    selectorDispatchMsg contract calldata = some transition := by
  unfold dispatchMsg at h
  cases hsel : selectorDispatchMsg contract calldata with
  | none =>
      have hrd : receiveDispatchMsg contract calldata = none := by
        simp [receiveDispatchMsg, hreceive]
      rw [hsel, hrd, hfallback] at h
      simp at h
  | some selected =>
      rw [hsel] at h
      simpa using h

/-- A terminal over the starting frame, as a fact about `Ξ`. -/
theorem RDend.xi {P : Evm fork Nat → Prop}
    (h : RDend fork msg (startFrame msg state substate g) P) :
    unconstrained (EVM.Ξ fork msg state substate g held)
    ∨ ∃ r, EVM.Ξ fork msg state substate g held = .ok r ∧ P r := by
  rw [Ξ_eq_run]; exact h

/-- Eliminate a terminal into a `runtimeRefinementFor`: the unconstrained alternative is the
    `unconstrained` case; the continuation receives the frame `Ξ` ends with. -/
theorem RDend.reEquivElim {P : Evm fork Nat → Prop}
    (h : RDend fork msg (startFrame msg state substate g) P)
    (k : ∀ r, EVM.Ξ fork msg state substate g held = .ok r → P r →
      runtimeRefinementFor fork cfg contract msg state substate g held immutables) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables := by
  rcases RDend.xi (held := held) h with hu | ⟨r, hr, hp⟩
  · exact .unconstrained hu
  · exact k r hr hp

/-- `RDend.reEquivElim` at each terminal, for dot notation. -/
theorem RDret.reEquivElim {o : ByteArray} {st : TransactionState}
    (h : RDret fork msg (startFrame msg state substate g) st o)
    (k : ∀ r, EVM.Ξ fork msg state substate g held = .ok r → r.error = none → r.output = o →
      dropReads r.state = dropReads st →
      runtimeRefinementFor fork cfg contract msg state substate g held immutables) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun r hr ⟨h1, h2, h3⟩ => k r hr h1 h2 h3

theorem RDrev.reEquivElim (h : RDrev fork msg (startFrame msg state substate g))
    (k : ∀ r, EVM.Ξ fork msg state substate g held = .ok r → r.error = some .revert →
      runtimeRefinementFor fork cfg contract msg state substate g held immutables) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h k

theorem RDstatic.reEquivElim (h : RDstatic fork msg (startFrame msg state substate g))
    (k : ∀ r, EVM.Ξ fork msg state substate g held = .ok r →
      r.error = some .writeInStaticContext →
      runtimeRefinementFor fork cfg contract msg state substate g held immutables) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h k

theorem RDinvalid.reEquivElim (h : RDinvalid fork msg (startFrame msg state substate g))
    (k : ∀ r, EVM.Ξ fork msg state substate g held = .ok r →
      r.error = some (.invalidOpcode 0xFE) →
      runtimeRefinementFor fork cfg contract msg state substate g held immutables) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h k

/-- A revert, where Stele finds no entry point. -/
theorem RDrev.reEquivNoDispatch
    (h : RDrev fork msg (startFrame msg state substate g))
    (hd : dispatchMsg contract msg.data = none) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun _ hr hrev => .execution (.noMatch hd) (.noMatch hr hrev rfl)

/-- A revert, where Stele dispatches to `t` but its calldata does not decode. -/
theorem RDrev.reEquivDecodingFailed {t : TransitionDecl}
    (h : RDrev fork msg (startFrame msg state substate g))
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = none)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun _ hr hrev =>
    .execution (.decodingFailed
      (selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some hreceive hfallback hd) hdec)
      (.decodingFailed hr hrev rfl)

/-- The dispatched Stele body runs to `actRes`, and `Ξ`'s result is related to it. -/
theorem reEquiv_execution {t : TransitionDecl} {callargs} {actRes : ExecResult fork Nat}
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs
              t.body actRes immutables)
    (hequiv : execResultsEquiv (EVM.Ξ fork msg state substate g held) actRes
              (.abi t.returnType))
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  .execution
    (.intro (selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some hreceive hfallback hd) rfl hdec
      hbody)
    hequiv

/-- The `receive` transition runs to `actRes`, and `Ξ`'s result is related to it. -/
theorem reEquiv_receiveExecution {t : TransitionDecl} {actRes : ExecResult fork Nat}
    (hreceive : receiveDispatchMsg contract msg.data = some t)
    (hparams : t.params = []) (hreturn : t.returnType = [])
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) ∅ t.body
              actRes immutables)
    (hequiv : execResultsEquiv (EVM.Ξ fork msg state substate g held) actRes (.abi [])) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  .execution (.receive hreceive hparams hreturn hbody) hequiv

/-- A static halt, where the dispatched Stele body halts in static mode too. -/
theorem RDstatic.reEquivStaticHalt {t : TransitionDecl} {callargs}
    (h : RDstatic fork msg (startFrame msg state substate g))
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs
              t.body .staticViolation immutables)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun _ hr hst =>
    reEquiv_execution hd hdec hbody (.staticHalt hr hst rfl) hfallback hreceive

/-- The `receive` twin of `RDstatic.reEquivStaticHalt`. -/
theorem RDstatic.reEquivReceiveStaticHalt {t : TransitionDecl}
    (h : RDstatic fork msg (startFrame msg state substate g))
    (hreceive : receiveDispatchMsg contract msg.data = some t)
    (hparams : t.params = []) (hreturn : t.returnType = [])
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) ∅ t.body
              .staticViolation immutables) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun _ hr hst =>
    reEquiv_receiveExecution hreceive hparams hreturn hbody (.staticHalt hr hst rfl)

/-- An `INVALID` halt, where the dispatched Stele body reverts. -/
theorem RDinvalid.reEquivInvalidHalt {t : TransitionDecl} {callargs}
    (h : RDinvalid fork msg (startFrame msg state substate g))
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs
              t.body .reverted immutables)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun _ hr hinv =>
    reEquiv_execution hd hdec hbody (.invalidHalt hr hinv rfl) hfallback hreceive

/-- A revert, where the dispatched Stele body reverts. -/
theorem RDrev.reEquivExecutionRevert {t : TransitionDecl} {callargs}
    (h : RDrev fork msg (startFrame msg state substate g))
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs
              t.body .reverted immutables)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  RDend.reEquivElim h fun _ hr hrev =>
    reEquiv_execution hd hdec hbody (.revert hr hrev rfl) hfallback hreceive

end Refine

end Reasoning.Reach

/-! ## Storage and transient storage -/

section StorageSteps

open EthLib.Base EthLib.Execution.Evm GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- EIP-2929's access of a storage key, on the substate: whether it was cold, and the substate
    after. -/
def storageAccess (fork : Fork) (sub : Substate) (address : Address) (key : Bytes32) :
    Bool × Substate :=
  if fork ≥ .berlin then
    let keys := sub.accessedStorageKeys.getD address ∅
    let accessed := sub.accessedStorageKeys.insert address (keys.insert key)
    (key ∉ keys, { sub with accessedStorageKeys := accessed })
  else (false, sub)

theorem accessStorageKey_eq {Meter : Type} [GasMeter Meter] (e : Evm fork Meter)
    (address : Address) (key : Bytes32) :
    accessStorageKey e address key =
      ((storageAccess fork e.substate address key).1,
        { e with substate := (storageAccess fork e.substate address key).2 }) := by
  unfold accessStorageKey storageAccess
  split <;> rfl

theorem sloadStep_nat {e : Evm fork Nat} {a : U256} {t : List U256}
    (h : e.stack.val = a :: t) (room : t.length < STACK_LIMIT) :
    sloadStep e =
      let acc := storageAccess fork e.substate e.message.currentTarget (U256.toBeBytes a)
      if e.gas < sloadCost fork acc.1 then .error .outOfGas else
        .ok { e with
          stack := ⟨e.state.getStorage e.message.currentTarget (U256.toBeBytes a) :: t,
            by simp only [List.length_cons]; omega⟩,
          substate := acc.2, gas := e.gas - sloadCost fork acc.1,
          state := e.state.recordStorageRead e.message.currentTarget (U256.toBeBytes a),
          pc := e.pc + 1 } := by
  have hstack : e.stack = ⟨a :: t, h ▸ e.stack.property⟩ := Subtype.ext h
  have full : ¬ t.length = STACK_LIMIT := by omega
  simp only [sloadStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure,
    accessStorageKey_eq, chargeGas, GasMeter.charge, recordStorageRead, pushWord, Stack.push,
    advance]
  by_cases hg : e.gas < sloadCost fork (storageAccess fork e.substate e.message.currentTarget
      (U256.toBeBytes a)).1 <;> simp [hg, full] <;> rfl

theorem tloadStep_nat {e : Evm fork Nat} {a : U256} {t : List U256}
    (h : e.stack.val = a :: t) :
    tloadStep e = (GasMeter.charge e.gas OPCODE_TLOAD).map fun gas =>
        { e with
          stack := ⟨e.state.getTransientStorage e.message.currentTarget (U256.toBeBytes a) :: t,
            length_cons_le (dropped := [a]) h (by simp)⟩,
          gas, pc := e.pc + 1 } := by
  have hstack : e.stack = ⟨a :: t, h ▸ e.stack.property⟩ := Subtype.ext h
  have room : ¬ t.length = STACK_LIMIT := by
    have := length_cons_le (x := a) (dropped := [a]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [tloadStep, popWord, hstack, Stack.pop, chargeGas, pushWord, Stack.push, advance]
  rcases hc : GasMeter.charge e.gas OPCODE_TLOAD with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

theorem tstoreStep_nat {e : Evm fork Nat} {a v : U256} {t : List U256}
    (h : e.stack.val = a :: v :: t) (hstatic : e.message.isStatic = false) :
    tstoreStep e = (GasMeter.charge e.gas OPCODE_TSTORE).map fun gas =>
        { e with
          stack := ⟨t, by have := e.stack.property; rw [h] at this; simp at this; omega⟩,
          state := e.state.setTransientStorage e.message.currentTarget (U256.toBeBytes a) v,
          gas, pc := e.pc + 1 } := by
  have hstack : e.stack = ⟨a :: v :: t, h ▸ e.stack.property⟩ := Subtype.ext h
  simp only [tstoreStep, popWord, hstack, Stack.pop, chargeGas, advance]
  rcases hc : GasMeter.charge e.gas OPCODE_TSTORE with _ | _ <;>
    simp [hc, hstatic, bind, Except.bind, pure, Except.pure, Except.map]

theorem tstoreStep_static {e : Evm fork Nat} {a v : U256} {t : List U256}
    (h : e.stack.val = a :: v :: t) (hstatic : e.message.isStatic = true) :
    tstoreStep e = .error (if e.gas < OPCODE_TSTORE then .outOfGas else .writeInStaticContext) := by
  have hstack : e.stack = ⟨a :: v :: t, h ▸ e.stack.property⟩ := Subtype.ext h
  simp only [tstoreStep, popWord, hstack, Stack.pop, chargeGas, advance]
  by_cases hg : e.gas < OPCODE_TSTORE <;>
    simp [hg, hstatic, GasMeter.charge, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

theorem dropReads_setTransientStorage (x : TransactionState) (a : Address) (k : Bytes32) (v : U256) :
    Reasoning.Reach.dropReads (x.setTransientStorage a k v) =
      (Reasoning.Reach.dropReads x).setTransientStorage a k v := rfl

/-- The state after SSTORE writes `v` at `key` of `address`, without its read records. -/
def sstoreState (st : TransactionState) (address : Address) (key : Bytes32) (v : U256) :
    TransactionState :=
  let slots := (st.storageWrites.getD address ∅).insert key v
  { st with storageWrites := st.storageWrites.insert address slots }

theorem dropReads_of_setStorage {x y : TransactionState} {a : Address} {k : Bytes32} {v : U256}
    (h : x.setStorage a k v = .ok y) :
    Reasoning.Reach.dropReads y = Reasoning.Reach.dropReads (sstoreState x a k v) := by
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  · cases h; rfl

theorem dropReads_sstoreState {x y : TransactionState} (h : Reasoning.Reach.dropReads x = Reasoning.Reach.dropReads y)
    (a : Address) (k : Bytes32) (v : U256) :
    Reasoning.Reach.dropReads (sstoreState x a k v) = Reasoning.Reach.dropReads (sstoreState y a k v) := by
  have : ∀ z : TransactionState, Reasoning.Reach.dropReads (sstoreState z a k v) =
      sstoreState (Reasoning.Reach.dropReads z) a k v := fun _ => rfl
  rw [this, this, h]

/-- SSTORE in a frame that is not static: it fails with out of gas or an error that aborts,
    halts out of gas (once its reads are kept), or writes the slot. -/
theorem sstoreStep_nat {e : Evm fork Nat} {a v : U256} {t : List U256}
    (h : e.stack.val = a :: v :: t) (hstatic : e.message.isStatic = false) :
    (∃ err, sstoreStep e = .error err ∧ (err = .outOfGas ∨ err.aborts = true))
    ∨ (∃ e', sstoreStep e = .ok e' ∧ e'.running = false ∧ e'.error = some .outOfGas)
    ∨ (∃ e', sstoreStep e = .ok e' ∧ e'.code = e.code ∧
        e'.validJumpDestinations = e.validJumpDestinations ∧ e'.message = e.message ∧
        e'.pc = e.pc + 1 ∧ e'.stack.val = t ∧ e'.memory = e.memory ∧
        e'.returnData = e.returnData ∧ e'.running = e.running ∧ e'.error = e.error ∧
        e'.output = e.output ∧ e'.gas ≤ e.gas ∧
        Reasoning.Reach.dropReads e'.state =
          Reasoning.Reach.dropReads (sstoreState e.state e.message.currentTarget (U256.toBeBytes a) v)) := by
  have hstack : e.stack = ⟨a :: v :: t, h ▸ e.stack.property⟩ := Subtype.ext h
  simp only [sstoreStep, hstatic, Bool.false_eq_true, and_false, ite_false, popWord, hstack, Stack.pop,
    bind, Except.bind, pure, Except.pure, accessStorageKey_eq, recordStorageRead]
  split
  · exact Or.inl ⟨_, by simp [throw, throwThe, MonadExceptOf.throw], Or.inl rfl⟩
  · simp only [refillStateGas, chargeGas, chargeStateGas, GasMeter.refill, GasMeter.charge,
      GasMeter.chargeState, bind, Except.bind, pure, Except.pure]
    generalize sstoreCost fork _ _ _ _ = c1
    generalize sstoreStateGas fork _ _ _ = c2
    by_cases h1 : e.gas < c1
    · right; left
      have hab : EvmError.outOfGas.aborts = false := rfl
      simp [h1, keepReads, exceptionalHalt, hab]
    · by_cases h2 : e.gas - c1 < c2
      · right; left
        have hab : EvmError.outOfGas.aborts = false := rfl
        simp [h1, h2, keepReads, exceptionalHalt, hab]
      · simp only [h1, h2, ite_false, hstatic, Bool.false_eq_true]
        cases hs : (e.state.recordStorageRead e.message.currentTarget a.toBeBytes).setStorage
            e.message.currentTarget a.toBeBytes v with
        | error se =>
          left
          exact ⟨.state se, by simp [Except.mapError, keepReads, EvmError.aborts], Or.inr rfl⟩
        | ok st' =>
          right; right
          simp only [Except.mapError, keepReads]
          refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by simp only [advance]; omega, ?_⟩
          show Reasoning.Reach.dropReads st' = _
          rw [dropReads_of_setStorage hs]
          rfl

/-- SSTORE in a static frame fails or halts, out of gas or with `writeInStaticContext`. -/
theorem sstoreStep_static {e : Evm fork Nat} {a v : U256} {t : List U256}
    (h : e.stack.val = a :: v :: t) (hstatic : e.message.isStatic = true) :
    (∃ err, sstoreStep e = .error err ∧ (err = .outOfGas ∨ err = .writeInStaticContext))
    ∨ (∃ e', sstoreStep e = .ok e' ∧ e'.running = false ∧
        (e'.error = some .outOfGas ∨ e'.error = some .writeInStaticContext)) := by
  have hstack : e.stack = ⟨a :: v :: t, h ▸ e.stack.property⟩ := Subtype.ext h
  have hab : EvmError.outOfGas.aborts = false := rfl
  have hab' : EvmError.writeInStaticContext.aborts = false := rfl
  unfold sstoreStep
  by_cases hg : fork ≥ .glamsterdam
  · left
    exact ⟨_, by simp [hg, hstatic, throw, throwThe, MonadExceptOf.throw, bind, Except.bind], Or.inr rfl⟩
  simp only [hg, false_and, ite_false, popWord, hstack, Stack.pop,
    bind, Except.bind, pure, Except.pure, accessStorageKey_eq, recordStorageRead]
  split
  · exact Or.inl ⟨_, by simp [throw, throwThe, MonadExceptOf.throw], Or.inl rfl⟩
  · simp only [refillStateGas, chargeGas, chargeStateGas, GasMeter.refill, GasMeter.charge,
      GasMeter.chargeState, bind, Except.bind, pure, Except.pure]
    generalize sstoreCost fork _ _ _ _ = c1
    generalize sstoreStateGas fork _ _ _ = c2
    right
    by_cases h1 : e.gas < c1
    · simp [h1, keepReads, exceptionalHalt, hab]
    · by_cases h2 : e.gas - c1 < c2
      · simp [h1, h2, keepReads, exceptionalHalt, hab]
      · simp [h1, h2, hstatic, keepReads, exceptionalHalt, hab', throw, throwThe,
          MonadExceptOf.throw]

namespace Reasoning.Reach
open Stele (unconstrained)

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- A step that fails out of gas or with an aborting error, or steps to a frame halted out of gas,
    leaves the run unconstrained. -/
theorem unconstrained_of_step {e : Evm fork Nat} (hb : e.gas ≤ msg.gas) (hrun : e.running = true)
    (h : (∃ err, step fork e = .error err ∧ (err = .outOfGas ∨ err.aborts = true)) ∨
      (∃ e', step fork e = .ok (.next e') ∧ e'.running = false ∧ e'.error = some .outOfGas)) :
    unconstrained (run fork msg.gas e) := by
  rcases h with ⟨err, hs, rfl | hab⟩ | ⟨e', hs, hstop, herr⟩
  · exact Or.inl ⟨_, run_of_step_error hb hrun hs rfl, rfl⟩
  · exact Or.inr ⟨err, run_of_step_abort hb hrun hs hab, hab⟩
  · obtain ⟨hr, hle⟩ := run_next_of_step (msg := msg) hb hrun hs
    exact Or.inl ⟨e', hr.trans (run_of_stopped (by omega) hstop), herr⟩

theorem RD.sload {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sload) (hov : t.length + 1 ≤ 1024) :
    ∃ C', C ≤ C' ∧ RD fork code msg g e0 (pc + 1)
      (st.getStorage msg.currentTarget (U256.toBeBytes a) :: t) mem rdata st C' :=
  RD.exists_next h fun e hp _ hb => by
    have hs := step_of_pinned (run := sloadStep) hp hdec (by instr_table)
    rw [sloadStep_nat hp.hStack (by simp only [STACK_LIMIT]; omega)] at hs
    by_cases hg : e.gas < sloadCost fork
        (storageAccess fork e.substate e.message.currentTarget (U256.toBeBytes a)).1
    · simp only [hg, ite_true, Functor.map, Except.map] at hs
      exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inl ⟨_, hs, Or.inl rfl⟩))
    · simp only [hg, ite_false, Functor.map, Except.map] at hs
      obtain ⟨hr, hle⟩ := run_next_of_step (msg := msg) hb hp.hRunning hs
      refine Or.inr ⟨_, hr, ⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], ?_, hp.hMemory,
        hp.hReturnData, by simp [hp.hState], hp.hRunning, hp.hError, hp.hOutput⟩, hle⟩
      simp [getStorage_of_dropReads hp.hState, hp.hMessage]

theorem RD.sstore {a v : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: v :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sstore) (hstatic : msg.isStatic = false) :
    ∃ C', C ≤ C' ∧ RD fork code msg g e0 (pc + 1) t mem rdata
      (sstoreState st msg.currentTarget (U256.toBeBytes a) v) C' :=
  RD.exists_next h fun e hp _ hb => by
    have hs := step_of_pinned (run := sstoreStep) hp hdec (by instr_table)
    rcases sstoreStep_nat hp.hStack (by rw [hp.hMessage]; exact hstatic) with
      ⟨err, he, herr⟩ | ⟨e', he, hstop, herr⟩ | ⟨e', he, hc, hj, hm, hpc, hstk, hmem, hrd, hr, hE, hO,
        hle, hst⟩
    · rw [he] at hs
      exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inl ⟨err, hs, herr⟩))
    · rw [he] at hs
      exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inr ⟨e', hs, hstop, herr⟩))
    · rw [he] at hs
      obtain ⟨hrun, hle'⟩ := run_next_of_step (msg := msg) hb hp.hRunning hs
      refine Or.inr ⟨e', hrun, ⟨hc.trans hp.hCode, hj.trans hp.hJumps, hm.trans hp.hMessage,
        by rw [hpc, hp.hPc], hstk, hmem.trans hp.hMemory, hrd.trans hp.hReturnData, ?_,
        hr.trans hp.hRunning, hE.trans hp.hError, hO.trans hp.hOutput⟩, hle'⟩
      rw [hst, hp.hMessage]
      exact dropReads_sstoreState hp.hState _ _ _

theorem RD.sstoreStatic {a v : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: v :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sstore) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.finish h fun e hp _ hb => by
    have hs := step_of_pinned (run := sstoreStep) hp hdec (by instr_table)
    rcases sstoreStep_static hp.hStack (by rw [hp.hMessage]; exact hstatic) with
      ⟨err, he, rfl | rfl⟩ | ⟨e', he, hstop, herr | herr⟩
    · rw [he] at hs
      exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inl ⟨_, hs, Or.inl rfl⟩))
    · rw [he] at hs
      exact Or.inr ⟨_, run_of_step_error hb hp.hRunning hs rfl, rfl⟩
    · rw [he] at hs
      exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inr ⟨e', hs, hstop, herr⟩))
    · rw [he] at hs
      obtain ⟨hr, hle⟩ := run_next_of_step (msg := msg) hb hp.hRunning hs
      exact Or.inr ⟨e', hr.trans (run_of_stopped (by omega) hstop), herr⟩

theorem RD.tload {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .tload) :
    RD fork code msg g e0 (pc + 1)
      (st.getTransientStorage msg.currentTarget (U256.toBeBytes a) :: t) mem rdata st (C + 100) := by
  have hfork : (.dencun : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.charged h hdec
    (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, storageStep, transientStorageStep, hfork,
      HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;> rfl)
    fun e hp _ => ⟨_, tloadStep_nat hp.hStack, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc],
        by simp [getTransientStorage_of_dropReads hp.hState, hp.hMessage],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.tstore {a v : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: v :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .tstore) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t mem rdata
      (st.setTransientStorage msg.currentTarget (U256.toBeBytes a) v) (C + 100) := by
  have hfork : (.dencun : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.charged h hdec
    (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, storageStep, transientStorageStep, hfork,
      HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;> rfl)
    fun e hp _ => ⟨_, tstoreStep_nat hp.hStack (by rw [hp.hMessage]; exact hstatic), fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl,
        by simp [hp.hMemory], hp.hReturnData,
        by simp only [dropReads_setTransientStorage, hp.hState, hp.hMessage],
        hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.tstoreStatic {a v : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: v :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .tstore) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 := by
  have hfork : (.dencun : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.fail h (fun e hp => by
    have hs := step_of_pinned (run := tstoreStep) hp hdec
      (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
        environmentStep, accountStep, storageStep, transientStorageStep, hfork,
        HOrElse.hOrElse, OrElse.orElse, Option.orElse])
    rw [tstoreStep_static hp.hStack (by rw [hp.hMessage]; exact hstatic)] at hs
    by_cases hg : e.gas < OPCODE_TSTORE
    · right; simpa [hg, Functor.map, Except.map] using hs
    · left; simpa [hg, Functor.map, Except.map] using hs) rfl (fun _ => rfl)

end Reasoning.Reach

end StorageSteps


namespace Reasoning.Reach

open EthLib.Base EthLib.Execution.Evm GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## Copies, logs and numbers of the block -/

section MoreOps

open EthLib.Execution.Blocks (Log)

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- A copy of `data` into memory (CALLDATACOPY, CODECOPY), on a pinned frame. -/
theorem copyToMemory_pinned {base : Nat} {data : ByteArray} {e : Evm fork Nat}
    {a b c : U256} {t : List U256} {stk : List U256} (hstk : stk = a :: b :: c :: t)
    (hp : Pinned code msg pc stk mem rdata st e) :
    copyToMemory base data e =
      (GasMeter.charge e.gas (base + OPCODE_COPY_PER_WORD * wordCount c.toNat +
          growCost mem [(a, c)])).map fun gas =>
        { e with
          stack := ⟨t, by
            have := e.stack.property
            rw [hp.hStack, hstk, List.length_cons, List.length_cons, List.length_cons] at this
            omega⟩,
          gas,
          memory := memoryWrite (grow mem [(a, c)]) a.toNat
            ⟨(bufferRead data b.toNat c.toNat).toArray⟩,
          pc := e.pc + 1 } := by
  have hq := copyToMemory_cons (base := base) (data := data) (hp.hStack.trans hstk)
  rw [hp.hMemory] at hq
  exact hq

theorem RD.genCalldatacopy {a b c : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .calldatacopy) :
    RD fork code msg g e0 (pc + 1) t
      (memoryWrite (grow mem [(a, c)]) a.toNat ⟨(bufferRead msg.data b.toNat c.toNat).toArray⟩)
      rdata st (C + (3 + 3 * wordCount c.toNat + growCost mem [(a, c)])) :=
  RD.charged (run := fun evm => copyToMemory OPCODE_CALLDATACOPY_BASE evm.message.data evm) h hdec
    (by instr_table) fun e hp _ => by
      have hq := copyToMemory_pinned (base := OPCODE_CALLDATACOPY_BASE) (data := msg.data) rfl hp
      rw [hp.hMessage]
      exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
        hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.genCodecopy {a b c : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .codecopy) :
    RD fork code msg g e0 (pc + 1) t
      (memoryWrite (grow mem [(a, c)]) a.toNat ⟨(bufferRead code b.toNat c.toNat).toArray⟩)
      rdata st (C + (3 + 3 * wordCount c.toNat + growCost mem [(a, c)])) :=
  RD.charged (run := fun evm => copyToMemory OPCODE_CODECOPY_BASE evm.code evm) h hdec
    (by instr_table) fun e hp _ => by
      have hq := copyToMemory_pinned (base := OPCODE_CODECOPY_BASE) (data := code) rfl hp
      rw [hp.hCode]
      exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
        hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- RETURNDATACOPY of a range inside the return data. -/
theorem RD.genReturndatacopy {a b c : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .returndatacopy)
    (hfit : b.toNat + c.toNat ≤ rdata.size) :
    RD fork code msg g e0 (pc + 1) t
      (memoryWrite (grow mem [(a, c)]) a.toNat (memoryReadBytes rdata b.toNat c.toNat))
      rdata st (C + (3 + 3 * wordCount c.toNat + growCost mem [(a, c)])) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    have hq := returndatacopyStep_cons hp.hStack (by rw [hp.hReturnData]; exact hfit)
    rw [hp.hMemory, hp.hReturnData] at hq
    exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
      rfl, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

theorem RD.genMcopy {a b c : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mcopy) :
    RD fork code msg g e0 (pc + 1) t
      (memoryWrite (grow mem [(b, c), (a, c)]) a.toNat
        (memoryReadBytes (grow mem [(b, c), (a, c)]) b.toNat c.toNat))
      rdata st (C + (3 + 3 * wordCount c.toNat + growCost mem [(b, c), (a, c)])) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    have hq := mcopyStep_cons hp.hStack
    rw [hp.hMemory] at hq
    exact ⟨_, hq, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl, rfl,
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- LOGn in a frame that is not static, as a charge.  The log goes to the substate, which the
    cursor does not pin. -/
theorem logStep_nat {e : Evm fork Nat} {a b : U256} {words t : List U256}
    (h : e.stack.val = a :: b :: (words ++ t)) (hstatic : e.message.isStatic = false) :
    ∃ f : Nat → Evm fork Nat,
      logStep words.length e = (GasMeter.charge e.gas (logCost words.length b +
        growCost e.memory [(a, b)])).map f ∧
      ∀ gas, (f gas).stack.val = t ∧ (f gas).gas = gas ∧ (f gas).pc = e.pc + 1 ∧
        (f gas).memory = grow e.memory [(a, b)] ∧ (f gas).code = e.code ∧
        (f gas).validJumpDestinations = e.validJumpDestinations ∧ (f gas).message = e.message ∧
        (f gas).returnData = e.returnData ∧ (f gas).state = e.state ∧
        (f gas).running = e.running ∧ (f gas).error = e.error ∧ (f gas).output = e.output := by
  let log : Log := ⟨e.message.currentTarget, words.map U256.toBeBytes,
    memoryReadBytes (grow e.memory [(a, b)]) a.toNat b.toNat⟩
  refine ⟨fun gas => { e with
      stack := ⟨t, by
        have := e.stack.property
        rw [h, List.length_cons, List.length_cons, List.length_append] at this
        omega⟩
      gas, memory := grow e.memory [(a, b)], pc := e.pc + 1
      substate := { e.substate with
        logs := e.substate.logs.push log
        simulatedLogs := e.substate.simulatedLogs.push log } }, ?_,
    fun gas => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rw [logStep_cons h]
  simp only [growCost, grow, log]
  rcases hc : GasMeter.charge e.gas (logCost words.length b +
      (extendMemory e.memory.size [(a, b)]).cost) with _ | _ <;>
    simp [hc, hstatic, bind, Except.bind, pure, Except.pure, Except.map]

/-- LOGn with `words` as topics (top first), in a frame that is not static. -/
theorem RD.genLog {n : Fin 5} {a b : U256} {words t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: (words ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log n)) (hn : n.val = words.length)
    (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost words.length b + growCost mem [(a, b)])) :=
  RD.charged (run := logStep words.length) h hdec (by rw [← hn]; instr_table) fun e hp _ => by
    obtain ⟨f, hf, hpost⟩ := logStep_nat (words := words) hp.hStack
      (by rw [hp.hMessage]; exact hstatic)
    rw [hp.hMemory] at hf hpost
    exact ⟨f, hf, fun gas _ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hpost gas
      exact ⟨⟨h5.trans hp.hCode, h6.trans hp.hJumps, h7.trans hp.hMessage, by rw [h3, hp.hPc], h1,
        h4, h8.trans hp.hReturnData, by rw [h9]; exact hp.hState, h10.trans hp.hRunning,
        h11.trans hp.hError, h12.trans hp.hOutput⟩, h2⟩⟩

/-- An instruction `readNumber cost value` whose value, on a pinned frame, is `n`: it pushes `n`
    as a word, or aborts the run when `n` does not fit one. -/
theorem RD.readNum {op : Op} {cost : Nat} {value : Evm fork Nat → Nat} {n : Nat}
    {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some op)
    (hins : instruction (Meter := Nat) fork op = some (readNumber cost value))
    (hval : ∀ e : Evm fork Nat, Pinned code msg pc stk mem rdata st e → value e = n)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 n :: stk) mem rdata st (C + cost) := by
  refine RD.advance h fun e hp _ => ?_
  have hs := step_of_pinned hp hdec hins
  simp only [readNumber, hval e hp] at hs
  by_cases hn : n < 2 ^ 256
  · simp only [hn, ite_true] at hs
    rw [readFrame_of_length_lt (room_of hp.hStack hov)] at hs
    constructor
    · intro hlt
      rw [hs]; simp [GasMeter.charge, hlt, Except.map, Functor.map]
    · intro hle
      left
      have hstep : step fork e = .ok (.next { e with
          stack := ⟨BitVec.ofNat 256 n :: e.stack.val, room_of hp.hStack hov⟩,
          gas := e.gas - cost, pc := e.pc + 1 }) := by
        rw [hs]; simp [GasMeter.charge, Nat.not_lt.mpr hle, Except.map, Functor.map]
      exact ⟨_, hstep, ⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hStack],
        hp.hMemory, hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩
  · simp only [hn, ite_false] at hs
    constructor
    · intro hlt
      rw [hs]; simp [chargeGas, GasMeter.charge, hlt, Functor.map, Except.map, bind, Except.bind]
    · intro hle
      right
      refine ⟨.wordOverflow n, ?_, rfl⟩
      rw [hs]
      simp [chargeGas, GasMeter.charge, Nat.not_lt.mpr hle, Functor.map, Except.map, bind,
        Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem RD.number {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .number) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 msg.blockEnv.number :: stk) mem rdata st
      (C + 2) :=
  RD.readNum h hdec (by instr_table) (fun e hp => by simp [hp.hMessage]) hov

theorem RD.gaslimit {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .gaslimit) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 msg.blockEnv.gasLimit :: stk) mem rdata st
      (C + 2) :=
  RD.readNum h hdec (by instr_table) (fun e hp => by simp [hp.hMessage]) hov

theorem RD.basefee {stk : List U256} (hfork : .london ≤ fork)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .basefee) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 (msg.blockEnv.baseFeePerGas hfork) :: stk)
      mem rdata st (C + 2) :=
  RD.readNum h hdec
    (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, hfork, HOrElse.hOrElse, OrElse.orElse, Option.orElse] <;> rfl)
    (fun e hp => by simp [hp.hMessage]) hov

end MoreOps

/-! ## Named forms and forms with given outputs -/

section Named

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

theorem RD.mload {a : U256} {t : List U256} (value : U256) (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mload)
    (hval : loadWord (memoryReadBytes (grow mem [(a, 32)]) a.toNat 32) 0 32 = value)
    (hmem : grow mem [(a, 32)] = memout) (hmc : growCost mem [(a, 32)] = mcost) :
    RD fork code msg g e0 (pc + 1) (value :: t) memout rdata st (C + (3 + mcost)) := by
  subst hval hmem hmc; exact RD.genMload h hdec

theorem RD.mloadWord {a : U256} {t : List U256} {value : U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mload)
    (hval : loadWord (memoryReadBytes (grow mem [(a, 32)]) a.toNat 32) 0 32 = value) :
    RD fork code msg g e0 (pc + 1) (value :: t) (grow mem [(a, 32)]) rdata st
      (C + (3 + growCost mem [(a, 32)])) := by
  subst hval; exact RD.genMload h hdec

theorem RD.mstore {a b : U256} {t : List U256} (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mstore)
    (hmem : memoryWrite (grow mem [(a, 32)]) a.toNat (wordBytes b) = memout)
    (hmc : growCost mem [(a, 32)] = mcost) :
    RD fork code msg g e0 (pc + 1) t memout rdata st (C + (3 + mcost)) := by
  subst hmem hmc; exact RD.genMstore h hdec

theorem RD.mstoreWord {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mstore) :
    RD fork code msg g e0 (pc + 1) t (memoryWrite (grow mem [(a, 32)]) a.toNat (wordBytes b))
      rdata st (C + (3 + growCost mem [(a, 32)])) :=
  RD.genMstore h hdec

theorem RD.mstore8 {a b : U256} {t : List U256} (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mstore8)
    (hmem : memoryWrite (grow mem [(a, 1)]) a.toNat ⟨#[UInt8.ofNat b.toNat]⟩ = memout)
    (hmc : growCost mem [(a, 1)] = mcost) :
    RD fork code msg g e0 (pc + 1) t memout rdata st (C + (3 + mcost)) := by
  subst hmem hmc; exact RD.genMstore8 h hdec

theorem RD.genKeccak256 {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .keccak256) :
    RD fork code msg g e0 (pc + 1)
      (keccak (memoryReadBytes (grow mem [(a, b)]) a.toNat b.toNat) :: t)
      (grow mem [(a, b)]) rdata st (C + (keccak256Cost b + growCost mem [(a, b)])) :=
  RD.keccak256 h hdec

theorem RD.genGas {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .gas) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 (g - (C + 2)) :: stk) mem rdata st (C + 2) :=
  RD.gas h hdec hov

theorem RD.calldatacopy {a b c : U256} {t : List U256} (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .calldatacopy)
    (hmem : memoryWrite (grow mem [(a, c)]) a.toNat
      ⟨(bufferRead msg.data b.toNat c.toNat).toArray⟩ = memout)
    (hmc : 3 + 3 * wordCount c.toNat + growCost mem [(a, c)] = mcost) :
    RD fork code msg g e0 (pc + 1) t memout rdata st (C + mcost) := by
  subst hmem hmc; exact RD.genCalldatacopy h hdec

theorem RD.codecopy {a b c : U256} {t : List U256} (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .codecopy)
    (hmem : memoryWrite (grow mem [(a, c)]) a.toNat
      ⟨(bufferRead code b.toNat c.toNat).toArray⟩ = memout)
    (hmc : 3 + 3 * wordCount c.toNat + growCost mem [(a, c)] = mcost) :
    RD fork code msg g e0 (pc + 1) t memout rdata st (C + mcost) := by
  subst hmem hmc; exact RD.genCodecopy h hdec

theorem RD.returndatacopy {a b c : U256} {t : List U256} (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .returndatacopy)
    (hfit : b.toNat + c.toNat ≤ rdata.size)
    (hmem : memoryWrite (grow mem [(a, c)]) a.toNat (memoryReadBytes rdata b.toNat c.toNat) = memout)
    (hmc : 3 + 3 * wordCount c.toNat + growCost mem [(a, c)] = mcost) :
    RD fork code msg g e0 (pc + 1) t memout rdata st (C + mcost) := by
  subst hmem hmc; exact RD.genReturndatacopy h hdec hfit

theorem RD.mcopy {a b c : U256} {t : List U256} (memout : ByteArray) (mcost : Nat)
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mcopy)
    (hmem : memoryWrite (grow mem [(b, c), (a, c)]) a.toNat
      (memoryReadBytes (grow mem [(b, c), (a, c)]) b.toNat c.toNat) = memout)
    (hmc : 3 + 3 * wordCount c.toNat + growCost mem [(b, c), (a, c)] = mcost) :
    RD fork code msg g e0 (pc + 1) t memout rdata st (C + mcost) := by
  subst hmem hmc; exact RD.genMcopy h hdec

theorem RD.dup1 {x1 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 0)) (hov : t.length + 2 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x1 :: x1 :: t) mem rdata st (C + 3) :=
  RD.dup 0 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup2 {x1 x2 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 1)) (hov : t.length + 3 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x2 :: x1 :: x2 :: t) mem rdata st (C + 3) :=
  RD.dup 1 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup3 {x1 x2 x3 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 2)) (hov : t.length + 4 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x3 :: x1 :: x2 :: x3 :: t) mem rdata st (C + 3) :=
  RD.dup 2 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup4 {x1 x2 x3 x4 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 3)) (hov : t.length + 5 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x4 :: x1 :: x2 :: x3 :: x4 :: t) mem rdata st (C + 3) :=
  RD.dup 3 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup5 {x1 x2 x3 x4 x5 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 4)) (hov : t.length + 6 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x5 :: x1 :: x2 :: x3 :: x4 :: x5 :: t) mem rdata st (C + 3) :=
  RD.dup 4 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup6 {x1 x2 x3 x4 x5 x6 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 5)) (hov : t.length + 7 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x6 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: t) mem rdata st (C + 3) :=
  RD.dup 5 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup7 {x1 x2 x3 x4 x5 x6 x7 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 6)) (hov : t.length + 8 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x7 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: t) mem rdata st (C + 3) :=
  RD.dup 6 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup8 {x1 x2 x3 x4 x5 x6 x7 x8 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 7)) (hov : t.length + 9 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x8 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: t) mem rdata st (C + 3) :=
  RD.dup 7 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup9 {x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 8)) (hov : t.length + 10 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x9 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: t) mem rdata st (C + 3) :=
  RD.dup 8 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup10 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 9)) (hov : t.length + 11 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x10 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: t) mem rdata st (C + 3) :=
  RD.dup 9 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup11 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 10)) (hov : t.length + 12 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x11 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: t) mem rdata st (C + 3) :=
  RD.dup 10 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup12 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 11)) (hov : t.length + 13 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x12 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: t) mem rdata st (C + 3) :=
  RD.dup 11 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup13 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 12)) (hov : t.length + 14 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x13 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: t) mem rdata st (C + 3) :=
  RD.dup 12 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup14 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 13)) (hov : t.length + 15 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x14 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: t) mem rdata st (C + 3) :=
  RD.dup 13 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup15 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 14)) (hov : t.length + 16 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x15 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: t) mem rdata st (C + 3) :=
  RD.dup 14 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.dup16 {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.dup 15)) (hov : t.length + 17 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (x16 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: t) mem rdata st (C + 3) :=
  RD.dup 15 h hdec rfl (by simp only [List.length_cons]; omega)

theorem RD.swap1 {x0 x1 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 0)) :
    RD fork code msg g e0 (pc + 1) (x1 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 0 h hdec rfl

theorem RD.swap2 {x0 x1 x2 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 1)) :
    RD fork code msg g e0 (pc + 1) (x2 :: x1 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 1 h hdec rfl

theorem RD.swap3 {x0 x1 x2 x3 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 2)) :
    RD fork code msg g e0 (pc + 1) (x3 :: x1 :: x2 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 2 h hdec rfl

theorem RD.swap4 {x0 x1 x2 x3 x4 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 3)) :
    RD fork code msg g e0 (pc + 1) (x4 :: x1 :: x2 :: x3 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 3 h hdec rfl

theorem RD.swap5 {x0 x1 x2 x3 x4 x5 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 4)) :
    RD fork code msg g e0 (pc + 1) (x5 :: x1 :: x2 :: x3 :: x4 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 4 h hdec rfl

theorem RD.swap6 {x0 x1 x2 x3 x4 x5 x6 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 5)) :
    RD fork code msg g e0 (pc + 1) (x6 :: x1 :: x2 :: x3 :: x4 :: x5 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 5 h hdec rfl

theorem RD.swap7 {x0 x1 x2 x3 x4 x5 x6 x7 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 6)) :
    RD fork code msg g e0 (pc + 1) (x7 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 6 h hdec rfl

theorem RD.swap8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 7)) :
    RD fork code msg g e0 (pc + 1) (x8 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 7 h hdec rfl

theorem RD.swap9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 8)) :
    RD fork code msg g e0 (pc + 1) (x9 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 8 h hdec rfl

theorem RD.swap10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 9)) :
    RD fork code msg g e0 (pc + 1) (x10 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 9 h hdec rfl

theorem RD.swap11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 10)) :
    RD fork code msg g e0 (pc + 1) (x11 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 10 h hdec rfl

theorem RD.swap12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 11)) :
    RD fork code msg g e0 (pc + 1) (x12 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 11 h hdec rfl

theorem RD.swap13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 12)) :
    RD fork code msg g e0 (pc + 1) (x13 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 12 h hdec rfl

theorem RD.swap14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 13)) :
    RD fork code msg g e0 (pc + 1) (x14 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 13 h hdec rfl

theorem RD.swap15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 14)) :
    RD fork code msg g e0 (pc + 1) (x15 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 14 h hdec rfl

theorem RD.swap16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: t) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap 15)) :
    RD fork code msg g e0 (pc + 1) (x16 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x0 :: t) mem rdata st (C + 3) :=
  RD.swap 15 h hdec rfl

theorem RD.push1 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 1)) (harg : pushData code pc 1 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 2) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push2 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 2)) (harg : pushData code pc 2 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 3) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push3 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 3)) (harg : pushData code pc 3 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 4) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push4 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 4)) (harg : pushData code pc 4 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 5) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push5 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 5)) (harg : pushData code pc 5 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 6) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push6 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 6)) (harg : pushData code pc 6 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 7) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push7 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 7)) (harg : pushData code pc 7 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 8) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push8 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 8)) (harg : pushData code pc 8 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 9) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push9 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 9)) (harg : pushData code pc 9 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 10) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push10 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 10)) (harg : pushData code pc 10 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 11) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push11 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 11)) (harg : pushData code pc 11 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 12) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push12 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 12)) (harg : pushData code pc 12 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 13) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push13 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 13)) (harg : pushData code pc 13 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 14) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push14 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 14)) (harg : pushData code pc 14 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 15) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push15 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 15)) (harg : pushData code pc 15 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 16) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push16 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 16)) (harg : pushData code pc 16 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 17) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push17 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 17)) (harg : pushData code pc 17 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 18) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push18 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 18)) (harg : pushData code pc 18 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 19) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push19 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 19)) (harg : pushData code pc 19 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 20) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push20 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 20)) (harg : pushData code pc 20 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 21) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push21 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 21)) (harg : pushData code pc 21 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 22) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push22 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 22)) (harg : pushData code pc 22 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 23) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push23 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 23)) (harg : pushData code pc 23 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 24) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push24 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 24)) (harg : pushData code pc 24 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 25) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push25 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 25)) (harg : pushData code pc 25 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 26) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push26 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 26)) (harg : pushData code pc 26 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 27) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push27 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 27)) (harg : pushData code pc 27 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 28) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push28 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 28)) (harg : pushData code pc 28 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 29) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push29 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 29)) (harg : pushData code pc 29 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 30) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push30 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 30)) (harg : pushData code pc 30 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 31) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push31 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 31)) (harg : pushData code pc 31 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 32) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.push32 {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push 32)) (harg : pushData code pc 32 = argv)
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 33) (argv :: stk) mem rdata st (C + 3) :=
  RD.pushConst argv h hdec (by decide) harg hov

theorem RD.log0 {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 0)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 0 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log1 {w1 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 1)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 1 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log2 {w1 w2 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 2)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 2 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log3 {w1 w2 w3 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2, w3] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 3)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 3 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log4 {w1 w2 w3 w4 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2, w3, w4] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 4)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 4 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

/-- `INVALID` (`0xFE`): EthLib has no opcode for the byte, so the cursor names the byte. -/
theorem RD.invalidHalt {stk : List U256} (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hlt : pc < code.size) (hbyte : code[pc] = 0xFE) : RDinvalid fork msg e0 :=
  RD.invalid h hlt hbyte

/-- LOGn in a static frame: it pays, then halts. -/
theorem RD.genLogStatic {n : Fin 5} {a b : U256} {words t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: (words ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log n)) (hn : n.val = words.length)
    (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.fail h (fun e hp => by
    have hs := step_of_pinned (run := logStep words.length) hp hdec (by rw [← hn]; instr_table)
    rw [logStep_cons hp.hStack] at hs
    simp only [hp.hMessage, hstatic] at hs
    rcases hc : GasMeter.charge e.gas (logCost words.length b +
        (extendMemory e.memory.size [(a, b)]).cost) with err | gas
    · rw [hc] at hs
      simp only [GasMeter.charge] at hc
      split at hc <;> cases hc
      right; simpa [bind, Except.bind, Functor.map, Except.map] using hs
    · rw [hc] at hs
      left; simpa [bind, Except.bind, Functor.map, Except.map, throw, throwThe,
        MonadExceptOf.throw] using hs) rfl (fun _ => rfl)

theorem RD.genLog0 {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 0)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 0 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log0Static {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 0)) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.genLogStatic h hdec rfl hstatic

theorem RD.genLog1 {w1 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 1)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 1 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log1Static {w1 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 1)) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.genLogStatic h hdec rfl hstatic

theorem RD.genLog2 {w1 w2 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 2)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 2 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log2Static {w1 w2 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 2)) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.genLogStatic h hdec rfl hstatic

theorem RD.genLog3 {w1 w2 w3 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2, w3] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 3)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 3 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log3Static {w1 w2 w3 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2, w3] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 3)) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.genLogStatic h hdec rfl hstatic

theorem RD.genLog4 {w1 w2 w3 w4 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2, w3, w4] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 4)) (hstatic : msg.isStatic = false) :
    RD fork code msg g e0 (pc + 1) t (grow mem [(a, b)]) rdata st
      (C + (logCost 4 b + growCost mem [(a, b)])) :=
  RD.genLog h hdec rfl hstatic

theorem RD.log4Static {w1 w2 w3 w4 : U256} {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: ([w1, w2, w3, w4] ++ t)) mem rdata st C)
    (hdec : opAt fork code pc = some (.log 4)) (hstatic : msg.isStatic = true) :
    RDstatic fork msg e0 :=
  RD.genLogStatic h hdec rfl hstatic

end Named

/-! ## Reads of accounts and of block hashes -/

section AccountReads

open Stele (unconstrained)

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}
  {pc' : Nat} {stk stk' : List U256} {mem' rdata' : ByteArray} {st' : TransactionState}

/-- A step that charges a price and goes on to a pinned frame, for `RD.exists_next`: the price
    may depend on parts of the frame the cursor does not pin, such as the accessed addresses. -/
theorem next_of_charged {e : Evm fork Nat} {cost : Nat} {f : Nat → Evm fork Nat}
    (hb : e.gas ≤ msg.gas) (hrun : e.running = true)
    (hs : step fork e = StepResult.next <$> (GasMeter.charge e.gas cost).map f)
    (hpost : ∀ gas, gas = e.gas - cost →
      Pinned code msg pc' stk' mem' rdata' st' (f gas) ∧ (f gas).gas = gas) :
    unconstrained (run fork msg.gas e) ∨
      ∃ e', run fork msg.gas e = run fork msg.gas e' ∧
        Pinned code msg pc' stk' mem' rdata' st' e' ∧ e'.gas ≤ e.gas := by
  by_cases hg : e.gas < cost
  · simp only [GasMeter.charge, hg, ite_true, Functor.map, Except.map] at hs
    exact Or.inl (unconstrained_of_step hb hrun (Or.inl ⟨_, hs, Or.inl rfl⟩))
  · simp only [GasMeter.charge, hg, ite_false, Functor.map, Except.map] at hs
    obtain ⟨hr, _⟩ := run_next_of_step (msg := msg) hb hrun hs
    obtain ⟨hp', hgas⟩ := hpost _ rfl
    exact Or.inr ⟨_, hr, hp', by omega⟩

/-- BALANCE: its price depends on whether the address was accessed, so the counter is
    existential. -/
theorem RD.balance {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .balance) :
    ∃ C', C ≤ C' ∧ RD fork code msg g e0 (pc + 1)
      ((st.getAccount (toAddressMasked a)).balance :: t) mem rdata st C' :=
  RD.exists_next h fun e hp _ hb => by
    have hs := step_of_pinned (run := balanceStep) hp hdec (by instr_table)
    rw [balanceStep_cons hp.hStack] at hs
    obtain ⟨acc, hacc⟩ := accessAddress_snd
      { e with stack := ⟨t, by have := e.stack.property; rw [hp.hStack] at this; simp at this; omega⟩ }
      (toAddressMasked a)
    simp only [hacc] at hs
    refine next_of_charged hb hp.hRunning hs fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage,
      by simp [hp.hPc], by simp [getAccount_of_dropReads hp.hState], hp.hMemory, hp.hReturnData,
      by simp [hp.hState], hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩

theorem RD.extcodehash {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .extcodehash) :
    ∃ C', C ≤ C' ∧ RD fork code msg g e0 (pc + 1)
      (codeHashWord (st.getAccount (toAddressMasked a)) :: t) mem rdata st C' := by
  have hfork : (.constantinople : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.exists_next h fun e hp _ hb => by
    have hs := step_of_pinned (run := extcodehashStep) hp hdec
      (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
        environmentStep, accountStep, hfork, HOrElse.hOrElse, OrElse.orElse, Option.orElse])
    rw [extcodehashStep_cons hp.hStack] at hs
    obtain ⟨acc, hacc⟩ := accessAddress_snd
      { e with stack := ⟨t, by have := e.stack.property; rw [hp.hStack] at this; simp at this; omega⟩ }
      (toAddressMasked a)
    simp only [hacc] at hs
    refine next_of_charged hb hp.hRunning hs fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage,
      by simp [hp.hPc], by simp [getAccount_of_dropReads hp.hState], hp.hMemory, hp.hReturnData,
      by simp [hp.hState], hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩

theorem RD.selfbalance
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .selfbalance) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) ((st.getAccount msg.currentTarget).balance :: stk) mem rdata
      st (C + 5) := by
  have hfork : (.istanbul : Fork) ≤ fork := since_le_of_opAt hdec
  exact RD.charged h hdec
    (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, hfork, HOrElse.hOrElse, OrElse.orElse, Option.orElse]; rfl)
    fun e hp _ => by
      refine ⟨_, readFrame_of_length_lt (by
        simp only [recordAccountRead]; exact room_of hp.hStack hov), fun gas _ =>
        ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [recordAccountRead, hp.hPc], ?_, hp.hMemory,
          hp.hReturnData, by simp [recordAccountRead, hp.hState], hp.hRunning, hp.hError,
          hp.hOutput⟩, rfl⟩⟩
      simp only [recordAccountRead, hp.hStack, hp.hMessage]
      rw [getAccount_of_dropReads (b := st) (by simp [hp.hState])]

end AccountReads

end Reasoning.Reach

/-! ## Selector dispatch

A solc dispatcher is a chain of arms `DUP1; PUSHw sel; EQ; PUSHk tgt; JUMPI`, and a split is the
same shape with `GT`.  The pcs of an arm are written as the chain of steppers produces them, so
a fold over arms needs no normalization.  The widths, selector and target are read from the code. -/

namespace Reasoning.Reach

open EthLib.Base EthLib.Execution.Evm GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- The width of the `PUSH` byte at `pc`, or 0 when there is none.  Read from the byte alone, at
    no fork: the layout of a dispatcher does not depend on the fork it runs under. -/
def pushWidthAt (code : ByteArray) (pc : Nat) : Fin 33 :=
  match code[pc]?.bind Op.decode with
  | some (.push n) => n
  | _ => 0

/-- A `PUSH` decoded at a fork has the width of its byte. -/
theorem pushWidthAt_of_opAt {code : ByteArray} {pc : Nat} {n : Fin 33}
    (h : opAt fork code pc = some (.push n)) : pushWidthAt code pc = n := by
  have hlt := lt_size_of_opAt h
  have hb := ofByte_of_opAt h
  simp only [Op.ofByte, Option.filter_eq_some_iff] at hb
  simp only [pushWidthAt, getElem?_pos code pc hlt, Option.bind_some, hb.1]

@[reducible] def armSelPc (armPc : Nat) : Nat := armPc + 1
@[reducible] def armCmpPc (armPc : Nat) (sw : Nat) : Nat := armPc + 1 + (1 + sw)
@[reducible] def armTgtPc (armPc : Nat) (sw : Nat) : Nat := armPc + 1 + (1 + sw) + 1
@[reducible] def armJumpiPc (armPc : Nat) (sw tw : Nat) : Nat :=
  armPc + 1 + (1 + sw) + 1 + (1 + tw)
@[reducible] def armNextPc (armPc : Nat) (sw tw : Nat) : Nat := armJumpiPc armPc sw tw + 1

/-- The width of the selector push of the arm at `armPc`. -/
@[reducible] def armSelWidth (code : ByteArray) (armPc : Nat) : Fin 33 :=
  pushWidthAt code (armSelPc armPc)
/-- The width of the target push of the arm at `armPc`. -/
@[reducible] def armTgtWidth (code : ByteArray) (armPc : Nat) : Fin 33 :=
  pushWidthAt code (armTgtPc armPc (armSelWidth code armPc))
/-- The selector (or pivot) the arm at `armPc` compares with. -/
@[reducible] def armSel (code : ByteArray) (armPc : Nat) : U256 :=
  pushData code (armSelPc armPc) (armSelWidth code armPc)
/-- The target the arm at `armPc` jumps to. -/
@[reducible] def armTgt (code : ByteArray) (armPc : Nat) : U256 :=
  pushData code (armTgtPc armPc (armSelWidth code armPc)) (armTgtWidth code armPc)
/-- The pc after the arm at `armPc`, where the next arm starts. -/
@[reducible] def armNext (code : ByteArray) (armPc : Nat) : Nat :=
  armNextPc armPc (armSelWidth code armPc) (armTgtWidth code armPc)

/-- The code at `armPc` is an arm comparing with `cmp`, its widths and pushes read from the code.
    Decidable on concrete code. -/
@[reducible] def armShape (fork : Fork) (code : ByteArray) (armPc : Nat) (cmp : Op) : Prop :=
  opAt fork code armPc = some (.dup 0)
  ∧ opAt fork code (armSelPc armPc) = some (.push (armSelWidth code armPc))
  ∧ (armSelWidth code armPc).val ≠ 0
  ∧ opAt fork code (armCmpPc armPc (armSelWidth code armPc)) = some cmp
  ∧ opAt fork code (armTgtPc armPc (armSelWidth code armPc)) =
      some (.push (armTgtWidth code armPc))
  ∧ (armTgtWidth code armPc).val ≠ 0
  ∧ opAt fork code (armJumpiPc armPc (armSelWidth code armPc) (armTgtWidth code armPc))
      = some .jumpi

/-- An `EQ` arm. -/
@[reducible] def armWellFormed (fork : Fork) (code : ByteArray) (armPc : Nat) : Prop :=
  armShape fork code armPc .eq

/-- A `GT` split. -/
@[reducible] def selectorSplitWellFormed (fork : Fork) (code : ByteArray) (splitPc : Nat) : Prop :=
  armShape fork code splitPc .gt

/-- An arm's shape at a fork holds at every later fork. -/
theorem armShape.mono {F : Fork} {code : ByteArray} {armPc : Nat} {cmp : Op} (hF : F ≤ fork)
    (h : armShape F code armPc cmp) : armShape fork code armPc cmp :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨opAt_mono hF h1, opAt_mono hF h2, h3, opAt_mono hF h4, opAt_mono hF h5, h6, opAt_mono hF h7⟩

section Arms

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- The arm up to its `JUMPI`, with the comparison's stepper as a hypothesis. -/
theorem RD.armToJumpi {cmp : Op} {f : U256 → U256 → U256} {armPc : Nat} {sw tw : Fin 33}
    {sel tgt selWord : U256} {rest : List U256}
    (h : RD fork code msg g e0 armPc (selWord :: rest) mem rdata st C)
    (hdup : opAt fork code armPc = some (.dup 0))
    (hpushS : opAt fork code (armSelPc armPc) = some (.push sw)) (hsw : sw.val ≠ 0)
    (hsel : pushData code (armSelPc armPc) sw = sel)
    (hcmp : opAt fork code (armCmpPc armPc sw) = some cmp)
    (hpushT : opAt fork code (armTgtPc armPc sw) = some (.push tw)) (htw : tw.val ≠ 0)
    (htgt : pushData code (armTgtPc armPc sw) tw = tgt)
    (hstep : ∀ {C'}, RD fork code msg g e0 (armCmpPc armPc sw) (sel :: selWord :: selWord :: rest)
        mem rdata st C' → opAt fork code (armCmpPc armPc sw) = some cmp →
      RD fork code msg g e0 (armCmpPc armPc sw + 1) (f sel selWord :: selWord :: rest)
        mem rdata st (C' + 3))
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armJumpiPc armPc sw tw) (tgt :: f sel selWord :: selWord :: rest)
      mem rdata st (C + 3 + 3 + 3 + 3) :=
  have h1 := RD.dup 0 h hdup rfl (by simp only [List.length_cons]; omega)
  have h2 := RD.pushConst sel h1 hpushS hsw hsel (by simp only [List.length_cons]; omega)
  have h3 := hstep h2 hcmp
  RD.pushConst tgt h3 hpushT htw htgt (by simp only [List.length_cons]; omega)

theorem RD.selectorArmTaken {armPc : Nat} {sw tw : Fin 33} {sel tgt selWord : U256}
    {rest : List U256}
    (h : RD fork code msg g e0 armPc (selWord :: rest) mem rdata st C)
    (hdup : opAt fork code armPc = some (.dup 0))
    (hpushS : opAt fork code (armSelPc armPc) = some (.push sw)) (hsw : sw.val ≠ 0)
    (hsel : pushData code (armSelPc armPc) sw = sel)
    (heq : opAt fork code (armCmpPc armPc sw) = some .eq)
    (hpushT : opAt fork code (armTgtPc armPc sw) = some (.push tw)) (htw : tw.val ≠ 0)
    (htgt : pushData code (armTgtPc armPc sw) tw = tgt)
    (hjumpi : opAt fork code (armJumpiPc armPc sw tw) = some .jumpi)
    (hb : equal sel selWord ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) tgt.toNat = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 tgt.toNat (selWord :: rest) mem rdata st (C + 22) :=
  RD.jumpiT (RD.armToJumpi h hdup hpushS hsw hsel heq hpushT htw htgt (fun h' hd => RD.eq h' hd)
    hov) hjumpi hb hjd

theorem RD.selectorArmNotTaken {armPc : Nat} {sw tw : Fin 33} {sel tgt selWord : U256}
    {rest : List U256}
    (h : RD fork code msg g e0 armPc (selWord :: rest) mem rdata st C)
    (hdup : opAt fork code armPc = some (.dup 0))
    (hpushS : opAt fork code (armSelPc armPc) = some (.push sw)) (hsw : sw.val ≠ 0)
    (hsel : pushData code (armSelPc armPc) sw = sel)
    (heq : opAt fork code (armCmpPc armPc sw) = some .eq)
    (hpushT : opAt fork code (armTgtPc armPc sw) = some (.push tw)) (htw : tw.val ≠ 0)
    (htgt : pushData code (armTgtPc armPc sw) tw = tgt)
    (hjumpi : opAt fork code (armJumpiPc armPc sw tw) = some .jumpi)
    (hb : equal sel selWord = 0) (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armNextPc armPc sw tw) (selWord :: rest) mem rdata st (C + 22) :=
  RD.jumpiNT (RD.armToJumpi h hdup hpushS hsw hsel heq hpushT htw htgt (fun h' hd => RD.eq h' hd)
    hov) hjumpi hb

theorem RD.selectorSplitTaken {splitPc : Nat} {sw tw : Fin 33} {pivot tgt selWord : U256}
    {rest : List U256}
    (h : RD fork code msg g e0 splitPc (selWord :: rest) mem rdata st C)
    (hdup : opAt fork code splitPc = some (.dup 0))
    (hpushS : opAt fork code (armSelPc splitPc) = some (.push sw)) (hsw : sw.val ≠ 0)
    (hsel : pushData code (armSelPc splitPc) sw = pivot)
    (hgt : opAt fork code (armCmpPc splitPc sw) = some .gt)
    (hpushT : opAt fork code (armTgtPc splitPc sw) = some (.push tw)) (htw : tw.val ≠ 0)
    (htgt : pushData code (armTgtPc splitPc sw) tw = tgt)
    (hjumpi : opAt fork code (armJumpiPc splitPc sw tw) = some .jumpi)
    (hb : greaterThan pivot selWord ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) tgt.toNat = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 tgt.toNat (selWord :: rest) mem rdata st (C + 22) :=
  RD.jumpiT (RD.armToJumpi h hdup hpushS hsw hsel hgt hpushT htw htgt (fun h' hd => RD.gt h' hd)
    hov) hjumpi hb hjd

theorem RD.selectorSplitNotTaken {splitPc : Nat} {sw tw : Fin 33} {pivot tgt selWord : U256}
    {rest : List U256}
    (h : RD fork code msg g e0 splitPc (selWord :: rest) mem rdata st C)
    (hdup : opAt fork code splitPc = some (.dup 0))
    (hpushS : opAt fork code (armSelPc splitPc) = some (.push sw)) (hsw : sw.val ≠ 0)
    (hsel : pushData code (armSelPc splitPc) sw = pivot)
    (hgt : opAt fork code (armCmpPc splitPc sw) = some .gt)
    (hpushT : opAt fork code (armTgtPc splitPc sw) = some (.push tw)) (htw : tw.val ≠ 0)
    (htgt : pushData code (armTgtPc splitPc sw) tw = tgt)
    (hjumpi : opAt fork code (armJumpiPc splitPc sw tw) = some .jumpi)
    (hb : greaterThan pivot selWord = 0) (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armNextPc splitPc sw tw) (selWord :: rest) mem rdata st (C + 22) :=
  RD.jumpiNT (RD.armToJumpi h hdup hpushS hsw hsel hgt hpushT htw htgt (fun h' hd => RD.gt h' hd)
    hov) hjumpi hb

/-! ### Arms read from the code -/

theorem RD.selectorArmTakenAuto {armPc : Nat} {selWord : U256} {rest : List U256}
    (h : RD fork code msg g e0 armPc (selWord :: rest) mem rdata st C)
    (hwf : armWellFormed fork code armPc)
    (hb : equal (armSel code armPc) selWord ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) (armTgt code armPc).toNat = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armTgt code armPc).toNat (selWord :: rest) mem rdata st
      (C + 22) :=
  let ⟨hdup, hS, hsw, heq, hT, htw, hj⟩ := hwf
  RD.selectorArmTaken h hdup hS hsw rfl heq hT htw rfl hj hb hjd hov

theorem RD.selectorArmNotTakenAuto {armPc : Nat} {selWord : U256} {rest : List U256}
    (h : RD fork code msg g e0 armPc (selWord :: rest) mem rdata st C)
    (hwf : armWellFormed fork code armPc)
    (hb : equal (armSel code armPc) selWord = 0) (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armNext code armPc) (selWord :: rest) mem rdata st (C + 22) :=
  let ⟨hdup, hS, hsw, heq, hT, htw, hj⟩ := hwf
  RD.selectorArmNotTaken h hdup hS hsw rfl heq hT htw rfl hj hb hov

theorem RD.selectorSplitTakenAuto {splitPc : Nat} {selWord : U256} {rest : List U256}
    (h : RD fork code msg g e0 splitPc (selWord :: rest) mem rdata st C)
    (hwf : selectorSplitWellFormed fork code splitPc)
    (hb : greaterThan (armSel code splitPc) selWord ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) (armTgt code splitPc).toNat = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armTgt code splitPc).toNat (selWord :: rest) mem rdata st
      (C + 22) :=
  let ⟨hdup, hS, hsw, hgt, hT, htw, hj⟩ := hwf
  RD.selectorSplitTaken h hdup hS hsw rfl hgt hT htw rfl hj hb hjd hov

theorem RD.selectorSplitNotTakenAuto {splitPc : Nat} {selWord : U256} {rest : List U256}
    (h : RD fork code msg g e0 splitPc (selWord :: rest) mem rdata st C)
    (hwf : selectorSplitWellFormed fork code splitPc)
    (hb : greaterThan (armSel code splitPc) selWord = 0) (hov : rest.length + 3 ≤ 1024) :
    RD fork code msg g e0 (armNext code splitPc) (selWord :: rest) mem rdata st (C + 22) :=
  let ⟨hdup, hS, hsw, hgt, hT, htw, hj⟩ := hwf
  RD.selectorSplitNotTaken h hdup hS hsw rfl hgt hT htw rfl hj hb hov

/-- The pc of the `n`-th arm from `start`. -/
def nthArmPc (code : ByteArray) (start : Nat) : Nat → Nat
  | 0 => start
  | n + 1 => nthArmPc code (armNext code start) n

/-- The dispatcher fold: skip arms `0 … i-1`, none of which matches, and take arm `i`. -/
theorem RD.dispatchTo {selWord : U256} {rest : List U256} (bodyPC : Nat) :
    ∀ (i : Nat) {start C : Nat},
      RD fork code msg g e0 start (selWord :: rest) mem rdata st C →
      (∀ j, j ≤ i → armWellFormed fork code (nthArmPc code start j)) →
      (∀ j, j < i → equal (armSel code (nthArmPc code start j)) selWord = 0) →
      equal (armSel code (nthArmPc code start i)) selWord ≠ 0 →
      isValidJumpDest (validJumpDestinations code)
        (armTgt code (nthArmPc code start i)).toNat = true →
      (armTgt code (nthArmPc code start i)).toNat = bodyPC →
      rest.length + 3 ≤ 1024 →
      ∃ C', RD fork code msg g e0 bodyPC (selWord :: rest) mem rdata st C' := by
  intro i
  induction i with
  | zero =>
    intro start C h hwf _ htake hjd hbody hov
    exact ⟨_, hbody ▸ h.selectorArmTakenAuto (hwf 0 (Nat.le_refl 0)) htake hjd hov⟩
  | succ n ih =>
    intro start C h hwf heq0 htake hjd hbody hov
    exact ih (h.selectorArmNotTakenAuto (hwf 0 (Nat.zero_le _)) (heq0 0 (Nat.succ_pos n)) hov)
      (fun j hj => hwf (j + 1) (by omega)) (fun j hj => heq0 (j + 1) (by omega))
      htake hjd hbody hov

end Arms

end Reasoning.Reach

/-! ## Calls -/

namespace Reasoning.Reach

open EthLib.Base EthLib.Execution.Evm GasCosts
open EthLib.Execution.Evm.Logic (Route Routes instruction_call messageInstruction_call
  instruction_staticcall messageInstruction_staticcall instruction_delegatecall
  messageInstruction_delegatecall instruction_callcode messageInstruction_callcode routeAddr routeCode routeState routeSub routeCost
  callStep_of_routes callStep_child_of_routes resumeCall_eq)
open EthLib.Execution.State (TransactionState)
open Stele (unconstrained messageCall callAccesses callMessageOf callRuns calleeOf codeAt)

variable {fork : Fork}

/-- The runner of messages fails only with an error that aborts. -/
theorem runChild_aborts (bound : Nat) (caller : Evm fork Nat) (m : Message fork)
    (lt : m.gas < bound) (err : EvmError)
    (h : EVM.runChild (Meter := Nat) fork bound caller m lt = .error err) : err.aborts = true := by
  unfold EVM.runChild at h
  split at h
  · exact (aborts_of_process_eq_error m.gas m rfl).1 _ _ _ _ _ h
  · exact (aborts_of_process_eq_error m.gas m rfl).2 _ _ _ _ _ h

/-- A run within its bound fails only with an error that aborts. -/
theorem aborts_of_run_eq_error {bound : Nat} {e : Evm fork Nat} {err : EvmError}
    (hb : e.gas ≤ bound) (h : run fork bound e = .error err) : err.aborts = true := by
  rw [run_eq (e := e) hb] at h
  exact aborts_of_runFrame_eq_error (runChild_aborts bound) h

/-- A step that sends a message whose run fails: the whole run fails with that error. -/
theorem run_of_step_child_error {bound : Nat} {e caller : Evm fork Nat} {m : Message fork}
    {resume : Evm fork Nat → Except EvmError (Evm fork Nat)} {err : EvmError}
    (hb : e.gas ≤ bound) (hrun : e.running = true)
    (hs : step fork e = .ok (.child caller m resume)) (lt : m.gas < bound)
    (ran : EVM.runChild (Meter := Nat) fork bound caller m lt = .error err) :
    run fork bound e = .error err := by
  rw [run_eq (e := e) hb, runFrame_unfold]
  simp only [hrun, dite_true]
  split <;> rename_i heq <;> rw [hs] at heq <;> cases heq
  split <;> rename_i hchild
  · rw [ran] at hchild
    cases hchild
    rfl
  · rw [ran] at hchild
    cases hchild

/-- A step that sends a message whose run ends with `child`, and resumes to `after`. -/
theorem run_of_step_child {bound : Nat} {e caller after : Evm fork Nat} {m : Message fork}
    {resume : Evm fork Nat → Except EvmError (Evm fork Nat)}
    {child : { child : Evm fork Nat // GasMeter.gasHeld child.gas ≤ m.gas }}
    (hb : e.gas ≤ bound) (hrun : e.running = true)
    (hs : step fork e = .ok (.child caller m resume)) (lt : m.gas < bound)
    (ran : EVM.runChild (Meter := Nat) fork bound caller m lt = .ok child)
    (resumed : resume child.1 = .ok after) :
    run fork bound e = run fork bound after ∧ after.gas ≤ e.gas := by
  have hlow := (step_decreases fork hrun hs).2 child.1 after child.2 resumed
  have hle : after.gas ≤ e.gas := gasHeld_le_of_measure_lt hlow
  refine ⟨?_, hle⟩
  rw [run_eq (e := e) hb, run_eq (e := after) (Nat.le_trans hle hb)]
  exact runFrame_of_step_eq_child hrun hs lt ran resumed

theorem getCode_dropReads (st : TransactionState) (h : Hash32) :
    (dropReads st).getCode h = st.getCode h := rfl

theorem routes_of_dropReads {a b : TransactionState} (h : dropReads a = dropReads b)
    {c : ByteArray} {route : Route} (hr : Routes fork b c route) : Routes fork a c route :=
  hr.congr fun addr => by
    rw [← getCode_dropReads a, ← getAccount_dropReads a, h, getCode_dropReads,
      getAccount_dropReads]

/-- Stele's callee of a call along a route is the route's. -/
theorem calleeOf_of_routes {e : Evm fork Nat} {addr : Address} {c : ByteArray} {route : Route}
    (hc : e.state.getCode (e.state.getAccount addr).codeHash = .ok c)
    (hr : Routes fork e.state c route) :
    calleeOf e addr = ⟨routeAddr addr route, routeCode c route, route.isSome, 0⟩ := by
  rcases route with _ | ⟨d, c'⟩
  · by_cases hpec : Fork.pectra ≤ fork
    · simp [calleeOf, codeAt, hc, hpec, hr hpec, routeAddr, routeCode]
    · simp [calleeOf, codeAt, hc, hpec, routeAddr, routeCode]
  · obtain ⟨h1, h2, h3⟩ := hr
    simp [calleeOf, codeAt, hc, h1, h2, h3, routeAddr, routeCode]

/-- Stele's accesses of a call along a route, from Berlin, are EthLib's. -/
theorem callAccesses_of_routes (hfork : .berlin ≤ fork) {e : Evm fork Nat} {addr : Address}
    {c : ByteArray} {route : Route}
    (hc : e.state.getCode (e.state.getAccount addr).codeHash = .ok c)
    (hr : Routes fork e.state c route) :
    callAccesses e addr = { e with
      state := (routeState (e.state.recordAccountRead addr) route).recordAccountRead
        e.message.currentTarget
      substate := routeSub { e.substate with
        accessedAddresses := e.substate.accessedAddresses.insert addr } route } := by
  have hc1 : (e.state.recordAccountRead addr).getCode
      ((e.state.recordAccountRead addr).getAccount addr).codeHash = .ok c := hc
  rcases route with _ | ⟨d, c'⟩
  · have hnd : (if fork ≥ .pectra then delegatedAddress c else none) = none := by
      split
      · exact hr ‹_›
      · rfl
    simp only [callAccesses, accessAddress, recordAccountRead, codeAt, ge_iff_le, hfork, ite_true,
      hc1, hnd, routeState, routeSub]
  · obtain ⟨h1, h2, h3⟩ := hr
    have hd : (if fork ≥ .pectra then delegatedAddress c else none) = some d := by
      simp [h1, h2]
    simp only [callAccesses, accessAddress, recordAccountRead, codeAt, ge_iff_le, hfork, ite_true,
      hc1, hd, routeState, routeSub]

/-- `processMessage` on equal messages, states and substates. -/
theorem processMessage_congr {m m' : Message fork} {s s' : TransactionState} {sub sub' : Substate}
    (hm : m = m') (hs : s = s') (hsub : sub = sub') :
    Subtype.val <$> processMessage (Meter := Nat) fork m s sub =
      Subtype.val <$> processMessage (Meter := Nat) fork m' s' sub' := by
  subst hm hs hsub; rfl

section Calls

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- The cursor after a step that sends `m` from `caller` and resumes with `resumeCall`: the
    callee's frame is existential, and satisfies `R` unless the run is unconstrained. -/
theorem RD.callCore {e caller : Evm fork Nat} {m : Message fork} {o osz : U256} {t : List U256}
    {mem' : ByteArray} {R : Evm fork Nat → Prop}
    (hrun0 : run fork msg.gas e0 = run fork msg.gas e) (hrunning : e.running = true)
    (hgas : e.gas = g - C) (hC : C ≤ g) (hg : g ≤ msg.gas)
    (hs : step fork e = .ok (.child caller m (resumeCall fork caller 0 o osz)))
    (hcode : caller.code = code) (hjd : caller.validJumpDestinations = validJumpDestinations code)
    (hmsg : caller.message = msg) (hpc : caller.pc = pc) (hstk : caller.stack.val = t)
    (hmem : caller.memory = mem') (hrn : caller.running = true) (herr : caller.error = none)
    (hout : caller.output = .empty) (hlen : t.length < STACK_LIMIT)
    (hR : ∀ lt child, EVM.runChild (Meter := Nat) fork msg.gas caller m lt = .ok child →
      R child.1) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite mem' o.toNat (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨ R child) := by
  have hb : e.gas ≤ msg.gas := by omega
  have lt : m.gas < msg.gas := Nat.lt_of_lt_of_le (step_decreases fork hrunning hs).1 hb
  have hlen : caller.stack.val.length < STACK_LIMIT := by rw [hstk]; exact hlen
  rcases hc : EVM.runChild (Meter := Nat) fork msg.gas caller m lt with err | child
  · have hu : unconstrained (run fork msg.gas e0) := by
      rw [hrun0]
      exact Or.inr ⟨err, run_of_step_child_error hb hrunning hs lt hc,
        runChild_aborts _ _ _ _ _ hc⟩
    exact ⟨C, e0, Nat.le_refl C, Or.inl hu, Or.inl hu⟩
  obtain ⟨after, hres, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, _, hc13⟩ :=
    resumeCall_eq (fork := fork) (child := child.1) (o := o) (osz := osz) hlen
  obtain ⟨hr, hle⟩ := run_of_step_child hb hrunning hs lt hc hres
  refine ⟨g - after.gas, child.1, by omega, Or.inr ⟨after, hrun0.trans hr,
    ⟨hc1.trans hcode, hc2.trans hjd, hc3.trans hmsg, by rw [hc4, hpc], by rw [hc5, hstk],
      by rw [hc6, hmem], hc13, by rw [hc11, incorporateChild_eq], hc8.trans hrn, hc9.trans herr,
      hc10.trans hout⟩, by omega, by omega, hg⟩, Or.inr (hR lt child hc)⟩

/-- A call that sends no value of its own (CALL or CALLCODE with value 0, DELEGATECALL,
    STATICCALL), from Berlin, to an address whose code `calleeCode` runs along `route`.

    The callee's frame `child` is existential: the cursor goes on with its status and output,
    and the state it ends with.  Unless the run is unconstrained, `child` is the outcome of
    Stele's `messageCall` from a frame of the cursor. -/
theorem RD.callKind {kind : CallKind} {op : Op} {ga a i isz o osz : U256} {t : List U256}
    {calleeCode : ByteArray} {route : Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc
      (ga :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: t))
      mem rdata st C)
    (hdec : opAt fork code pc = some op)
    (hnone : instruction (Meter := Nat) fork op = none)
    (hmsg : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat
          (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          messageCall fork kind e (toAddressMasked a) 0
            (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) := by
  rcases h with hu | ⟨e, hrun, hp, hgas, hC, hg⟩
  · exact ⟨C, e0, Nat.le_refl C, Or.inl hu, Or.inl hu⟩
  have hb : e.gas ≤ msg.gas := by omega
  have hlt : e.pc < e.code.size := by rw [hp.hPc, hp.hCode]; exact lt_size_of_opAt hdec
  have hdec' : Op.ofByte fork e.code[e.pc] = some op := by
    have := ofByte_of_opAt hdec
    simp only [hp.hPc, hp.hCode]
    exact this
  have hs : step fork e = callStep kind e := step_of_messageInstruction hlt hdec' hnone hmsg
  have hcode' : e.state.getCode (e.state.getAccount (toAddressMasked a)).codeHash =
      .ok calleeCode := by
    rw [← getCode_dropReads e.state, ← getAccount_dropReads e.state, hp.hState, getCode_dropReads,
      getAccount_dropReads]; exact hcode
  have hroute' : Routes fork e.state calleeCode route := routes_of_dropReads hp.hState hroute
  have hlen : t.length < STACK_LIMIT := by
    have := e.stack.property
    rw [hp.hStack] at this
    cases kind <;> simp [CallKind.sendsValue, STACK_LIMIT] at this ⊢ <;> omega
  have fin : unconstrained (run fork msg.gas e) → ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat
          (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          messageCall fork kind e (toAddressMasked a) 0
            (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) := fun hu' =>
    have hu0 : unconstrained (run fork msg.gas e0) := by rw [hrun]; exact hu'
    ⟨C, e0, Nat.le_refl C, Or.inl hu0, Or.inl hu0⟩
  obtain ⟨stack, hstack, hcs⟩ := callStep_of_routes hfork hp.hStack hcode' hroute' rfl rfl rfl
  have hs0 := hs
  rw [hcs] at hs
  split at hs
  · exact fin (unconstrained_of_step hb hp.hRunning (Or.inl ⟨_, hs, Or.inl rfl⟩))
  split at hs
  · exact fin (unconstrained_of_step hb hp.hRunning (Or.inr ⟨_, hs, rfl, rfl⟩))
  split at hs
  · exact fin (unconstrained_of_step hb hp.hRunning (Or.inr ⟨_, hs, rfl, rfl⟩))
  rename_i c3
  have hgas' : callBaseCost fork (decide (toAddressMasked a ∉ e.substate.accessedAddresses)) +
      routeCost fork (e.substate.accessedAddresses.insert (toAddressMasked a)) route +
      (extendMemory e.memory.size [(i, isz), (o, osz)]).cost ≤ e.gas := by
    simp only [messageCallGas, messageCallGasUsing] at c3
    omega
  obtain ⟨stack', hstack', hch⟩ := callStep_child_of_routes hfork hp.hStack hcode' hroute'
    (by rw [hp.hMessage]; exact hdepth) hgas'
  rw [hch] at hs0
  simp only at hs0
  exact RD.callCore hrun hp.hRunning hgas hC hg hs0
    (by simp [callerFrame, recordAccountRead, hp.hCode])
    (by simp [callerFrame, recordAccountRead, hp.hJumps])
    (by simp [callerFrame, recordAccountRead, hp.hMessage])
    (by simp [callerFrame, recordAccountRead, hp.hPc])
    (by simp [callerFrame, recordAccountRead, hstack'])
    (by simp [callerFrame, recordAccountRead, grow, hp.hMemory])
    (by simp [callerFrame, recordAccountRead, hp.hRunning])
    (by simp [callerFrame, recordAccountRead, hp.hError])
    (by simp [callerFrame, recordAccountRead, hp.hOutput]) hlen
    (fun lt child hc => ⟨e, hp.hMessage, hp.hState, by
      refine Stele.messageCall.callMade
        (messageCallGas fork 0 ga.toNat e.gas (extendMemory e.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (decide (toAddressMasked a ∉ e.substate.accessedAddresses)) +
            routeCost fork (e.substate.accessedAddresses.insert (toAddressMasked a)) route)).subCall
        0 child.1 ?runs ?proc
      case runs => exact ⟨by simp [BitVec.le_def], by rw [hp.hMessage]; exact hdepth⟩
      case proc =>
        unfold EVM.runChild at hc
        have hc' : processMessage fork _ _ _ = .ok child := hc
        refine Eq.trans (processMessage_congr ?hm ?hs ?hsub)
          (congrArg (Subtype.val <$> ·) hc')
        case hm =>
          simp [callMessageOf, calleeOf_of_routes hcode' hroute', grow, hp.hMemory, callMessage,
            callerFrame, recordAccountRead]
        case hs =>
          simp [callAccesses_of_routes hfork hcode' hroute', callerFrame, recordAccountRead]
        case hsub =>
          simp [callAccesses_of_routes hfork hcode' hroute', callerFrame, recordAccountRead]⟩)

/-! ### The call opcodes, sending no value -/

theorem RD.call {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray} {route : Route}
    (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: 0 :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .call)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat
          (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          messageCall fork .call e (toAddressMasked a) 0
            (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) :=
  RD.callKind (kind := .call) hfork h hdec instruction_call messageInstruction_call hcode hroute
    hdepth

theorem RD.staticcall {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .staticcall)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat
          (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          messageCall fork .staticcall e (toAddressMasked a) 0
            (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) :=
  RD.callKind (kind := .staticcall) hfork h hdec instruction_staticcall
    (messageInstruction_staticcall (Nat.le_trans (by decide) hfork)) hcode hroute hdepth

theorem RD.delegatecall {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .delegatecall)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat
          (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          messageCall fork .delegatecall e (toAddressMasked a) 0
            (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) :=
  RD.callKind (kind := .delegatecall) hfork h hdec instruction_delegatecall
    (messageInstruction_delegatecall (Nat.le_trans (by decide) hfork)) hcode hroute hdepth

theorem RD.callcode {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: 0 :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .callcode)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route) (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat
          (child.output.extract 0 (min osz.toNat child.output.size)))
        child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          messageCall fork .callcode e (toAddressMasked a) 0
            (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) :=
  RD.callKind (kind := .callcode) hfork h hdec instruction_callcode messageInstruction_callcode
    hcode hroute hdepth

/-- A call that sends no value, from Berlin, at the depth limit: it runs no message, pushes 0
    and empties the return data (`messageCall.callNotMade`). -/
theorem RD.callKindDepthLimit {kind : CallKind} {op : Op} {ga a i isz o osz : U256}
    {t : List U256} {calleeCode : ByteArray} {route : Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc
      (ga :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: t))
      mem rdata st C)
    (hdec : opAt fork code pc = some op)
    (hnone : instruction (Meter := Nat) fork op = none)
    (hmsg : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route)
    (hdepth : STACK_DEPTH_LIMIT < msg.depth + 1) :
    ∃ C', C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) (0 :: t) (grow mem [(i, isz), (o, osz)]) .empty st C' := by
  refine RD.exists_next h fun e hp _ hb => ?_
  have hlt : e.pc < e.code.size := by rw [hp.hPc, hp.hCode]; exact lt_size_of_opAt hdec
  have hdec' : Op.ofByte fork e.code[e.pc] = some op := by
    have := ofByte_of_opAt hdec
    simp only [hp.hPc, hp.hCode]
    exact this
  have hs : step fork e = callStep kind e := step_of_messageInstruction hlt hdec' hnone hmsg
  have hcode' : e.state.getCode (e.state.getAccount (toAddressMasked a)).codeHash =
      .ok calleeCode := by
    rw [← getCode_dropReads e.state, ← getAccount_dropReads e.state, hp.hState, getCode_dropReads,
      getAccount_dropReads]; exact hcode
  have hroute' : Routes fork e.state calleeCode route := routes_of_dropReads hp.hState hroute
  have hlen : t.length < STACK_LIMIT := by
    have := e.stack.property
    rw [hp.hStack] at this
    cases kind <;> simp [CallKind.sendsValue, STACK_LIMIT] at this ⊢ <;> omega
  obtain ⟨stack, hstack, hcs⟩ := callStep_of_routes hfork hp.hStack hcode' hroute' rfl rfl rfl
  rw [hcs] at hs
  split at hs
  · exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inl ⟨_, hs, Or.inl rfl⟩))
  split at hs
  · exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inr ⟨_, hs, rfl, rfl⟩))
  split at hs
  · exact Or.inl (unconstrained_of_step hb hp.hRunning (Or.inr ⟨_, hs, rfl, rfl⟩))
  have hd : e.message.depth + 1 > STACK_DEPTH_LIMIT := by rw [hp.hMessage]; exact hdepth
  have hroom : ¬ stack.val.length = STACK_LIMIT := by rw [hstack]; omega
  simp [finishCall, finishCallUsing, genericCall, keepReads, hd, skipCall, pushWord, Stack.push,
    hroom, advance, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, callerFrame,
    recordAccountRead, refillStateGas] at hs
  obtain ⟨hr, hle⟩ := run_next_of_step (msg := msg) hb hp.hRunning hs
  refine Or.inr ⟨_, hr, ⟨by simp [EthLib.Execution.Evm.advance, hp.hCode],
    by simp [EthLib.Execution.Evm.advance, hp.hJumps],
    by simp [EthLib.Execution.Evm.advance, hp.hMessage],
    by simp [EthLib.Execution.Evm.advance, hp.hPc],
    by simp [EthLib.Execution.Evm.advance, hstack],
    by simp [EthLib.Execution.Evm.advance, grow, hp.hMemory],
    by simp [EthLib.Execution.Evm.advance], ?_,
    by simp [EthLib.Execution.Evm.advance, hp.hRunning],
    by simp [EthLib.Execution.Evm.advance, hp.hError],
    by simp [EthLib.Execution.Evm.advance, hp.hOutput]⟩, hle⟩
  cases route <;> simp [EthLib.Execution.Evm.advance, routeState, hp.hState]

theorem RD.callDepthLimit {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: 0 :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .call)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : Routes fork st calleeCode route) (hdepth : STACK_DEPTH_LIMIT < msg.depth + 1) :
    ∃ C', C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) (0 :: t) (grow mem [(i, isz), (o, osz)]) .empty st C' :=
  RD.callKindDepthLimit (kind := .call) hfork h hdec instruction_call messageInstruction_call
    hcode hroute hdepth

end Calls

end Reasoning.Reach

/-! ## Loops and running out of gas -/

namespace Reasoning.Reach

open EthLib.Base EthLib.Execution.Evm GasCosts
open EthLib.Execution.State (TransactionState)
open Stele (unconstrained)

variable {fork : Fork}

section Loops

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}

/-- A loop at `header` with a variant `v` and a carried value `a`, whose cursor depends on `a`:
    each turn lowers the variant, and at 0 the loop leaves to `exit`. -/
theorem RD.whileLoopGen {α : Type} (header exit : Nat) (Inv : Nat → α → Prop)
    (stk : α → List U256) (mem rdata : α → ByteArray) (st : α → TransactionState)
    (exitStk : α → List U256) (exitMem exitRdata : α → ByteArray)
    (exitSt : α → TransactionState)
    (hexit : ∀ a, Inv 0 a → ∀ C,
      RD fork code msg g e0 header (stk a) (mem a) (rdata a) (st a) C →
      ∃ C', RD fork code msg g e0 exit (exitStk a) (exitMem a) (exitRdata a) (exitSt a) C')
    (hbody : ∀ v a, Inv (v + 1) a → ∀ C,
      RD fork code msg g e0 header (stk a) (mem a) (rdata a) (st a) C →
      ∃ a' C', Inv v a' ∧ RD fork code msg g e0 header (stk a') (mem a') (rdata a') (st a') C') :
    ∀ v a, Inv v a → ∀ C,
      RD fork code msg g e0 header (stk a) (mem a) (rdata a) (st a) C →
      ∃ a' C', Inv 0 a' ∧
        RD fork code msg g e0 exit (exitStk a') (exitMem a') (exitRdata a') (exitSt a') C' := by
  intro v
  induction v with
  | zero =>
    intro a hinv C h
    obtain ⟨C', h'⟩ := hexit a hinv C h
    exact ⟨a, C', hinv, h'⟩
  | succ n ih =>
    intro a hinv C h
    obtain ⟨a', C', hinv', h'⟩ := hbody n a hinv C h
    exact ih a' hinv' C' h'

/-- A loop that carries stack, memory and state, and leaves with the memory and state it has. -/
theorem RD.whileLoopCarryFull {α : Type} {rdata : ByteArray} (header exit : Nat)
    (Inv : Nat → α → Prop) (stk : α → List U256) (mem : α → ByteArray)
    (st : α → TransactionState) (exitStk : α → List U256)
    (hexit : ∀ a, Inv 0 a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata (st a) C →
      ∃ C', RD fork code msg g e0 exit (exitStk a) (mem a) rdata (st a) C')
    (hbody : ∀ v a, Inv (v + 1) a → ∀ C,
      RD fork code msg g e0 header (stk a) (mem a) rdata (st a) C →
      ∃ a' C', Inv v a' ∧ RD fork code msg g e0 header (stk a') (mem a') rdata (st a') C') :
    ∀ v a, Inv v a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata (st a) C →
      ∃ a' C', Inv 0 a' ∧ RD fork code msg g e0 exit (exitStk a') (mem a') rdata (st a') C' :=
  RD.whileLoopGen header exit Inv stk mem (fun _ => rdata) st exitStk mem (fun _ => rdata) st
    hexit hbody

/-- A loop that carries stack and memory, and leaves with a memory of its own. -/
theorem RD.whileLoopCarryExit {α : Type} {rdata : ByteArray} {st : TransactionState}
    (header exit : Nat) (Inv : Nat → α → Prop) (stk : α → List U256) (mem : α → ByteArray)
    (exitStk : α → List U256) (exitMem : α → ByteArray)
    (hexit : ∀ a, Inv 0 a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata st C →
      ∃ C', RD fork code msg g e0 exit (exitStk a) (exitMem a) rdata st C')
    (hbody : ∀ v a, Inv (v + 1) a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata st C →
      ∃ a' C', Inv v a' ∧ RD fork code msg g e0 header (stk a') (mem a') rdata st C') :
    ∀ v a, Inv v a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata st C →
      ∃ a' C', Inv 0 a' ∧ RD fork code msg g e0 exit (exitStk a') (exitMem a') rdata st C' :=
  RD.whileLoopGen header exit Inv stk mem (fun _ => rdata) (fun _ => st) exitStk exitMem
    (fun _ => rdata) (fun _ => st) hexit hbody

/-- A loop that carries stack and memory. -/
theorem RD.whileLoopCarry {α : Type} {rdata : ByteArray} {st : TransactionState}
    (header exit : Nat) (Inv : Nat → α → Prop) (stk : α → List U256) (mem : α → ByteArray)
    (exitStk : α → List U256)
    (hexit : ∀ a, Inv 0 a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata st C →
      ∃ C', RD fork code msg g e0 exit (exitStk a) (mem a) rdata st C')
    (hbody : ∀ v a, Inv (v + 1) a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata st C →
      ∃ a' C', Inv v a' ∧ RD fork code msg g e0 header (stk a') (mem a') rdata st C') :
    ∀ v a, Inv v a → ∀ C, RD fork code msg g e0 header (stk a) (mem a) rdata st C →
      ∃ a' C', Inv 0 a' ∧ RD fork code msg g e0 exit (exitStk a') (mem a') rdata st C' :=
  RD.whileLoopCarryExit header exit Inv stk mem exitStk mem hexit hbody

/-- A loop whose memory and state stay put, leaving with a fixed stack. -/
theorem RD.whileLoop {α : Type} {mem rdata : ByteArray} {st : TransactionState}
    (header exit : Nat) (Inv : Nat → α → Prop) (stk : α → List U256) (exitStk : List U256)
    (hexit : ∀ a, Inv 0 a → ∀ C, RD fork code msg g e0 header (stk a) mem rdata st C →
      ∃ C', RD fork code msg g e0 exit exitStk mem rdata st C')
    (hbody : ∀ v a, Inv (v + 1) a → ∀ C, RD fork code msg g e0 header (stk a) mem rdata st C →
      ∃ a' C', Inv v a' ∧ RD fork code msg g e0 header (stk a') mem rdata st C') :
    ∀ v a, Inv v a → ∀ C, RD fork code msg g e0 header (stk a) mem rdata st C →
      ∃ C', RD fork code msg g e0 exit exitStk mem rdata st C' := by
  intro v a hinv C h
  obtain ⟨_, C', _, h'⟩ := RD.whileLoopGen header exit Inv stk (fun _ => mem) (fun _ => rdata)
    (fun _ => st) (fun _ => exitStk) (fun _ => mem) (fun _ => rdata) (fun _ => st) hexit hbody
    v a hinv C h
  exact ⟨C', h'⟩

end Loops

section OutOfGas

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {stk : List U256} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- A cursor whose counter passes the gas: the run is unconstrained. -/
theorem RD.oog_of_cost_gt (h : RD fork code msg g e0 pc stk mem rdata st C) (hgt : g < C) :
    unconstrained (run fork msg.gas e0) := by
  rcases h with hu | ⟨_, _, _, _, hC, _⟩
  · exact hu
  · omega

/-- An instruction that charges `cost`, which the gas left does not cover: the run is
    unconstrained, so any terminal holds. -/
theorem RD.chargedOOG {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    {cost : Nat} {P : Evm fork Nat → Prop}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some op) (hrun : instruction fork op = some run)
    (heq : ∀ e, Pinned code msg pc stk mem rdata st e →
      ∃ f : Nat → Evm fork Nat, run e = (GasMeter.charge e.gas cost).map f)
    (hlt : g - C < cost) :
    RDend fork msg e0 P := by
  refine RD.finish h fun e hp hgas hb => Or.inl ?_
  have hs := step_of_pinned hp hdec hrun
  obtain ⟨f, hf⟩ := heq e hp
  rw [hf] at hs
  have hlt' : e.gas < cost := by omega
  simp only [GasMeter.charge, hlt', ite_true, Functor.map, Except.map] at hs
  exact unconstrained_of_step hb hp.hRunning (Or.inl ⟨_, hs, Or.inl rfl⟩)

/-- RETURNDATACOPY of a range in the return data, which the gas left does not cover. -/
theorem RD.returndatacopyOOG {a b c : U256} {t : List U256} {P : Evm fork Nat → Prop}
    (h : RD fork code msg g e0 pc (a :: b :: c :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .returndatacopy)
    (hfit : b.toNat + c.toNat ≤ rdata.size)
    (hlt : g - C < 3 + 3 * wordCount c.toNat + growCost mem [(a, c)]) :
    RDend fork msg e0 P :=
  RD.chargedOOG h hdec (by instr_table) (fun e hp => by
    have hq := returndatacopyStep_cons hp.hStack (by rw [hp.hReturnData]; exact hfit)
    rw [hp.hMemory] at hq
    exact ⟨_, hq⟩) hlt

end OutOfGas

section MoreReads

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

theorem RD.blockhash {n : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (n :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .blockhash) :
    RD fork code msg g e0 (pc + 1)
      (blockHash msg.blockEnv.blockHashes msg.blockEnv.number n.toNat :: t) mem rdata st
      (C + 20) :=
  RD.charged h hdec (by instr_table) fun e hp _ => by
    exact ⟨_, blockhashStep_cons hp.hStack, fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage,
      by simp [hp.hPc], by simp [hp.hMessage],
      hp.hMemory, hp.hReturnData, hp.hState, hp.hRunning, hp.hError, hp.hOutput⟩, rfl⟩⟩

/-- EXTCODESIZE of an account whose code the state holds; its price depends on the accessed
    addresses, so the counter is existential.  A code the state lacks aborts the run. -/
theorem RD.extcodesize {a : U256} {t : List U256} {c : ByteArray}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .extcodesize)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok c) :
    ∃ C', C ≤ C' ∧ RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 c.size :: t) mem rdata st C' :=
  RD.exists_next h fun e hp _ hb => by
    have hs := step_of_pinned (run := extcodesizeStep) hp hdec (by instr_table)
    have hfound : accountCode e (toAddressMasked a) = .ok c := by
      simp only [accountCode]
      rw [← getCode_dropReads e.state, ← getAccount_dropReads e.state, hp.hState,
        getCode_dropReads, getAccount_dropReads, hcode]
      rfl
    rw [extcodesizeStep_of_accountCode hp.hStack hfound] at hs
    obtain ⟨acc, hacc⟩ := accessAddress_snd
      { e with stack := ⟨t, by have := e.stack.property; rw [hp.hStack] at this; simp at this; omega⟩ }
      (toAddressMasked a)
    simp only [hacc] at hs
    refine next_of_charged hb hp.hRunning hs fun gas _ => ⟨⟨hp.hCode, hp.hJumps, hp.hMessage,
      by simp [hp.hPc], rfl, hp.hMemory, hp.hReturnData, by simp [hp.hState], hp.hRunning,
      hp.hError, hp.hOutput⟩, rfl⟩

end MoreReads

end Reasoning.Reach
