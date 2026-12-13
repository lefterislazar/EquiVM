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

/-- The opcode at `pc` of `code`, at `fork`; none past the end of the code. -/
def opAt (fork : Fork) (code : ByteArray) (pc : Nat) : Option Op :=
  if h : pc < code.size then Op.ofByte fork code[pc] else none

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
  hState : e.state = st
  hRunning : e.running = true
  hError : e.error = none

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
  refine RD.start rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ (Nat.zero_le _) hg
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

end Basic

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
        hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩))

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
    RD fork code msg g e0 (pc + 1) (add a b :: t) mem rdata st (C + 3) :=
  RD.binop h hdec (by instr_table)

theorem RD.mul {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .mul) :
    RD fork code msg g e0 (pc + 1) (mul a b :: t) mem rdata st (C + 5) :=
  RD.binop h hdec (by instr_table)

theorem RD.sub {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .sub) :
    RD fork code msg g e0 (pc + 1) (sub a b :: t) mem rdata st (C + 3) :=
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
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

/-- PUSHn with `n ≥ 1`, with its immediate given as `argv`. -/
theorem RD.pushConst {n : Fin 33} {stk : List U256} (argv : U256)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some (.push n)) (hn : n.val ≠ 0)
    (harg : pushData code pc n = argv) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + (1 + n.val)) (argv :: stk) mem rdata st (C + 3) := by
  have := RD.push h hdec hov
  simp only [hn, if_false, harg] at this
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
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

/-- SWAP(n + 1): exchange the top with the word at depth `n + 1`. -/
theorem RD.swap (n : Fin 16) {top x : U256} {rest : List U256}
    (h : RD fork code msg g e0 pc (top :: rest) mem rdata st C)
    (hdec : opAt fork code pc = some (.swap n)) (hx : rest[n.val]? = some x) :
    RD fork code msg g e0 (pc + 1) (x :: rest.set n.val top) mem rdata st (C + 3) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, swapN_of_getElem? hp.hStack hx, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

/-! ### Control flow -/

theorem RD.jumpdest {stk : List U256}
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .jumpdest) :
    RD fork code msg g e0 (pc + 1) stk mem rdata st (C + 1) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpdestStep_eq e, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hStack],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

/-- JUMPI **taken** (condition `b ≠ 0`) to a valid destination `a`. -/
theorem RD.jumpiT {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .jumpi) (hb : b ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) a.toNat = true) :
    RD fork code msg g e0 a.toNat t mem rdata st (C + 10) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpiStep_charged hp.hStack hb (by rw [hp.hJumps]; exact hjd), fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, rfl, rfl,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

/-- JUMPI **not taken** (condition `b = 0`): falls through to `pc + 1`. -/
theorem RD.jumpiNT {a b : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: b :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .jumpi) (hb : b = 0) :
    RD fork code msg g e0 (pc + 1) t mem rdata st (C + 10) := by
  subst hb
  exact RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, jumpiStep_zero hp.hStack, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], rfl,
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
      hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

theorem RD.calldataload {a : U256} {t : List U256}
    (h : RD fork code msg g e0 pc (a :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .calldataload) :
    RD fork code msg g e0 (pc + 1) (loadWord msg.data a.toNat 32 :: t) mem rdata st (C + 3) :=
  RD.charged h hdec (by instr_table) fun e hp _ =>
    ⟨_, calldataloadStep_cons hp.hStack, fun gas _ =>
      ⟨⟨hp.hCode, hp.hJumps, hp.hMessage, by simp [hp.hPc], by simp [hp.hMessage],
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
        by simp [hp.hMemory], hp.hReturnData, hp.hState, hp.hRunning, hp.hError⟩, rfl⟩⟩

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
theorem RD.chainid {stk : List U256} (hfork : .istanbul ≤ fork)
    (h : RD fork code msg g e0 pc stk mem rdata st C)
    (hdec : opAt fork code pc = some .chainid) (hov : stk.length + 1 ≤ 1024) :
    RD fork code msg g e0 (pc + 1) (BitVec.ofNat 256 msg.blockEnv.chainId.toNat :: stk) mem
      rdata st (C + 2) :=
  RD.read h hdec (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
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

end Reasoning.Reach
