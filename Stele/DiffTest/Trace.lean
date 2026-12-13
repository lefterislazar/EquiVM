import Stele.DiffTest.Compare

/-!
# EVM traces and the replay oracle

The differential tests run the real bytecode with EthLib and the specification with
`Stele.Interp`.  The relation's call rules quantify the gas and the reservoir of each message; the
EVM run fixes them.  `runTrace` runs the bytecode as `EVM.Ξ` does (EthLib's `runFrameWith`, the
same steps and the same runner of messages), with an observer (`RunObserver`) that records every
call-family step of the frame (`CALL`, `CALLCODE`, `DELEGATECALL`, `STATICCALL`, `CREATE`,
`CREATE2`), the message it sends, the frame that ends that message, and every `GAS` result.
`replayOracle` then answers the interpreter's requests from those records: it checks that the
specification makes the same call (kind, target, value, data) from the same state, and hands back
the gas and the reservoir of the EVM's message.
-/

namespace Stele.DiffTest

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Stele.Interp

/-- A call-family step of the traced frame. -/
structure CallBoundary (fork : Fork) where
  op : Op
  /-- The frame at the step. -/
  before : Evm fork Nat
  /-- The message that the step sends; none when it sends none. -/
  message : Option (Message fork) := none
  /-- The frame that ends that message. -/
  ended : Option (Evm fork Nat) := none

/-- What the observer records. -/
structure TraceLog (fork : Fork) where
  boundaries : Array (CallBoundary fork) := #[]
  gasWords : Array U256 := #[]
  steps : Nat := 0

/-- The result of running the bytecode, with the records of the run. -/
structure Trace (fork : Fork) where
  result : EVMResult fork
  boundaries : List (CallBoundary fork) := []
  gasWords : List U256 := []
  steps : Nat := 0

/-- The instruction at the program counter of a frame. -/
def opAt (evm : Evm fork Nat) : Option Op := do
  let byte ← evm.code[evm.pc]?
  Op.ofByte fork byte

def isCallOp : Op → Bool
  | .call | .callcode | .delegatecall | .staticcall | .create | .create2 => true
  | _ => false

abbrev TraceM (fork : Fork) := ExceptT EvmError (StateM (TraceLog fork))

/-- The observer that records call-family steps, the ends of their messages, and `GAS` results. -/
def recorder : RunObserver (TraceM fork) fork Nat
  | .step evm result => modify fun log =>
      let log := { log with steps := log.steps + 1 }
      match opAt evm, result with
      | some op, .ok (.child _ message _) =>
          if isCallOp op then
            { log with boundaries := log.boundaries.push { op, before := evm, message := some message } }
          else log
      | some op, .ok (.next after) =>
          let log :=
            if op = .gas then { log with gasWords := log.gasWords.push (after.stack.val.headD 0) }
            else log
          if isCallOp op then { log with boundaries := log.boundaries.push { op, before := evm } }
          else log
      | _, _ => log
  | .ended child => modify fun log =>
      match log.boundaries.back? with
      | some b => { log with boundaries := log.boundaries.pop.push { b with ended := some child } }
      | none => log

/-- Run `message` from `state` and `substate` as `EVM.Ξ` does with EthLib's plain gas meter, and
    record the run. -/
def runTrace (fork : Fork) (message : Message fork) (state : TransactionState)
    (substate : Substate) : Trace fork :=
  let run : TraceM fork _ :=
    runFrameWith recorder (step fork) (step_decreases fork) message.gas
      (fun caller child h => ExceptT.mk (pure (EVM.runChild fork message.gas caller child h)))
      (startFrame message state substate (GasMeter.start message.gas message.reservoir : Nat))
      (Nat.le_refl _)
  let (result, log) := run.run.run {}
  { result := Subtype.val <$> result, boundaries := log.boundaries.toList,
    gasWords := log.gasWords.toList, steps := log.steps }

/-! ## The replay oracle -/

/-- Cursor into the recorded boundaries, plus the mismatches found while replaying. -/
structure Replay (fork : Fork) where
  boundaries : List (CallBoundary fork)
  gasWords : List U256
  mismatches : List String := []

def Replay.ofTrace (t : Trace fork) : Replay fork :=
  { boundaries := t.boundaries, gasWords := t.gasWords }

def callKindOf : Op → Option CallKind
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .staticcall => some .staticcall
  | _ => none

def describeRequest (req : CallRequest) : String :=
  s!"{repr req.kind} to {addressHex req.target} value {req.value.toNat} calldata {hex req.calldata}"

/-- The address, the value and the data of a recorded call, read off the frame's stack and
    memory. -/
def callArgs (b : CallBoundary fork) (kind : CallKind) : Except String (Address × U256 × ByteArray) :=
  match popCallOperands kind b.before with
  | .ok (call, _) =>
      .ok (call.address, call.value,
        memoryReadBytes b.before.memory call.inputStart.toNat call.inputSize.toNat)
  | .error e => .error s!"the recorded call has no operands: {repr e}"

/-- The value, the init code and the salt of a recorded creation. -/
def createArgs (b : CallBoundary fork) : Except String (U256 × ByteArray × Option U256) :=
  match (do
      let (value, e) ← popWord b.before
      let (start, e) ← popWord e
      let (size, e) ← popWord e
      let salt ← if b.op = .create2 then (some ·.1) <$> popWord e else pure none
      pure (value, memoryReadBytes b.before.memory start.toNat size.toNat, salt)
      : Except EvmError _) with
  | .ok args => .ok args
  | .error e => .error s!"the recorded creation has no operands: {repr e}"

/-- The state of the frame at a recorded step must be the interpreter's. -/
def matchState (b : CallBoundary fork) (evm : Evm fork Nat) : Except String Unit :=
  match describeStateDiff b.before.state evm.state with
  | some why => .error s!"state at the call differs from the EVM's (pc {b.before.pc}): {why}"
  | none => .ok ()

/-- The oracle that replays the EVM's own messages.  Request mismatches are errors (the
    interpreter gets stuck and reports them); a call that the guards reject still consumes its
    boundary. -/
def replayOracle : Oracle fork Nat (Replay fork) where
  call := fun ω req evm => do
    match ω.boundaries with
    | [] => throw s!"spec makes a call the EVM did not: {describeRequest req}"
    | b :: rest =>
        let some kind := callKindOf b.op
          | throw s!"spec makes a call; the EVM ran {repr b.op}"
        if kind != req.kind then
          throw s!"call kind differs: spec {repr req.kind}, EVM {repr kind} at pc {b.before.pc}"
        let (target, value, data) ← callArgs b kind
        if target != req.target then
          throw s!"call target differs: spec {addressHex req.target}, EVM {addressHex target}"
        if kind.sendsValue && value != req.value then
          throw s!"call value differs: spec {req.value.toNat}, EVM {value.toNat}"
        if data != req.calldata then
          throw s!"call data differs: spec {hex req.calldata}, EVM {hex data}"
        matchState b evm
        let some message := b.message
          | throw s!"spec runs a call that the EVM did not run (balance/depth) at pc {b.before.pc}"
        pure (⟨message.gas, message.reservoir⟩, { ω with boundaries := rest })
  callNotMade := fun ω req =>
    match ω.boundaries with
    | [] => { ω with mismatches := ω.mismatches ++
        [s!"spec rejects a call the EVM never reached: {describeRequest req}"] }
    | b :: rest =>
        let note :=
          if b.message.isSome then
            [s!"spec rejected a call (balance/depth) that the EVM ran at pc {b.before.pc}"]
          else []
        { ω with boundaries := rest, mismatches := ω.mismatches ++ note }
  create := fun ω req evm => do
    match ω.boundaries with
    | [] => throw "spec creates a contract where the EVM made no CREATE"
    | b :: rest =>
        if !(b.op = .create ∨ b.op = .create2) then
          throw s!"spec creates a contract; the EVM ran {repr b.op}"
        let (value, initCode, salt) ← createArgs b
        if value != U256.fromSigned req.value then
          throw s!"creation value differs: spec {req.value}, EVM {value.toNat}"
        if initCode != req.initCode then throw "creation code differs"
        if salt != req.salt.map (fun s => BitVec.ofNat 256 (ByteOrder.ofBE s.toList)) then
          throw "creation salt differs"
        matchState b evm
        let some message := b.message
          | throw s!"spec runs a creation that the EVM did not run at pc {b.before.pc}"
        pure (⟨message.gas, message.reservoir⟩, { ω with boundaries := rest })
  createNotMade := fun ω _ =>
    match ω.boundaries with
    | [] => { ω with mismatches := ω.mismatches ++ ["spec rejects a creation the EVM never reached"] }
    | _ :: rest => { ω with boundaries := rest }
  gasLeft := fun ω evm =>
    match ω.gasWords with
    | w :: rest => (w, { ω with gasWords := rest })
    | [] => (BitVec.ofNat 256 (GasMeter.gasLeft evm.gas),
             { ω with mismatches := ω.mismatches ++ ["spec reads gasleft() where the EVM executed no GAS"] })

end Stele.DiffTest
