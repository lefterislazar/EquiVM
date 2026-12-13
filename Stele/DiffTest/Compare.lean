import Stele.Interp
import Stele.Refine

/-!
# Executable result comparison

`execResultsEquiv`, `ctorResultEquiv`, and the two cases of `runtimeRefinementFor`, as a
decision procedure on one EVM result and one interpreter outcome.  A `Verdict.agree` means the
pair is related by the corresponding constructor; `disagree` names what differs.  Out-of-gas on
the EVM side and out-of-fuel on the specification side are inconclusive, never agreement.
-/

namespace Stele.DiffTest

open ABI Stele.Interp EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

/-- The result of a run of the bytecode, `EVM.Ξ` with EthLib's plain gas meter. -/
abbrev EVMResult (fork : Fork) := Except EvmError (Evm fork Nat)

inductive Verdict where
  | agree (how : String)
  /-- `runtimeRefinementFor.unconstrained`: the relation imposes nothing -/
  | evmUnconstrained (why : String)
  /-- a hypothesis of the relation fails for the case (no `selfDeployment` encoding): it imposes nothing -/
  | inapplicable (why : String)
  | specOutOfFuel
  /-- the executable semantics does not materialise the case (`Outcome.unsupported`) -/
  | unsupported (why : String)
  | specStuck (why : String)
  | disagree (why : String)
  deriving Repr

def Verdict.isAgree : Verdict → Bool
  | .agree _ => true
  | _ => false

def Verdict.isFailure : Verdict → Bool
  | .disagree _ | .specStuck _ => true
  | _ => false

def Verdict.describe : Verdict → String
  | .agree how => s!"agree ({how})"
  | .evmUnconstrained why => s!"inconclusive: EVM {why}"
  | .inapplicable why => s!"inapplicable: {why}"
  | .specOutOfFuel => "inconclusive: spec out of fuel"
  | .unsupported why => s!"inconclusive: {why} (not materialised by the executable semantics)"
  | .specStuck why => s!"spec stuck: {why}"
  | .disagree why => s!"DISAGREE: {why}"

def hex (b : ByteArray) : String :=
  "0x" ++ String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length < 2 then "0" ++ s else s)

def addressHex (a : Address) : String := hex (bytesOfVector a)

def describeEvm : EVMResult fork → String
  | .error e => s!"aborted with {repr e}"
  | .ok after =>
      match after.error with
      | none => s!"success, {after.output.size} return bytes"
      | some .revert => s!"revert, {after.output.size} bytes"
      | some e => s!"halt {repr e}"

/-- Whether the run is one `unconstrained` leaves free: out of gas, or an aborting error. -/
def unconstrainedWhy : EVMResult fork → Option String
  | .error e => if e.aborts then some s!"aborted with {repr e}" else none
  | .ok after => if after.error == some .outOfGas then some "out of gas" else none

/-- The addresses that either state mentions in any layer. -/
def stateAddresses (s : TransactionState) : List Address :=
  s.accountWrites.keys ++ s.parent.accountWrites.keys ++ s.parent.preState.accounts.keys
    ++ s.storageWrites.keys ++ s.parent.storageWrites.keys ++ s.parent.preState.storage.keys
    ++ s.transientStorage.keys ++ s.storageClears.toList ++ s.parent.storageClears.toList

/-- The code hashes that either state holds code for. -/
def stateCodeHashes (s : TransactionState) : List Hash32 :=
  s.codeWrites.keys ++ s.parent.codeWrites.keys ++ s.parent.preState.code.keys

/-- The differences between two states that `EVM.StateEquiv` compares, decided over everything
    either state mentions; `none` when the states are equivalent. -/
def describeStateDiff (expected actual : TransactionState) : Option String := Id.run do
  let mut notes : Array String := #[]
  let addrs := (stateAddresses expected ++ stateAddresses actual).eraseDups
  for a in addrs do
    match expected.getAccountOptional a, actual.getAccountOptional a with
    | none, some _ => notes := notes.push s!"account {addressHex a} only in the spec result"
    | some _, none => notes := notes.push s!"account {addressHex a} only in the EVM result"
    | some x, some y =>
        if x.balance != y.balance then
          notes := notes.push s!"balance of {addressHex a}: EVM {x.balance.toNat}, spec {y.balance.toNat}"
        if x.nonce != y.nonce then
          notes := notes.push s!"nonce of {addressHex a}: EVM {x.nonce}, spec {y.nonce}"
        if x.codeHash != y.codeHash then notes := notes.push s!"code of {addressHex a} differs"
    | none, none => pure ()
    let (sx, sy) := (OwnStorage.ownStorage expected a, OwnStorage.ownStorage actual a)
    if sx != sy then
      for k in (sx.keys ++ sy.keys).eraseDups do
        let (v1, v2) := (sx.getD k 0, sy.getD k 0)
        if v1 != v2 then
          notes := notes.push s!"slot {hex (bytesOfVector k)} of {addressHex a}: EVM {v1.toNat}, spec {v2.toNat}"
    let (ox, oy) := (OwnStorage.ownStorage (.ofBlock expected.parent) a,
      OwnStorage.ownStorage (.ofBlock actual.parent) a)
    if ox != oy then notes := notes.push s!"original storage of {addressHex a} differs"
    if OwnStorage.ownTransient expected a != OwnStorage.ownTransient actual a then
      notes := notes.push s!"transient storage of {addressHex a} differs"
  for h in (stateCodeHashes expected ++ stateCodeHashes actual).eraseDups do
    if (expected.getCode h).toOption != (actual.getCode h).toOption then
      notes := notes.push s!"code with hash {hex (bytesOfVector h)} differs"
  if expected.createdAccounts.toList != actual.createdAccounts.toList then
    notes := notes.push "created accounts differ"
  if notes.isEmpty then none else some (String.intercalate "; " notes.toList)

/-- `returnDataEquiv`: the bytes the specification's result must have been encoded to. -/
def expectedReturnBytes (rc : ReturnConvention) (ret : Option (List Value)) : Except String ByteArray :=
  match rc, ret with
  | .abi t, some vs =>                                                                 -- returnEquiv.returned
      match encodeReturnValues? t vs with
      | some o => pure o
      | none => throw "the returned values do not ABI-encode at the declared return types"
  | .abi t, none =>                                                                    -- returnEquiv.fallthrough
      match t.mapM defaultAbiValue with
      | none => throw "fallthrough with a return type that has no default value"
      | some dvs =>
          match encodeReturnValues? t dvs with
          | some o => pure o
          | none => throw "the default return values do not ABI-encode"
  | .rawBytes, some [.bytes o] => pure o                                               -- returnDataEquiv.rawBytes
  | .rawBytes, none => pure ByteArray.empty                                            -- returnDataEquiv.rawBytesVoid
  | .rawBytes, _ => throw "a raw-bytes return convention with a non-bytes result"

/-- `execResultsEquiv evmRes r rc`, decided. -/
def compareExecution (evmRes : EVMResult fork) (r : ExecResult fork Nat) (rc : ReturnConvention) :
    Verdict :=
  match evmRes with
  | .error e => .disagree s!"EVM aborted with {repr e}"
  | .ok after =>
  match r, after.error with
  | .returned _ st ret, none =>                                                          -- execResultsEquiv.success
      match expectedReturnBytes rc ret with
      | .error why => .disagree why
      | .ok expected =>
          if after.output != expected then
            .disagree s!"return bytes differ: EVM {hex after.output}, spec {hex expected}"
          else match describeStateDiff after.state st.state with
            | some why => .disagree why
            | none => .agree "success"
  | .reverted, some .revert => .agree "revert"                                           -- execResultsEquiv.revert
  | .noMatch, some .revert => .agree "no dispatch, revert"                               -- execResultsEquiv.noMatch
  | .decodingFailed, some .revert => .agree "decoding failed, revert"                    -- execResultsEquiv.decodingFailed
  | .reverted, some (.invalidOpcode 0xFE) => .agree "invalid"                            -- execResultsEquiv.invalidHalt
  | .staticViolation, some .writeInStaticContext => .agree "static halt"                 -- execResultsEquiv.staticHalt
  | .returned .., _ => .disagree s!"spec returned, EVM {describeEvm evmRes}"
  | .reverted, _ => .disagree s!"spec reverted, EVM {describeEvm evmRes}"
  | .noMatch, _ => .disagree s!"spec dispatches nothing, EVM {describeEvm evmRes}"
  | .decodingFailed, _ => .disagree s!"spec calldata does not decode, EVM {describeEvm evmRes}"
  | .staticViolation, _ => .disagree s!"spec static violation, EVM {describeEvm evmRes}"
  | .ok .., _ | .break .., _ | .continue .., _ => .disagree "spec body ended without a function result"

/-- `runtimeRefinementFor`, decided for one run of each side. -/
def compareRuntime (evmRes : EVMResult fork) (spec : DispatchOutcome fork Nat) : Verdict :=
  match unconstrainedWhy evmRes with
  | some why => .evmUnconstrained why                                                    -- runtimeRefinementFor.unconstrained
  | none =>
    match spec with
    | .malformed why => .specStuck why
    | .ran .outOfFuel _ => .specOutOfFuel
    | .ran (.stuck why) _ => .specStuck why
    | .ran (.unsupported why) _ => .unsupported why
    | .ran (.result r) rc => compareExecution evmRes r rc                                -- runtimeRefinementFor.execution

/-- `ctorResultEquiv`, decided. -/
def compareConstructor (evmRes : EVMResult fork) (spec : Outcome fork Nat)
    (runtimeCodeOf : Store → ByteArray) : Verdict :=
  match unconstrainedWhy evmRes with
  | some why => .evmUnconstrained why
  | none =>
    match spec, evmRes with
    | .outOfFuel, _ => .specOutOfFuel
    | .stuck why, _ => .specStuck why
    | .unsupported why, _ => .unsupported why
    | .result _, .error e => .disagree s!"EVM aborted with {repr e}"
    | .result r, .ok after =>
      match r, after.error with
      | .returned frame st ret, none =>                                                  -- ctorResultEquiv.success / successVoidReturn
          if ret != none && ret != some [] then .disagree "constructor returned values"
          else if after.output != runtimeCodeOf frame.immutables then
            .disagree "deployed code differs from runtimeCodeOf the final immutables"
          else match describeStateDiff after.state st.state with
            | some why => .disagree why
            | none => .agree "deployed"
      | .reverted, some .revert => .agree "revert"                                       -- ctorResultEquiv.revert
      | .reverted, some (.invalidOpcode 0xFE) => .agree "invalid"                        -- ctorResultEquiv.invalidHalt
      | .returned .., _ => .disagree s!"constructor returned, EVM {describeEvm evmRes}"
      | .reverted, _ => .disagree s!"constructor reverted, EVM {describeEvm evmRes}"
      | .staticViolation, _ => .disagree s!"constructor static violation, EVM {describeEvm evmRes}"
      | _, _ => .disagree "constructor body ended without a function result"

instance : BEq (Option (List Value)) where
  beq a b := match a, b with
    | none, none => true
    | some [], some [] => true
    | _, _ => false

end Stele.DiffTest
