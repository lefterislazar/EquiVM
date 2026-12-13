import ABI.Encode
import ABI.Decode
import Stele.Semantics


/-!
The statement of Stele/EVM refinement, layered bottom-up:

* **Result equivalence** — `returnEquiv`/`returnDataEquiv` couple returned bytes with spec
  return values; `execResultsEquiv` / `ctorResultEquiv` couple whole execution outcomes
  (final states that no read tells apart, `EVM.StateEquiv`, plus the return data — for
  constructors, the returned bytes must be the deployed runtime code for the constructor's final
  immutables).
* **Fixed-input relation** — `runtimeRefinementFor` couples one run of the code of a message
  (`EVM.Ξ`, EthLib's `runFrameWith` from `startFrame`) with one Stele execution (`steleExec`)
  from the same frame, under one fork and one gas meter.
* **∀-closure** — `runtimeRefinementOn forks` (and `runtimeRefinementWithWFOn forks`, which
  carries a storage precondition and a bound on the starting gas) quantify over all inputs and
  over the forks in the set `forks`.
* **Top level** — the contract refinement (`contractRefinementOn forks`) composes the
  constructor (`typedConstructorRefinementOn forks`) and runtime relations through the
  immutables the constructor deploys.

Each closure is stated for a set of forks (`ForkSet`), and for every lawful gas meter: EthLib's
`Nat` up to BPO5 and `StateGasMeter` from Glamsterdam.  The names without `On`
(`runtimeRefinement`, `contractRefinement`, …) are the closures at `supportedForks`: Cancun
onward.  `….mono` restricts a closure to fewer forks, so the general closure yields every
fork-specific one.
-/

namespace Stele

open ABI EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- Default (zero-initialized) value for an ABI return type. Used when a function
    with a declared return type falls through without an explicit `return`: the EVM
    then returns the ABI encoding of this value (e.g. 32 zero bytes for `uint`), not
    empty output. Only the elementary types the model supports are covered. -/
def defaultAbiValue : ABIType -> Option Value
  | .elem .bool    => some (.bool false)
  | .elem .address => some (.address (ByteOrder.toBE 20 0))
  | .elem (.int _) => some (.int 0)
  | .elem (.bytes n) => some (.fixedBytes n (List.replicate (n.val + 1) 0))
  | _              => none

/-- Equivalence of ABI-returned data. -/
inductive returnEquiv (o : ByteArray) (r : Option (List Value)) (t : List ABIType) : Prop where
  | returned :
    /- Explicit `return`: the returned values encode flat to the output.  `vs = []`, `t = []`
       subsumes an explicit void return (`encodeReturnValues? [] [] = some ∅`). -/
    r = .some vs →
    encodeReturnValues? t vs = .some o →
    returnEquiv o r t
  | fallthrough :
    /- No explicit `return`: the EVM returns the ABI encoding of each return type's default
       (zero-initialized) value.  `t = []` gives empty output. -/
    r = .none →
    t.mapM defaultAbiValue = .some dvs →
    encodeReturnValues? t dvs = .some o →
    returnEquiv o r t

-- Flat multi-return: `(uint256[], address)` with an empty array and zero address is 96 bytes —
-- `0x40` offset word, then the address word, then the array-length word — with no leading `0x20`.
#guard
  (encodeReturnValues?
      [.dynamicArray (.elem (.int (.uint ⟨256, by decide⟩))), .elem .address]
      [.array [], .address (ByteOrder.toBE 20 0)]).map (·.toList)
    = some (List.replicate 31 0 ++ [0x40] ++ List.replicate 64 0)

-- Void is the empty flat encoding: `return;` / a fell-through void encodes to empty output.
#guard (encodeReturnValues? [] []).map (·.toList) = some []

/-- Bridge for migrating single-return proofs: the old one-value encoder is the list encoder at
    a singleton.  Definitional, so it rewrites either way. -/
@[simp] theorem encodeReturnValue_eq_singleton (t : ABIType) (v : Value) :
    encodeReturnValue? t v = encodeReturnValues? [t] [v] := rfl

/-- Equivalence of return data, per the transition's return convention. -/
inductive returnDataEquiv (o : ByteArray) (r : Option (List Value)) : ReturnConvention → Prop where
  | abi {t} :
    returnEquiv o r t →
    returnDataEquiv o r (.abi t)
  | rawBytes :
    r = some [.bytes o] →
    returnDataEquiv o r .rawBytes
  | rawBytesVoid :
    r = none →
    o = null →
    returnDataEquiv o r .rawBytes


/-- The outcome of a run of `Ξ`, as the frame it ends with says it.

`ok` and `revert` carry the frame; `halt` the error of an exceptional halt. -/
inductive execResultsEquiv
  (evmRes : Except EvmError (Evm fork Meter))
  (steleRes : ExecResult fork Meter) (returnConvention : ReturnConvention) : Prop where
  | success :
    evmRes = .ok after →
    after.error = none →
    steleRes = .returned _ steleState retVal →
    EVM.StateEquiv after.state steleState.state →
    returnDataEquiv after.output retVal returnConvention →
    execResultsEquiv evmRes steleRes returnConvention
  | revert :
    evmRes = .ok after →
    after.error = some .revert →
    steleRes = .reverted →
    execResultsEquiv evmRes steleRes returnConvention
  /-- A missing entry point is matched only by an EVM revert. Its payload is unconstrained. -/
  | noMatch :
    evmRes = .ok after →
    after.error = some .revert →
    steleRes = .noMatch →
    execResultsEquiv evmRes steleRes returnConvention
  /-- Rejected calldata is matched only by an EVM revert. Its payload is unconstrained. -/
  | decodingFailed :
    evmRes = .ok after →
    after.error = some .revert →
    steleRes = .decodingFailed →
    execResultsEquiv evmRes steleRes returnConvention
  -- `INVALID` (`0xFE`) refines a Stele `.reverted`; legacy solc uses it as the assert/panic failure
  -- path.  Static-mode violations have their own case below; no other halt is matched.
  | invalidHalt :
    evmRes = .ok after →
    after.error = some (.invalidOpcode 0xFE) →
    steleRes = .reverted →
    execResultsEquiv evmRes steleRes returnConvention
  -- Static mode (the message is static: the contract was entered through `STATICCALL`): the EVM's
  -- `writeInStaticContext` at a forbidden opcode refines a Stele `.staticViolation`, which only a
  -- state-changing statement can produce.  A body without one (a view function) can never match
  -- an EVM static halt.
  | staticHalt :
    evmRes = .ok after →
    after.error = some .writeInStaticContext →
    steleRes = .staticViolation →
    execResultsEquiv evmRes steleRes returnConvention

/-- Constructor result equivalence.  On success the final states agree and the returned bytes are
    `runtimeCodeOf` of the immutables in the constructor's final frame. -/
inductive ctorResultEquiv
  (evmRes : Except EvmError (Evm fork Meter))
  (steleRes : ExecResult fork Meter) (runtimeCodeOf : Store → ByteArray) : Prop where
  | success :
    evmRes = .ok after →
    after.error = none →
    steleRes = .returned steleFrame steleState .none →
    EVM.StateEquiv after.state steleState.state →
    after.output = runtimeCodeOf steleFrame.immutables →
    ctorResultEquiv evmRes steleRes runtimeCodeOf
  -- Twin of `success` for a ctor body ending in a bare `return` (explicit void return `some []`).
  | successVoidReturn :
    evmRes = .ok after →
    after.error = none →
    steleRes = .returned steleFrame steleState (some []) →
    EVM.StateEquiv after.state steleState.state →
    after.output = runtimeCodeOf steleFrame.immutables →
    ctorResultEquiv evmRes steleRes runtimeCodeOf
  | revert :
    evmRes = .ok after →
    after.error = some .revert →
    steleRes = .reverted →
    ctorResultEquiv evmRes steleRes runtimeCodeOf
  -- `INVALID` (`0xFE`) refines a Stele `.reverted`, as in `execResultsEquiv.invalidHalt`.
  | invalidHalt :
    evmRes = .ok after →
    after.error = some (.invalidOpcode 0xFE) →
    steleRes = .reverted →
    ctorResultEquiv evmRes steleRes runtimeCodeOf

/-- The runs of `Ξ` that the refinement asks nothing of: the code runs out of gas, or an error
    aborts the whole execution (`EvmError.aborts`: a state that lacks a code, a word overflow, an
    unknown block hash, a fork whose rules are not yet given).

    TODO: termination is not forced, so a non-terminating program is equivalent to any spec. -/
def unconstrained (res : Except EvmError (Evm fork Meter)) : Prop :=
  (∃ after, res = .ok after ∧ after.error = some .outOfGas) ∨ (∃ e, res = .error e ∧ e.aborts)

/-- Runtime refinement of a single message at fixed inputs: couples the run of the bytecode
    (`EVM.Ξ`) with the Stele execution of the spec (`steleExec`), both from the frame that the
    message starts with, under `fork` and the meter `meter`.

    Holds in exactly one of two ways:
    * `execution`: `steleExec` produces `steleRes`; the EVM result is `execResultsEquiv`-related
      to it under the message's return convention. This includes `.noMatch` and `.decodingFailed`,
      each matched only by an EVM revert, and the static-mode case: an EVM `writeInStaticContext`
      halt pairs with a Stele `.staticViolation`.
    * `unconstrained`: the EVM runs out of gas, or aborts; the spec side is unconstrained.

    `immutables` are the values the contract was deployed with (`∅` without immutables). -/
inductive runtimeRefinementFor (fork : Fork) (cfg : Config)
    (contract : ContractDecl) /- Spec -/
    (message : Message fork) /- contains the EVM bytecode -/
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas)
    (immutables : Store := ∅)
: Prop where
  | execution {steleRes returnConvention} : /- Both executions produce related outcomes -/
    steleExec fork cfg contract immutables (startFrame message state substate meter) steleRes
      returnConvention →
    execResultsEquiv (EVM.Ξ fork message state substate meter held) steleRes returnConvention →
    runtimeRefinementFor fork cfg contract message state substate meter held immutables
  | unconstrained :
    unconstrained (EVM.Ξ fork message state substate meter held) →
    runtimeRefinementFor fork cfg contract message state substate meter held immutables

/-! ## Fork sets -/

/-- A set of forks a refinement is stated for. -/
abbrev ForkSet := Fork → Prop

/-- The forks from `f` onward, in activation order: what bytecode compiled for `f` runs under. -/
def forksFrom (f : Fork) : ForkSet := fun fork => f ≤ fork

/-- The single fork `f`. -/
def onlyFork (f : Fork) : ForkSet := fun fork => fork = f

/-- The forks the refinements are stated for by default: Dencun (Cancun) onward. -/
abbrev supportedForks : ForkSet := forksFrom .dencun

theorem forksFrom_mono {f f' : Fork} (h : f ≤ f') {fork : Fork}
    (hf : forksFrom f' fork) : forksFrom f fork :=
  Nat.le_trans h hf

theorem onlyFork_sub_forksFrom {f fork : Fork} (h : onlyFork f fork) :
    forksFrom f fork := by
  cases h; exact Nat.le_refl _

/-- The forks of `forks` from `f` onward: the forks a contract deployed under `f` can be called
    under, within `forks`. -/
def forksAfter (forks : ForkSet) (f : Fork) : ForkSet := fun fork => forks fork ∧ f ≤ fork

/-- A precondition on the state and the message a runtime call starts with. -/
abbrev StorageWF := (fork : Fork) → TransactionState → Message fork → Prop

/-- Trivial storage well-formedness predicate for contracts whose correctness is unconditional. -/
def trivialStorageWF : StorageWF := fun _ _ _ => True

/-- A bound on the gas a runtime call starts with (e.g. `fun g => g < 2^64`). -/
abbrev GasBound := Nat → Prop

/-- No gas bound: refinement holds for every amount of gas. -/
def noGasBound : GasBound := fun _ => True

/-- Runtime refinement under the forks `forks`, a contract-specific storage well-formedness
precondition and a gas bound, for every lawful gas meter.

This is the same runtime relation as `runtimeRefinementOn`, except it only covers calls where
`wf fork state message` holds, and `gasBound message.gas` holds.  Both relations cover either
permission mode. -/
inductive runtimeRefinementWithWFOn (forks : ForkSet) (wf : StorageWF) (gasBound : GasBound)
    (cfg : Config) (bytecode : ByteArray) (contract : ContractDecl) (immutables : Store := ∅) :
    Prop where
  | intro :
    (∀ (fork : Fork), forks fork →
      ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
      (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas),
    message.code = bytecode →
    message.data.size < 2 ^ 256 →
    wf fork state message →
    gasBound message.gas →
    runtimeRefinementFor fork cfg contract message state substate meter held immutables
    ) →
    runtimeRefinementWithWFOn forks wf gasBound cfg bytecode contract immutables

/-- `runtimeRefinementWithWFOn` at every supported fork. -/
abbrev runtimeRefinementWithWF (wf : StorageWF) (gasBound : GasBound) (cfg : Config)
    (bytecode : ByteArray) (contract : ContractDecl) (immutables : Store := ∅) : Prop :=
  runtimeRefinementWithWFOn supportedForks wf gasBound cfg bytecode contract immutables

/-- Runtime refinement of `bytecode` under the forks `forks`, with the spec run with the deployed
    `immutables`, in either permission mode.  When entered through `STATICCALL`, the EVM halts at
    the first forbidden opcode and Stele halts at a state-changing statement, paired by
    `execResultsEquiv.staticHalt`. -/
inductive runtimeRefinementOn (forks : ForkSet) (cfg : Config) (bytecode : ByteArray)
    (contract : ContractDecl) (immutables : Store := ∅) : Prop where
  | intro :
    (∀ (fork : Fork), forks fork →
      ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
      (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas),
    message.code = bytecode →
    message.data.size < 2 ^ 256 →
    runtimeRefinementFor fork cfg contract message state substate meter held immutables
    ) →
    runtimeRefinementOn forks cfg bytecode contract immutables

/-- Runtime refinement at every supported fork (Dencun (Cancun) onward). -/
abbrev runtimeRefinement (cfg : Config) (bytecode : ByteArray) (contract : ContractDecl)
    (immutables : Store := ∅) : Prop :=
  runtimeRefinementOn supportedForks cfg bytecode contract immutables

/-- Runtime refinement from the fork `f` onward. -/
abbrev runtimeRefinementFrom (f : Fork) (cfg : Config) (bytecode : ByteArray)
    (contract : ContractDecl) (immutables : Store := ∅) : Prop :=
  runtimeRefinementOn (forksFrom f) cfg bytecode contract immutables

/-- Runtime refinement at the single fork `f`. -/
abbrev runtimeRefinementAt (f : Fork) (cfg : Config) (bytecode : ByteArray)
    (contract : ContractDecl) (immutables : Store := ∅) : Prop :=
  runtimeRefinementOn (onlyFork f) cfg bytecode contract immutables

/-- Sanity check: the two definitions agree for the trivial storage predicate and no gas bound. -/
theorem runtimeRefinementWithWF_trivial_iff {forks : ForkSet} {cfg : Config}
    {bytecode : ByteArray} {contract : ContractDecl} {immutables : Store} :
    runtimeRefinementWithWFOn forks trivialStorageWF noGasBound cfg bytecode contract immutables ↔
      runtimeRefinementOn forks cfg bytecode contract immutables := by
  constructor
  · intro h
    cases h with
    | intro hrun =>
        refine runtimeRefinementOn.intro ?_
        intro fork hfork Meter _ _ message state substate meter held hcode hsize
        exact hrun fork hfork Meter message state substate meter held hcode hsize trivial trivial
  · intro h
    cases h with
    | intro hrun =>
        refine runtimeRefinementWithWFOn.intro ?_
        intro fork hfork Meter _ _ message state substate meter held hcode hsize _hwf _hgas
        exact hrun fork hfork Meter message state substate meter held hcode hsize

/-- A runtime refinement holds on every smaller set of forks. -/
theorem runtimeRefinementWithWFOn.mono {forks forks' : ForkSet} {wf : StorageWF}
    {gasBound : GasBound} {cfg : Config} {bytecode : ByteArray} {contract : ContractDecl}
    {immutables : Store} (hsub : ∀ fork, forks' fork → forks fork)
    (h : runtimeRefinementWithWFOn forks wf gasBound cfg bytecode contract immutables) :
    runtimeRefinementWithWFOn forks' wf gasBound cfg bytecode contract immutables := by
  cases h with
  | intro hrun => exact .intro fun fork hfork => hrun fork (hsub fork hfork)

/-- A runtime refinement holds on every smaller set of forks. -/
theorem runtimeRefinementOn.mono {forks forks' : ForkSet} {cfg : Config} {bytecode : ByteArray}
    {contract : ContractDecl} {immutables : Store} (hsub : ∀ fork, forks' fork → forks fork)
    (h : runtimeRefinementOn forks cfg bytecode contract immutables) :
    runtimeRefinementOn forks' cfg bytecode contract immutables := by
  cases h with
  | intro hrun => exact .intro fun fork hfork => hrun fork (hsub fork hfork)
/-! ## Contract refinement

A contract with immutables is deployed by running its constructor, and the code that constructor
returns depends on the immutables it set: the EVM runs that code from then on, and the spec's
runtime must run with those same immutables.

`contractRefinement` says it per deployment (`deploymentRefinement`): the EVM deployment run is
matched by a Stele constructor run (`constructorRefinementFor`), which exposes the immutables it
deployed, or `none` if it did not succeed; the code deployed for those immutables then refines the
spec run with them (`runtimeRefinementWithWFOn`).  The runtime half covers every fork of the set
from the deployment's onward (`forksAfter`): a contract deployed under one fork is called under
that fork and later ones, never earlier ones.  One `runtimeCodeOf` is shared by all deployments,
so the constructor affects the runtime only through its immutables, and the deployed code is a
function of them.
The constructor's final storage does not reach the runtime half: `runtimeRefinement` quantifies
over every runtime state, so constructor-established storage facts can only enter through the
storage well-formedness precondition `wf`.  The runtime half can likewise be restricted to calls
whose starting gas satisfies `gasBound`; the constructor half is unaffected.

Proofs rarely go through that per deployment.  `contractRefinement.of_runtime` splits it: a
constructor proof (`typedConstructorRefinement`) that the EVM returns `runtimeCodeOf` of the final
immutables, which are well-typed, and a runtime proof for every well-typed immutables store.  A
contract without immutables uses `contractRefinement.of_constant`: a constructor proof returning
one `runtimeCode` (`runtimeCodeOf := fun _ => runtimeCode`, well-typedness discharged
automatically), and a `runtimeRefinement` of that code.
-/

/-- The immutables a deployed contract runs with: the declared ones of the constructor's final
    frame. -/
def restrictImmutables (contract : ContractDecl) (immutables : Store) : Store :=
  contract.immutables.foldl (fun acc d =>
    match immutables.get? d.name with
    | some v => acc.insert d.name v
    | none => acc) ∅

theorem restrictImmutables_noImmutables {contract : ContractDecl} {immutables : Store}
    (h : contract.immutables = []) : restrictImmutables contract immutables = ∅ := by
  simp [restrictImmutables, h]

/-- Whether `immutables` gives every declared immutable a value of its declared type. -/
def immutablesFit (contract : ContractDecl) (immutables : Store) : Prop :=
  ∀ d ∈ contract.immutables, ∃ v, immutables.get? d.name = some v ∧ elemValueFits d.ty v = true

/-! ### The relation -/

/-- The immutables a constructor run deploys: those of its final frame on success, none
    otherwise. -/
def deployedImmutables : ExecResult fork Meter → Option Store
  | .returned frame _ _ => some frame.immutables
  | _ => none

/-- Constructor refinement at fixed deployment inputs: the EVM deployment run is matched by a Stele
    constructor run, which deployed `imms?` (`none` if it did not succeed).  On success the EVM
    returns `runtimeCodeOf` of those immutables. -/
inductive constructorRefinementFor (fork : Fork) (cfg : Config) (contract : ContractDecl) (args : List Value)
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) (runtimeCodeOf : Store → ByteArray) :
    Option Store → Prop where
  | execution {steleRes} :
    steleCtorExec fork cfg contract args (startFrame message state substate meter) steleRes →
    ctorResultEquiv (EVM.Ξ fork message state substate meter held) steleRes runtimeCodeOf →
    constructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf (deployedImmutables steleRes)
  | unconstrained :
    unconstrained (EVM.Ξ fork message state substate meter held) →
    constructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf none

/-- Deployment refinement at fixed deployment inputs: the constructor refines under `fork`, and
    whatever it deployed refines at runtime under every fork of `forks` from `fork` onward. -/
def deploymentRefinement (forks : ForkSet) (fork : Fork) (wf : StorageWF)
    (gasBound : GasBound) (cfg : Config) (contract : ContractDecl)
    (args : List Value) (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (runtimeCodeOf : Store → ByteArray) : Prop :=
  ∃ imms?, constructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf imms? ∧
    ∀ imms, imms? = some imms →
      runtimeRefinementWithWFOn (forksAfter forks fork) wf gasBound cfg (runtimeCodeOf imms)
        contract (restrictImmutables contract imms)

/-- Top-level refinement of a contract with immutables under the forks `forks`, a storage
    well-formedness precondition and a gas bound for runtime calls: `deploymentRefinement` at
    every deployment of `initcode` under a fork of `forks` (the deployment inputs of
    `typedConstructorRefinementOn`), for one `runtimeCodeOf` shared by all of them. -/
inductive contractRefinementWFOn (forks : ForkSet) (wf : StorageWF) (gasBound : GasBound)
    (cfg : Config) (initcode : ByteArray) (contract : ContractDecl) : Prop where
  | intro (runtimeCodeOf : Store → ByteArray) :
    (∀ (fork : Fork), forks fork →
      ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
      (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas) (args : List Value)
      (deployedInitcode : ByteArray),
      cfg.selfDeployment initcode args = .some deployedInitcode →
      message.code = deployedInitcode →
      message.data = .empty →
      -- Init code never runs in a static message: a creation sends a message that is not static,
      -- and `CREATE`/`CREATE2` are themselves forbidden in a static frame.  The hypothesis
      -- excludes nothing reachable.
      message.isStatic = false →
      deploymentRefinement forks fork wf gasBound cfg contract args message state substate meter
        held runtimeCodeOf) →
    contractRefinementWFOn forks wf gasBound cfg initcode contract

/-- `contractRefinementWFOn` at every supported fork. -/
abbrev contractRefinementWF (wf : StorageWF) (gasBound : GasBound) (cfg : Config)
    (initcode : ByteArray) (contract : ContractDecl) : Prop :=
  contractRefinementWFOn supportedForks wf gasBound cfg initcode contract

/-- Top-level refinement of a contract with immutables under the forks `forks`. -/
abbrev contractRefinementOn (forks : ForkSet) (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) : Prop :=
  contractRefinementWFOn forks trivialStorageWF noGasBound cfg initcode contract

/-- Top-level refinement of a contract with immutables, at every supported fork (Cancun
    onward). -/
abbrev contractRefinement (cfg : Config) (initcode : ByteArray) (contract : ContractDecl) : Prop :=
  contractRefinementOn supportedForks cfg initcode contract

/-- Top-level refinement of a contract with immutables, from the fork `f` onward. -/
abbrev contractRefinementFrom (f : Fork) (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) : Prop :=
  contractRefinementOn (forksFrom f) cfg initcode contract

/-- Top-level refinement of a contract with immutables, at the single fork `f`. -/
abbrev contractRefinementAt (f : Fork) (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) : Prop :=
  contractRefinementOn (onlyFork f) cfg initcode contract

/-- A contract refinement holds on every smaller set of forks. -/
theorem contractRefinementWFOn.mono {forks forks' : ForkSet} {wf : StorageWF}
    {gasBound : GasBound} {cfg : Config} {initcode : ByteArray} {contract : ContractDecl}
    (hsub : ∀ fork, forks' fork → forks fork)
    (h : contractRefinementWFOn forks wf gasBound cfg initcode contract) :
    contractRefinementWFOn forks' wf gasBound cfg initcode contract := by
  cases h with
  | intro runtimeCodeOf h =>
    refine .intro runtimeCodeOf fun fork hfork Meter _ _ message state substate meter held args d
      hdeploy hcode hcalldata hperm => ?_
    obtain ⟨imms?, hctor, hrt⟩ := h fork (hsub fork hfork) Meter message state substate meter held
      args d hdeploy hcode hcalldata hperm
    exact ⟨imms?, hctor, fun imms himms =>
      (hrt imms himms).mono fun f hf => ⟨hsub f hf.1, hf.2⟩⟩

/-! ### Proving it: constructor and runtime separately -/

/-- The final immutables of a successful constructor run are well-typed (other results carry
    none). -/
def ctorImmutablesFit (contract : ContractDecl) (steleRes : ExecResult fork Meter) : Prop :=
  match steleRes with
  | .returned frame _ _ => immutablesFit contract frame.immutables
  | _ => True

/-- A contract without immutables deploys well-typed immutables trivially. -/
theorem ctorImmutablesFit_noImmutables {contract : ContractDecl} {steleRes : ExecResult fork Meter}
    (h : contract.immutables = []) : ctorImmutablesFit contract steleRes := by
  unfold ctorImmutablesFit; split
  · intro d hd; simp [h] at hd
  · trivial

/-- The constructor half as proved: `constructorRefinementFor`, plus that the deployed immutables
    are well-typed (discharged automatically for a contract without immutables). -/
inductive typedConstructorRefinementFor (fork : Fork) (cfg : Config) (contract : ContractDecl)
    (args : List Value) (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (runtimeCodeOf : Store → ByteArray) : Prop where
  | execution {steleRes} :
    steleCtorExec fork cfg contract args (startFrame message state substate meter) steleRes →
    ctorResultEquiv (EVM.Ξ fork message state substate meter held) steleRes runtimeCodeOf →
    (hfit : ctorImmutablesFit contract steleRes :=
      by exact ctorImmutablesFit_noImmutables (by rfl)) →
    typedConstructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf
  | unconstrained :
    unconstrained (EVM.Ξ fork message state substate meter held) →
    typedConstructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf

/-- `typedConstructorRefinementFor` at every deployment of `initcode` under a fork of `forks`. -/
def typedConstructorRefinementOn (forks : ForkSet) (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) (runtimeCodeOf : Store → ByteArray) : Prop :=
  ∀ (fork : Fork), forks fork →
    ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) (args : List Value)
    (deployedInitcode : ByteArray),
    cfg.selfDeployment initcode args = .some deployedInitcode →
    message.code = deployedInitcode →
    message.data = .empty →
    message.isStatic = false →  -- unreachable otherwise, see `contractRefinementWF`
    typedConstructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf

/-- `typedConstructorRefinementOn` at every supported fork. -/
abbrev typedConstructorRefinement (cfg : Config) (initcode : ByteArray) (contract : ContractDecl)
    (runtimeCodeOf : Store → ByteArray) : Prop :=
  typedConstructorRefinementOn supportedForks cfg initcode contract runtimeCodeOf

/-- A constructor refinement holds on every smaller set of forks. -/
theorem typedConstructorRefinementOn.mono {forks forks' : ForkSet} {cfg : Config}
    {initcode : ByteArray} {contract : ContractDecl} {runtimeCodeOf : Store → ByteArray}
    (hsub : ∀ fork, forks' fork → forks fork)
    (h : typedConstructorRefinementOn forks cfg initcode contract runtimeCodeOf) :
    typedConstructorRefinementOn forks' cfg initcode contract runtimeCodeOf :=
  fun fork hfork => h fork (hsub fork hfork)

theorem typedConstructorRefinementFor.toDeployment {forks : ForkSet} {wf : StorageWF}
    {gasBound : GasBound} {cfg : Config}
    {contract : ContractDecl} {args : List Value} {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {runtimeCodeOf : Store → ByteArray}
    (h : typedConstructorRefinementFor fork cfg contract args message state substate meter held
      runtimeCodeOf)
    (hrt : ∀ imms, immutablesFit contract imms →
      runtimeRefinementWithWFOn forks wf gasBound cfg (runtimeCodeOf imms) contract
        (restrictImmutables contract imms)) :
    deploymentRefinement forks fork wf gasBound cfg contract args message state substate meter
      held runtimeCodeOf := by
  cases h with
  | unconstrained hu => exact ⟨none, .unconstrained hu, fun _ h => by cases h⟩
  | @execution steleRes hstele hres hfit =>
      refine ⟨_, .execution hstele hres, fun imms himms => ?_⟩
      cases steleRes with
      | returned frame _ _ =>
          cases himms
          exact (hrt _ hfit).mono fun _ hf => hf.1
      | _ => cases himms

/-- **The usual proof route**: a constructor proof for some `runtimeCodeOf`, and a runtime proof
    of `runtimeCodeOf imms` for every well-typed immutables store `imms`. -/
theorem contractRefinementWF.of_runtime {forks : ForkSet} {wf : StorageWF} {gasBound : GasBound}
    {cfg : Config} {initcode : ByteArray} {contract : ContractDecl}
    {runtimeCodeOf : Store → ByteArray}
    (hctor : typedConstructorRefinementOn forks cfg initcode contract runtimeCodeOf)
    (hrt : ∀ imms, immutablesFit contract imms →
      runtimeRefinementWithWFOn forks wf gasBound cfg (runtimeCodeOf imms) contract
        (restrictImmutables contract imms)) :
    contractRefinementWFOn forks wf gasBound cfg initcode contract :=
  .intro runtimeCodeOf fun fork hfork Meter _ _ message state substate meter held args d hdeploy
      hcode hcalldata hperm =>
    (hctor fork hfork Meter message state substate meter held args d hdeploy hcode hcalldata
      hperm).toDeployment hrt

/-- `contractRefinementWF.of_runtime` without a storage precondition or gas bound. -/
theorem contractRefinement.of_runtime {forks : ForkSet} {cfg : Config} {initcode : ByteArray}
    {contract : ContractDecl} {runtimeCodeOf : Store → ByteArray}
    (hctor : typedConstructorRefinementOn forks cfg initcode contract runtimeCodeOf)
    (hrt : ∀ imms, immutablesFit contract imms →
      runtimeRefinementOn forks cfg (runtimeCodeOf imms) contract
        (restrictImmutables contract imms)) :
    contractRefinementOn forks cfg initcode contract :=
  contractRefinementWF.of_runtime hctor fun imms hfit =>
    runtimeRefinementWithWF_trivial_iff.mpr (hrt imms hfit)

/-! ### Contracts without immutables -/

/-- **Contracts without immutables**: the constructor returns `runtimeCode`, which refines the spec
    under the storage precondition `wf` and gas bound `gasBound`. -/
theorem contractRefinementWF.of_constant {forks : ForkSet} {wf : StorageWF}
    {gasBound : GasBound} {cfg : Config} {initcode runtimeCode : ByteArray}
    {contract : ContractDecl}
    (hctor : typedConstructorRefinementOn forks cfg initcode contract (fun _ => runtimeCode))
    (hrt : runtimeRefinementWithWFOn forks wf gasBound cfg runtimeCode contract)
    (himm : contract.immutables = [] := by rfl) :
    contractRefinementWFOn forks wf gasBound cfg initcode contract :=
  contractRefinementWF.of_runtime hctor fun imms _ => by
    rw [restrictImmutables_noImmutables himm]
    exact hrt

/-- **Contracts without immutables**: the constructor returns `runtimeCode`, which refines the
    spec. -/
theorem contractRefinement.of_constant {forks : ForkSet} {cfg : Config}
    {initcode runtimeCode : ByteArray} {contract : ContractDecl}
    (hctor : typedConstructorRefinementOn forks cfg initcode contract (fun _ => runtimeCode))
    (hrt : runtimeRefinementOn forks cfg runtimeCode contract)
    (himm : contract.immutables = [] := by rfl) :
    contractRefinementOn forks cfg initcode contract :=
  contractRefinementWF.of_constant hctor (runtimeRefinementWithWF_trivial_iff.mpr hrt) himm

end Stele
