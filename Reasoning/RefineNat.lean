import Stele.Refine

/-!
# Refinement at the gas meter `Nat`

Stele's closures (`runtimeRefinementOn`, `typedConstructorRefinementOn`, `contractRefinementWFOn`)
quantify over every lawful gas meter.  The bytecode proofs (the `RD` cursor) track exact gas, so
they hold at the meter `Nat` only (ETHLIB-NOTES §5).  This file states the same closures with the
meter fixed to `Nat`; the examples prove these.  Each is implied by its Stele counterpart
(`*.toNat`), so nothing proved here is weaker than what the Stele closure would give at `Nat`.

The definitions are a stopgap until §5 settles which meters the closures range over.
-/

namespace Reasoning.Theory

open Stele EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

/-- `runtimeRefinementWithWFOn` at the meter `Nat`. -/
def runtimeRefinementWithWFNatOn (forks : ForkSet) (wf : StorageWF) (gasBound : GasBound)
    (cfg : Config) (bytecode : ByteArray) (contract : ContractDecl) (immutables : Store := ∅) :
    Prop :=
  ∀ (fork : Fork), forks fork →
    ∀ (message : Message fork) (state : TransactionState) (substate : Substate) (g : Nat)
    (held : GasMeter.gasHeld g ≤ message.gas),
    message.code = bytecode →
    message.data.size < 2 ^ 256 →
    wf fork state message →
    gasBound message.gas →
    runtimeRefinementFor fork cfg contract message state substate g held immutables

/-- `runtimeRefinementOn` at the meter `Nat`. -/
abbrev runtimeRefinementNatOn (forks : ForkSet) (cfg : Config) (bytecode : ByteArray)
    (contract : ContractDecl) (immutables : Store := ∅) : Prop :=
  runtimeRefinementWithWFNatOn forks trivialStorageWF noGasBound cfg bytecode contract immutables

/-- `runtimeRefinement` (every supported fork) at the meter `Nat`. -/
abbrev runtimeRefinementNat (cfg : Config) (bytecode : ByteArray) (contract : ContractDecl)
    (immutables : Store := ∅) : Prop :=
  runtimeRefinementNatOn supportedForks cfg bytecode contract immutables

/-- Prove a Nat-meter runtime refinement message by message. -/
theorem runtimeRefinementNatOn.intro {forks : ForkSet} {cfg : Config} {bytecode : ByteArray}
    {contract : ContractDecl} {immutables : Store}
    (h : ∀ (fork : Fork), forks fork →
      ∀ (message : Message fork) (state : TransactionState) (substate : Substate) (g : Nat)
      (held : GasMeter.gasHeld g ≤ message.gas),
      message.code = bytecode → message.data.size < 2 ^ 256 →
      runtimeRefinementFor fork cfg contract message state substate g held immutables) :
    runtimeRefinementNatOn forks cfg bytecode contract immutables :=
  fun fork hf message state substate g held hcode hsize _ _ =>
    h fork hf message state substate g held hcode hsize

/-- The Stele closure gives its Nat-meter counterpart. -/
theorem runtimeRefinementWithWFOn.toNat {forks : ForkSet} {wf : StorageWF} {gasBound : GasBound}
    {cfg : Config} {bytecode : ByteArray} {contract : ContractDecl} {immutables : Store}
    (h : runtimeRefinementWithWFOn forks wf gasBound cfg bytecode contract immutables) :
    runtimeRefinementWithWFNatOn forks wf gasBound cfg bytecode contract immutables := by
  cases h with
  | intro h =>
    exact fun fork hf message state substate g held => h fork hf Nat message state substate g held

/-- `typedConstructorRefinementOn` at the meter `Nat`. -/
def typedConstructorRefinementNatOn (forks : ForkSet) (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) (runtimeCodeOf : Store → ByteArray) : Prop :=
  ∀ (fork : Fork), forks fork →
    ∀ (message : Message fork) (state : TransactionState) (substate : Substate) (g : Nat)
    (held : GasMeter.gasHeld g ≤ message.gas) (args : List Value) (deployedInitcode : ByteArray),
    cfg.selfDeployment initcode args = .some deployedInitcode →
    message.code = deployedInitcode →
    message.data = .empty →
    message.isStatic = false →
    typedConstructorRefinementFor fork cfg contract args message state substate g held
      runtimeCodeOf

/-- `typedConstructorRefinement` (every supported fork) at the meter `Nat`. -/
abbrev typedConstructorRefinementNat (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) (runtimeCodeOf : Store → ByteArray) : Prop :=
  typedConstructorRefinementNatOn supportedForks cfg initcode contract runtimeCodeOf

theorem typedConstructorRefinementOn.toNat {forks : ForkSet} {cfg : Config}
    {initcode : ByteArray} {contract : ContractDecl} {runtimeCodeOf : Store → ByteArray}
    (h : typedConstructorRefinementOn forks cfg initcode contract runtimeCodeOf) :
    typedConstructorRefinementNatOn forks cfg initcode contract runtimeCodeOf :=
  fun fork hf message state substate g held => h fork hf Nat message state substate g held

/-- `contractRefinementWFOn` at the meter `Nat`: the deployment runs at `Nat`, and so do the
    runtime calls to what it deployed. -/
def contractRefinementWFNatOn (forks : ForkSet) (wf : StorageWF) (gasBound : GasBound)
    (cfg : Config) (initcode : ByteArray) (contract : ContractDecl) : Prop :=
  ∃ runtimeCodeOf : Store → ByteArray,
    ∀ (fork : Fork), forks fork →
      ∀ (message : Message fork) (state : TransactionState) (substate : Substate) (g : Nat)
      (held : GasMeter.gasHeld g ≤ message.gas) (args : List Value)
      (deployedInitcode : ByteArray),
      cfg.selfDeployment initcode args = .some deployedInitcode →
      message.code = deployedInitcode →
      message.data = .empty →
      message.isStatic = false →
      ∃ imms?, constructorRefinementFor fork cfg contract args message state substate g held
          runtimeCodeOf imms? ∧
        ∀ imms, imms? = some imms →
          runtimeRefinementWithWFNatOn (forksAfter forks fork) wf gasBound cfg
            (runtimeCodeOf imms) contract (restrictImmutables contract imms)

abbrev contractRefinementNatOn (forks : ForkSet) (cfg : Config) (initcode : ByteArray)
    (contract : ContractDecl) : Prop :=
  contractRefinementWFNatOn forks trivialStorageWF noGasBound cfg initcode contract

/-- `contractRefinement` (every supported fork) at the meter `Nat`. -/
abbrev contractRefinementNat (cfg : Config) (initcode : ByteArray) (contract : ContractDecl) :
    Prop :=
  contractRefinementNatOn supportedForks cfg initcode contract

/-- **The usual proof route at `Nat`**: a constructor proof for some `runtimeCodeOf`, and a runtime
    proof of `runtimeCodeOf imms` for every well-typed immutables store. -/
theorem contractRefinementWFNat.of_runtime {forks : ForkSet} {wf : StorageWF}
    {gasBound : GasBound} {cfg : Config} {initcode : ByteArray} {contract : ContractDecl}
    {runtimeCodeOf : Store → ByteArray}
    (hctor : typedConstructorRefinementNatOn forks cfg initcode contract runtimeCodeOf)
    (hrt : ∀ imms, immutablesFit contract imms →
      runtimeRefinementWithWFNatOn forks wf gasBound cfg (runtimeCodeOf imms) contract
        (restrictImmutables contract imms)) :
    contractRefinementWFNatOn forks wf gasBound cfg initcode contract := by
  refine ⟨runtimeCodeOf, fun fork hfork message state substate g held args d hdeploy hcode
    hcalldata hperm => ?_⟩
  have mono : ∀ imms, immutablesFit contract imms →
      runtimeRefinementWithWFNatOn (forksAfter forks fork) wf gasBound cfg (runtimeCodeOf imms)
        contract (restrictImmutables contract imms) :=
    fun imms hfit f hf => hrt imms hfit f hf.1
  cases hctor fork hfork message state substate g held args d hdeploy hcode hcalldata hperm with
  | unconstrained hu => exact ⟨none, .unconstrained hu, fun _ h => by cases h⟩
  | @execution steleRes hstele hres hfit =>
      refine ⟨_, .execution hstele hres, fun imms himms => ?_⟩
      cases steleRes with
      | returned frame _ _ =>
          cases himms
          exact mono _ hfit
      | _ => cases himms

/-- **Contracts without immutables** at `Nat`: the constructor returns `runtimeCode`, which
    refines the spec. -/
theorem contractRefinementNat.of_constant {forks : ForkSet} {cfg : Config}
    {initcode runtimeCode : ByteArray} {contract : ContractDecl}
    (hctor : typedConstructorRefinementNatOn forks cfg initcode contract (fun _ => runtimeCode))
    (hrt : runtimeRefinementNatOn forks cfg runtimeCode contract)
    (himm : contract.immutables = [] := by rfl) :
    contractRefinementNatOn forks cfg initcode contract :=
  contractRefinementWFNat.of_runtime hctor fun imms _ => by
    rw [restrictImmutables_noImmutables himm]
    exact hrt

end Reasoning.Theory
