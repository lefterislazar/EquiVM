import Stele.Refine

/-!
# Behavioral inclusion

`runtimeRefinement` relates every bytecode result on admissible inputs to a Stele execution,
except for running out of gas and for errors that abort the whole execution.  This file states
the inclusion as a theorem, so that it can be cited on its own.

A specification behavior at fixed inputs is an outcome of the message-level judgment
`steleExec`, including `.noMatch` and `.decodingFailed`. The bytecode's result is captured
through `execResultsEquiv`; these two rejection outcomes match only EVM reverts.
-/

namespace Stele

open ABI EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- A bytecode result `r` is captured by the specification, run from the frame `evm`: some run of
    `steleExec` produces a result `execResultsEquiv`-related to `r`. This includes dispatch and
    calldata-decoding failures as explicit Stele execution outcomes. -/
def capturedBySpec (fork : Fork) (cfg : Config) (contract : ContractDecl) (evm : Evm fork Meter)
    (r : Except EvmError (Evm fork Meter)) (immutables : Store := ∅) : Prop :=
  ∃ steleRes returnConvention,
    steleExec fork cfg contract immutables evm steleRes returnConvention ∧
    execResultsEquiv r steleRes returnConvention

/-- Behavioral inclusion at fixed inputs: a `runtimeRefinementFor` derivation says that the
    bytecode's result is unconstrained (out of gas, or aborted) or captured by the
    specification. -/
theorem runtimeRefinementFor_captured {cfg : Config} {contract : ContractDecl}
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {immutables : Store}
    (h : runtimeRefinementFor fork cfg contract message state substate meter held immutables) :
    unconstrained (EVM.Ξ fork message state substate meter held) ∨
    capturedBySpec fork cfg contract (startFrame message state substate meter)
      (EVM.Ξ fork message state substate meter held) immutables := by
  cases h with
  | execution hstele hequiv => exact .inr ⟨_, _, hstele, hequiv⟩
  | unconstrained hu => exact .inl hu

/-- **Behavioral inclusion.**  If the bytecode refines the specification under the forks `forks`,
    then under each of them and each lawful gas meter, on every admissible input (the deployed
    code and calldata shorter than `2^256` bytes), in either permission mode, the bytecode's
    unique result is either unconstrained or captured by a behavior of the specification. -/
theorem runtimeRefinement_behaviors_included {forks : ForkSet} {cfg : Config}
    {bytecode : ByteArray} {contract : ContractDecl} {immutables : Store}
    (h : runtimeRefinementOn forks cfg bytecode contract immutables)
    (fork : Fork) (hfork : forks fork) (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (hcode : message.code = bytecode) (hsize : message.data.size < 2 ^ 256) :
    unconstrained (EVM.Ξ fork message state substate meter held) ∨
    capturedBySpec fork cfg contract (startFrame message state substate meter)
      (EVM.Ξ fork message state substate meter held) immutables := by
  obtain ⟨hrun⟩ := h
  exact runtimeRefinementFor_captured (hrun fork hfork Meter message state substate meter held hcode hsize)

/-- The same inclusion for relations carrying a storage well-formedness precondition and a gas
    bound. -/
theorem runtimeRefinementWithWF_behaviors_included {forks : ForkSet} {wf : StorageWF}
    {gasBound : GasBound} {cfg : Config} {bytecode : ByteArray} {contract : ContractDecl}
    {immutables : Store}
    (h : runtimeRefinementWithWFOn forks wf gasBound cfg bytecode contract immutables)
    (fork : Fork) (hfork : forks fork) (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (hcode : message.code = bytecode) (hsize : message.data.size < 2 ^ 256)
    (hwf : wf fork state message) (hgas : gasBound message.gas) :
    unconstrained (EVM.Ξ fork message state substate meter held) ∨
    capturedBySpec fork cfg contract (startFrame message state substate meter)
      (EVM.Ξ fork message state substate meter held) immutables := by
  obtain ⟨hrun⟩ := h
  exact runtimeRefinementFor_captured
    (hrun fork hfork Meter message state substate meter held hcode hsize hwf hgas)

/-- A captured run that ends in an error ends in a revert, `INVALID`, or a static-mode
    violation. -/
theorem capturedBySpec_error {cfg : Config} {contract : ContractDecl} {evm after : Evm fork Meter}
    {e : EvmError} {immutables : Store}
    (h : capturedBySpec fork cfg contract evm (.ok after) immutables)
    (herr : after.error = some e) :
    e = .revert ∨ e = .invalidOpcode 0xFE ∨ e = .writeInStaticContext := by
  rcases h with ⟨_, _, _, hequiv⟩
  cases hequiv with
  | success h1 h2 => cases h1; rw [herr] at h2; cases h2
  | revert h1 h2 | noMatch h1 h2 | decodingFailed h1 h2 =>
      cases h1; rw [herr] at h2; exact .inl (Option.some.inj h2)
  | invalidHalt h1 h2 => cases h1; rw [herr] at h2; exact .inr (.inl (Option.some.inj h2))
  | staticHalt h1 h2 => cases h1; rw [herr] at h2; exact .inr (.inr (Option.some.inj h2))

/-- A static-mode violation is captured only through a Stele run ending in `.staticViolation`. -/
theorem capturedBySpec_static {cfg : Config} {contract : ContractDecl} {evm after : Evm fork Meter}
    {immutables : Store}
    (h : capturedBySpec fork cfg contract evm (.ok after) immutables)
    (herr : after.error = some .writeInStaticContext) :
    ∃ returnConvention,
      steleExec fork cfg contract immutables evm .staticViolation returnConvention := by
  rcases h with ⟨steleRes, rc, hstele, hequiv⟩
  cases hequiv with
  | success h1 h2 => cases h1; rw [herr] at h2; cases h2
  | revert h1 h2 | noMatch h1 h2 | decodingFailed h1 h2 | invalidHalt h1 h2 =>
      cases h1; rw [herr] at h2; cases h2
  | staticHalt _ _ h3 => exact ⟨rc, h3 ▸ hstele⟩

/-- **No crash.**  A refined bytecode never halts with an exception other than out-of-gas,
    `INVALID`, or a static-mode violation on an admissible input: no stack under- or overflow,
    invalid jump, or other invalid opcode is reachable.  A static-mode violation in turn requires
    a Stele run ending in `.staticViolation` (`capturedBySpec_static`), which only a
    state-changing statement produces.  This holds under every fork the refinement is stated
    for. -/
theorem runtimeRefinement_no_crash {forks : ForkSet} {cfg : Config} {bytecode : ByteArray}
    {contract : ContractDecl} {immutables : Store}
    (h : runtimeRefinementOn forks cfg bytecode contract immutables)
    (fork : Fork) (hfork : forks fork) (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (hcode : message.code = bytecode) (hsize : message.data.size < 2 ^ 256)
    {after : Evm fork Meter} {e : EvmError}
    (hrun : EVM.Ξ fork message state substate meter held = .ok after)
    (herr : after.error = some e) :
    e = .outOfGas ∨ e = .revert ∨ e = .invalidOpcode 0xFE ∨ e = .writeInStaticContext := by
  rcases runtimeRefinement_behaviors_included h fork hfork message state substate meter held
      hcode hsize with hu | hcap
  · rcases hu with ⟨after', hres, herr'⟩ | ⟨e', hres, _⟩
    · rw [hrun] at hres; cases hres; rw [herr] at herr'; exact .inl (Option.some.inj herr')
    · rw [hrun] at hres; cases hres
  · rw [hrun] at hcap; exact .inr (capturedBySpec_error hcap herr)

end Stele
