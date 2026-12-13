import Reasoning.Reach
import Reasoning.SteleBody
import Stele.SolidityLayout
import Stele.Refine
import Reasoning.RefineNat

/-!
# Constructor — reusable constructor-equivalence proof skeletons

Contract-agnostic glue for constructors whose Solidity/Stele constructor has no parameters and no
body.  Callers still prove their concrete initcode trace (an `RDret` from the starting frame); the
deployment, the Stele-side empty-constructor execution and the constructor-equivalence wrapper are
shared.

The wrappers conclude at the gas meter `Nat`, the meter of the `RD` cursor: per message
(`typedConstructorRefinementFor`) and as the Nat-meter closures of `Reasoning.RefineNat`.  The Stele
closures over every lawful meter are not reached from them: see ETHLIB-NOTES §5.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Reach
open EthLib.Execution.State (TransactionState)

namespace Reasoning.Theory

variable {fork : Fork}

/-- Successful Solidity deployment of an empty-parameter constructor implies the argument list has
    the constructor parameter length. -/
theorem emptyCtorDeployment_args_length
    {cfg : Config} {contract : ContractDecl} {initcode deployedInitcode : ByteArray}
    {args : List Value}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode) :
    args.length = contract.ctor.params.length := by
  rw [hself, hparams] at hdeploy
  rw [hparams]
  cases args with
  | nil => rfl
  | cons arg rest =>
      simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?] at hdeploy

/-- Successful Solidity deployment of an empty-parameter constructor appends no ABI tail. -/
theorem emptyCtorDeployment_eq_initcode
    {cfg : Config} {contract : ContractDecl} {initcode deployedInitcode : ByteArray}
    {args : List Value}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode) :
    deployedInitcode = initcode := by
  rw [hself, hparams] at hdeploy
  cases args with
  | nil =>
      simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?] at hdeploy
      exact hdeploy.symm
  | cons arg rest =>
      simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?] at hdeploy

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- An empty constructor body returns at once, with nothing changed. -/
theorem emptyCtorBodyReturns
    {cfg : Config} {contract : ContractDecl} (evm : Evm fork Meter) (locals immutables : Store)
    (hbody : contract.ctor.body = []) :
    ExecTransitionBody fork cfg contract evm locals contract.ctor.body
      (.returned { contract := contract, locals := locals, immutables := immutables } evm none)
      immutables := by
  rw [hbody]
  exact ExecFuncBody.execBlockOK ExecBlock.nil

/-- The Stele constructor of an empty-parameter, empty-body contract without immutables returns
    from the starting frame. -/
theorem emptySteleCtorExec
    {cfg : Config} {contract : ContractDecl} {args : List Value}
    {initcode deployedInitcode : ByteArray} {evm : Evm fork Meter}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode)
    (himm : contract.immutables = [] := by rfl) :
    steleCtorExec fork cfg contract args evm
      (.returned
        { contract := contract
          locals := Std.HashMap.ofList (List.zip (contract.ctor.params.map Param.name) args)
          immutables := ∅ }
        evm none) := by
  refine steleCtorExec.intro (emptyCtorDeployment_args_length hself hparams hdeploy) rfl ?_
  rw [initialImmutables_noImmutables himm]
  exact emptyCtorBodyReturns _ _ _ hbody

/-- The Stele constructor of an empty-parameter contract without immutables runs its body from
    an empty store. -/
theorem steleEmptyParamsCtorExec_of_body {cfg : Config} {decl : ContractDecl}
    {evm : Evm fork Meter} {res : ExecResult fork Meter}
    (hparams : decl.ctor.params = [])
    (hbody : ExecTransitionBody fork cfg decl evm ∅ decl.ctor.body res)
    (himm : decl.immutables = [] := by rfl) :
    steleCtorExec fork cfg decl [] evm res := by
  refine steleCtorExec.intro (by rw [hparams]; rfl) (by rw [hparams]) ?_
  rw [initialImmutables_noImmutables himm]; exact hbody

end Stele

end Reasoning.Theory

namespace Reasoning.Reach

open Reasoning.Theory

variable {fork : Fork} {cfg : Config} {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}

/-- **Empty constructors.**  An initcode trace that returns `runtimeCode` and leaves the state as
    it was refines the empty Stele constructor. -/
theorem RDret.emptyConstructorRefinement {contract : ContractDecl}
    {initcode runtimeCode deployedInitcode : ByteArray} {args : List Value}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode)
    (rd : RDret fork msg (startFrame msg state substate g) state runtimeCode)
    (himm : contract.immutables = [] := by rfl) :
    typedConstructorRefinementFor fork cfg contract args msg state substate g held
      (fun _ => runtimeCode) := by
  rcases RDend.xi (held := held) rd with hu | ⟨r, hr, herr, hout, hst⟩
  · exact .unconstrained hu
  · exact .execution (emptySteleCtorExec hself hparams hbody hdeploy himm)
      (.success hr herr rfl (stateEquiv_of_dropReads hst) hout)
      (ctorImmutablesFit_noImmutables himm)

/-- A returning initcode trace for an empty-parameter constructor whose Stele body returns with
    an equivalent final state. -/
theorem RDret.constructorRefinementEmptyParams {decl : ContractDecl} {runtime : ByteArray}
    {acc : TransactionState} {final : Evm fork Nat} {frame : Frame}
    (rd : RDret fork msg (startFrame msg state substate g) acc runtime)
    (hparams : decl.ctor.params = [])
    (hbody : ExecTransitionBody fork cfg decl (startFrame msg state substate g) ∅ decl.ctor.body
      (.returned frame final none))
    (ha : EVM.StateEquiv acc final.state)
    (himm : decl.immutables = [] := by rfl) :
    typedConstructorRefinementFor fork cfg decl [] msg state substate g held (fun _ => runtime) := by
  rcases RDend.xi (held := held) rd with hu | ⟨r, hr, herr, hout, hst⟩
  · exact .unconstrained hu
  · exact .execution (steleEmptyParamsCtorExec_of_body hparams hbody himm)
      (.success hr herr rfl ((stateEquiv_of_dropReads hst).trans ha) hout)
      (ctorImmutablesFit_noImmutables himm)

/-- A reverting initcode trace for an empty-parameter constructor whose Stele body reverts. -/
theorem RDrev.constructorRefinementEmptyParams {decl : ContractDecl} {runtime : ByteArray}
    (rd : RDrev fork msg (startFrame msg state substate g))
    (hparams : decl.ctor.params = [])
    (hbody : ExecTransitionBody fork cfg decl (startFrame msg state substate g) ∅ decl.ctor.body
      .reverted)
    (himm : decl.immutables = [] := by rfl) :
    typedConstructorRefinementFor fork cfg decl [] msg state substate g held (fun _ => runtime) := by
  rcases RDend.xi (held := held) rd with hu | ⟨r, hr, herr⟩
  · exact .unconstrained hu
  · exact .execution (steleEmptyParamsCtorExec_of_body hparams hbody himm)
      (.revert hr herr rfl) (ctorImmutablesFit_noImmutables himm)

/-- **Empty constructors, every deployment** (Nat meter): an initcode that returns `runtimeCode`
    and leaves the state as it was, from every starting frame, refines the empty constructor. -/
theorem emptyConstructorCorrect_of_RDret {forks : ForkSet} {contract : ContractDecl}
    {initcode runtimeCode : ByteArray}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hrun : ∀ {fork : Fork} (msg : Message fork) (state : TransactionState) (substate : Substate)
      (g : Nat), forks fork → msg.code = initcode → g ≤ msg.gas →
      RDret fork msg (startFrame msg state substate g) state runtimeCode)
    (himm : contract.immutables = [] := by rfl) :
    typedConstructorRefinementNatOn forks cfg initcode contract (fun _ => runtimeCode) := by
  intro fork hfork msg state substate g held args d hdeploy hcode _ _
  rw [emptyCtorDeployment_eq_initcode hself hparams hdeploy] at hcode
  exact RDret.emptyConstructorRefinement hself hparams hbody hdeploy
    (hrun msg state substate g hfork hcode held) himm

/-- **Empty constructors, whole contract** (Nat meter). -/
theorem emptyContractCorrect_of_RDret {forks : ForkSet} {contract : ContractDecl}
    {initcode runtimeCode : ByteArray}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hrun : ∀ {fork : Fork} (msg : Message fork) (state : TransactionState) (substate : Substate)
      (g : Nat), forks fork → msg.code = initcode → g ≤ msg.gas →
      RDret fork msg (startFrame msg state substate g) state runtimeCode)
    (hruntime : runtimeRefinementNatOn forks cfg runtimeCode contract)
    (himm : contract.immutables = [] := by rfl) :
    contractRefinementNatOn forks cfg initcode contract :=
  contractRefinementNat.of_constant
    (emptyConstructorCorrect_of_RDret hself hparams hbody hrun himm) hruntime himm

end Reasoning.Reach
