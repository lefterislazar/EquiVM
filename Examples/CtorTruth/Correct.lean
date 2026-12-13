import Examples.CtorTruth.Bytecode
import Examples.CtorTruth.Selectors
import Examples.Truth.Correct

/-!
# CtorTruth — whole-contract refinement smoke test

The deployed runtime code is the metadata-free code of `Truth`, so the runtime proof reuses
`Truth`'s bytecode runs; only the Stele side (`CtorTruth.contract`) differs.  The constructor is
empty and payable: the initcode copies the runtime code to memory and returns it.
-/

namespace Examples.CtorTruth

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach Examples.Truth
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

theorem ctorTruthRuntime_eq_truthBytecode : ctorTruthRuntimeBytecode = truthBytecode := rfl

/-- The single-selector dispatch bundle for `truth()`. -/
theorem ctorTruthDispatch :
    SingleSelectorDispatch CtorTruth.contract CtorTruth.truthTransition
      ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ :=
  singleSelectorDispatch rfl rfl ctorTruthSelectorBytes rfl

/-- With zero call value, the body returns `true`. -/
theorem ctorTruthBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (locals : Store) (h : evm.message.value = 0) :
    ExecTransitionBody fork ctorTruthConfig CtorTruth.contract evm locals
      CtorTruth.truthTransition.body
      (.returned { contract := CtorTruth.contract, locals := locals, immutables := imms } evm
        (some [(.bool true)]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by simp [evalExpr?]; rfl)

/-- Every message to the runtime code at the meter `Nat` refines the spec. -/
theorem ctorTruthReEquiv {msg : Message fork} {state : TransactionState} {substate : Substate}
    {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas} (hF : Fork.dencun ≤ fork)
    (hcode : msg.code = ctorTruthRuntimeBytecode) (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork ctorTruthConfig CtorTruth.contract msg state substate g held := by
  have hg : g ≤ msg.gas := held
  by_cases hwv : msg.value = 0
  · by_cases hsz : msg.data.size < 4
    · exact (truthShortRevert hF hcode hg hwv hsz).reEquivNoDispatch
        (ctorTruthDispatch.none_short hsz)
    · rw [Nat.not_lt] at hsz
      cases hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4)
      · exact (truthNoMatchRevert hF hcode hg hwv hsz hsize hmatch).reEquivNoDispatch
          (ctorTruthDispatch.none_nomatch hmatch)
      · have hd : dispatchMsg CtorTruth.contract msg.data = some CtorTruth.truthTransition := by
          rw [ctorTruthDispatch.eq, hmatch]; rfl
        exact (truthSuccess hF hcode hg hwv hsz hsize hmatch).reEquivExecution hd
          (decodeCalldata_empty_ok hsz)
          (ctorTruthBodyReturns _ ∅ hwv)
          (returnEquiv_of_encode boolTrueReturnEncoding)
  · exact (truthCallvalueRevert hF hcode hg hwv).reEquivNonPayable (htr := rfl)
      (hbody := fun _ => bodyReverts_nonPayable hwv)

/-- The runtime code refines the spec, at every supported fork, at the meter `Nat`. -/
theorem ctorTruthRuntimeCorrect :
    runtimeRefinementNat ctorTruthConfig ctorTruthRuntimeBytecode CtorTruth.contract :=
  runtimeRefinementNatOn.intro fun _ hfork _ _ _ _ _ hcode hsize =>
    ctorTruthReEquiv hfork hcode hsize

/-- The initcode refines the (empty) constructor. -/
theorem ctorTruthConstructorCorrect :
    typedConstructorRefinementNat ctorTruthConfig ctorTruthInitcode CtorTruth.contract
      (fun _ => ctorTruthRuntimeBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl
    fun _ _ _ _ hfork hcode hg => truthInitcodeRun hfork hcode hg

/-- **Whole-contract refinement** at the meter `Nat`. -/
theorem ctorTruthCorrect : contractRefinementNat ctorTruthConfig ctorTruthInitcode CtorTruth.contract :=
  contractRefinementNat.of_constant ctorTruthConstructorCorrect ctorTruthRuntimeCorrect

end Examples.CtorTruth
