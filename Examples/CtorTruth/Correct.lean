import Reasoning.ABI
import Examples.CtorTruth.Bytecode
import Examples.Truth.Correct
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Reach
import Stele.Refine

variable {fork : Ethereum.Fork}

/-!
# CtorTruth — whole-contract equivalence smoke test

The runtime proof reuses the existing `Truth` symbolic trace because the deployed runtime bytecode is
the same metadata-free code.  The constructor proof exercises the new constructor-equivalence API and
the Solidity `selfDeployment` hook; the initcode proof is a direct `CODECOPY`/`RETURN` trace for the
empty payable constructor.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 10000

theorem ctorTruthRuntime_eq_truthBytecode :
    ctorTruthRuntimeBytecode = truthBytecode := rfl

/-! ## Runtime side -/

/-- Single-selector dispatch bundle for the `truth()` selector. -/
theorem ctorTruthDispatch :
    SingleSelectorDispatch CtorTruth.contract CtorTruth.truthTransition ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ :=
  singleSelectorDispatch rfl rfl ctorTruthSelectorBytes rfl

/-- `CtorTruth` has exactly one transition, so any successful dispatch yields it. -/
theorem ctorTruthDispatch_unique {cd : ByteArray} {t : TransitionDecl}
    (h : dispatchMsg CtorTruth.contract cd = some t) : t = CtorTruth.truthTransition :=
  dispatch_unique rfl rfl h


/-- With zero call value, the Stele body returns `true`. -/
theorem ctorTruthBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork ctorTruthConfig CtorTruth.contract evm locals
      CtorTruth.truthTransition.body
      (.returned { contract := CtorTruth.contract, locals := locals } evm (some [(.bool true)])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by simp only [evalExpr?]; rfl)


/-- The EVM selector test agrees with the dispatcher comparison. -/
theorem ctorTruthEvmSelector {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    UInt256.eq ⟨2661241298⟩
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 0 32)) ⟨224⟩)
      = if ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == cd.extract 0 4) then ⟨1⟩ else ⟨0⟩ :=
  truthEvmSelector hsz

/-- Decoding `truth()`'s empty argument list succeeds with the empty store. -/
theorem ctorTruthDecode_empty {I : Ethereum.ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (CtorTruth.truthTransition.params.map Param.name)
      (transitionSignature CtorTruth.truthTransition).paramTypes I.calldata = some ∅ := by
  simpa [CtorTruth.truthTransition] using! truthDecode_empty (I := I) hsz

theorem ctorTruthReEquiv_callvalueZero
    {σ A I} {g : Sat256}
    (hcode : I.code = ctorTruthRuntimeBytecode) (hsize : I.calldata.size < Ethereum.UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) :
    runtimeRefinementFor fork ctorTruthConfig CtorTruth.contract σ g.toUInt256 A I := by
  have hcode' : I.code = truthBytecode := by
    rw [← ctorTruthRuntime_eq_truthBytecode]
    exact hcode
  by_cases hsz : I.calldata.size < 4
  · exact (truthX_cvz_short hcode' hwv hsz).reEquivNoDispatch hcode'
      (ctorTruthDispatch.none_short hsz)
  · rw [not_lt] at hsz
    by_cases hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == I.calldata.extract 0 4) = true
    · have hd : dispatchMsg CtorTruth.contract I.calldata = some CtorTruth.truthTransition := by
        rw [ctorTruthDispatch.eq, if_pos hmatch]
      exact (truthX_cvz_success hcode' hwv hsz hsize hmatch).reEquivExecution hcode' hd
        (ctorTruthDecode_empty hsz)
        (ctorTruthBodyReturns (initState σ g A I) ∅
          (by simp only [initState]; exact hwv))
        (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
    · rw [Bool.not_eq_true] at hmatch
      exact (truthX_cvz_revertB hcode' hwv hsz hsize hmatch).reEquivNoDispatch hcode'
        (ctorTruthDispatch.none_nomatch hmatch)

/-- Runtime bytecode refines the Stele runtime specification. -/
theorem ctorTruthRuntimeCorrect :
    runtimeRefinement ctorTruthConfig ctorTruthRuntimeBytecode CtorTruth.contract := by
  refine ⟨fun fork _hfork σ g A I hcode hsize => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · exact ctorTruthReEquiv_callvalueZero (g := Sat256.ofUInt256 g) hcode hsize hwv
  · have hcode' : I.code = truthBytecode := by
      rw [← ctorTruthRuntime_eq_truthBytecode]
      exact hcode
    exact (truthX_callvalue_ne (g := Sat256.ofUInt256 g) hcode' hwv).reEquivNonPayable hcode' rfl rfl
      fun _ca => bodyReverts_nonPayable (by simp only [initState]; exact hwv)

/-! ## Constructor side -/

def ctorTruthInitReturnMem : ByteArray :=
  ctorTruthRuntimeBytecode.write 0 solcFreePtrMem 0 123

theorem ctorTruthRuntime_size : ctorTruthRuntimeBytecode.size = 123 := by
  decide +kernel

theorem ctorTruthRuntime_extract_all :
    ctorTruthRuntimeBytecode.extract 0 123 = ctorTruthRuntimeBytecode := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by decide +kernel)

theorem ctorTruthInitcode_runtime_window :
    ctorTruthInitcode.extract 15 (15 + 123) = ctorTruthRuntimeBytecode := by
  decide +kernel

theorem ctorTruthInitcode_codecopy_mem :
    ctorTruthInitcode.write 15 solcFreePtrMem 0 123 = ctorTruthInitReturnMem := by
  unfold ctorTruthInitReturnMem
  apply ByteArray.ext
  rw [write0_data_from ctorTruthInitcode solcFreePtrMem 15 123 (by decide) (by decide +kernel)]
  rw [write0_data ctorTruthRuntimeBytecode solcFreePtrMem 123 (by decide)
    (by rw [ctorTruthRuntime_size])]
  have hwindow :
      ctorTruthInitcode.data.extract 15 (15 + 123)
        = ctorTruthRuntimeBytecode.data.extract 0 123 := by
    have h1 := congrArg ByteArray.data ctorTruthInitcode_runtime_window
    have h2 := congrArg ByteArray.data ctorTruthRuntime_extract_all
    simpa [ByteArray.data_extract] using h1.trans h2.symm
  rw [hwindow]

theorem ctorTruthFinal_read :
    ctorTruthInitReturnMem.readWithPadding 0 123 = ctorTruthRuntimeBytecode := by
  unfold ctorTruthInitReturnMem
  rw [write0_read_back_gen ctorTruthRuntimeBytecode solcFreePtrMem 123
    (by decide) (by rw [ctorTruthRuntime_size]) (by decide)]
  exact ctorTruthRuntime_extract_all

open ctorTruthCreationBlocks in
/-- The initcode is one block: store the free pointer, `CODECOPY` the runtime to memory 0 and
    `RETURN` it.  The generated summary runs the code followed by any `tail`; here `tail` is
    empty. -/
theorem ctorTruthInitcodeRun {σ A I} {g : Sat256}
    (hcode : I.code = ctorTruthInitcode) :
    RDret fork ctorTruthInitcode g
      (initState σ g A I) σ
      ctorTruthRuntimeBytecode := by
  have hcode' : I.code = ctorTruthCreationBytecode ++ ByteArray.empty := by
    rw [ByteArray.append_empty]; exact hcode
  have r0 : RD fork (ctorTruthCreationBytecode ++ ByteArray.empty) I g (initState σ g A I) ⟨0⟩ []
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode'
  have r := ctorTruthCreation_block_0 (by rd_stack) r0
  rw [ByteArray.append_empty] at r
  change RDret fork ctorTruthInitcode g _ σ
    ((ctorTruthInitcode.write 15 solcFreePtrMem 0 123).readWithPadding 0 123) at r
  rwa [ctorTruthInitcode_codecopy_mem, ctorTruthFinal_read] at r

/-- The creation/initcode bytecode refines the Stele constructor specification. -/
theorem ctorTruthConstructorCorrect :
    typedConstructorRefinement ctorTruthConfig ctorTruthInitcode CtorTruth.contract
      (fun _ => ctorTruthRuntimeBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl (fun hcode => ctorTruthInitcodeRun hcode)

/-- The full contract equivalence combines constructor/initcode and runtime equivalence. -/
theorem ctorTruthCorrect :
    contractRefinement ctorTruthConfig ctorTruthInitcode
      CtorTruth.contract :=
  contractRefinement.of_constant ctorTruthConstructorCorrect ctorTruthRuntimeCorrect
