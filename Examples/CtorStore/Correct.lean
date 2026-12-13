import Examples.CtorStore.Spec
import Examples.CtorStore.Bytecode
import Examples.CtorStore.CreationBytecode
import Examples.CtorStore.RuntimeBlocks
import Examples.CtorStore.InitcodeBlocks
import Reasoning.ABI
import Reasoning.Storage
import Reasoning.Memory
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Reach
import Reasoning.Constructor
import Reasoning.VyperImmutables

/-!
# CtorStore — whole-contract refinement for a constructor storage write

The constructor takes one ABI-encoded `uint256` argument and stores it in slot 0.  The runtime has
no public transitions, so every runtime call reverts and corresponds to Stele no-dispatch.

The bytecode runs are the generated block summaries of `RuntimeBlocks.lean` and
`InitcodeBlocks.lean` (`scripts/generate_rd_blocks.py`, the latter over the creation code followed
by any constructor-argument tail).
-/

namespace Examples.CtorStore

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Reasoning.VyperImmutables (holds_append_right holds_copy copy_eq_writeWord)
open EthLib.Execution.Evm.Logic (Holds holds_self)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## Runtime side -/

theorem ctorStoreDispatch_none (cd : ByteArray) :
    dispatchMsg CtorStore.contract cd = none := by
  rw [dispatchMsg_eq_dispatchList CtorStore.contract cd]
  rfl

/-- The runtime stores the free pointer and reverts. -/
theorem ctorStoreRuntimeRevert (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hcode : msg.code = ctorStoreRuntimeBytecode) (hg : g ≤ msg.gas) :
    RDrev fork msg (startFrame msg state substate g) :=
  RuntimeBlocks.ctorStoreRuntime_block_0 hF (by rd_ov) (RD.initState hcode hg)

/-- Every runtime call refines Stele's no-dispatch, at every supported fork, at the meter `Nat`. -/
theorem ctorStoreRuntimeCorrect :
    runtimeRefinementNat ctorStoreConfig ctorStoreRuntimeBytecode CtorStore.contract :=
  runtimeRefinementNatOn.intro fun _ hfork _ _ _ _ held hcode _ =>
    (ctorStoreRuntimeRevert hfork hcode held).reEquivNoDispatch (ctorStoreDispatch_none _)

/-! ## Constructor side -/

/-- Solidity deployment accepts exactly one in-range integer, appended as its 32-byte word. -/
theorem ctorStoreDeployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    ctorStoreConfig.selfDeployment ctorStoreCreationBytecode args = some deployedInitcode →
    ∃ i : Int,
      args = [.int i]
        ∧ 0 ≤ i
        ∧ i < ((EVM.twoPow 256 : Nat) : Int)
        ∧ deployedInitcode = ctorStoreCreationBytecode ++ wordBytes (BitVec.ofNat 256 i.toNat) := by
  intro h
  rcases args with _ | ⟨v, _ | ⟨v2, rest⟩⟩
  · simp [ctorStoreConfig, genSolidityConstructorDeployment, CtorStore.contract, CtorStore.ctor,
      encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, CtorStore.uint256] at h
  · cases v with
    | int i =>
        by_cases hb : 0 ≤ i ∧ i < ((EVM.twoPow 256 : Nat) : Int)
        · refine ⟨i, rfl, hb.1, hb.2, ?_⟩
          simp [ctorStoreConfig, genSolidityConstructorDeployment, CtorStore.contract,
            CtorStore.ctor, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
            CtorStore.uint256, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
            encodeABIWord?] at h
          rw [ite_eq_left hb] at h
          simp only [Option.bind_some, Option.some.injEq] at h
          rw [← h, toByteArray_eq_toBytesBE]
        · simp [ctorStoreConfig, genSolidityConstructorDeployment, CtorStore.contract,
            CtorStore.ctor, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
            CtorStore.uint256, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
            encodeABIWord?] at h
          rw [ite_eq_right hb] at h
          simp at h
    | _ =>
        simp [ctorStoreConfig, genSolidityConstructorDeployment, CtorStore.contract,
          CtorStore.ctor, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
          CtorStore.uint256, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
          encodeABIWord?] at h
  · cases v <;>
      simp [ctorStoreConfig, genSolidityConstructorDeployment, CtorStore.contract,
        CtorStore.ctor, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
        CtorStore.uint256, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
        encodeABIWord?] at h

/-- Bytes held by the first part of a concatenation. -/
theorem holds_append_left {a b bytes : ByteArray} {off : Nat} (h : Holds a off bytes) :
    Holds (a ++ b) off bytes :=
  Holds.of_byteAtOrZero (by rw [ByteArray.size_append]; have := h.1; omega) fun i hi => by
    rw [EthLib.Base.byteAtOrZero_append, ite_eq_left (by have := h.1; omega)]
    exact h.byteAtOrZero_eq hi

/-- The runtime code sits in the creation code at offset 20. -/
theorem ctorStoreCreation_holds20 : Holds ctorStoreCreationBytecode 20 ctorStoreRuntimeBytecode :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The constructor argument sits right after the creation code. -/
theorem ctorStoreArg_holds28 (w : U256) :
    Holds (ctorStoreCreationBytecode ++ wordBytes w) 28 (wordBytes w) :=
  holds_append_right (a := ctorStoreCreationBytecode) (off := 0) (holds_self _)

/-- The initcode copies its argument to memory, stores it in slot 0, copies the runtime code to
    memory and returns it (the generated summary `ctorStoreInit_block_0`). -/
theorem ctorStoreInitcodeRun (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat} (w : U256)
    (hcode : msg.code = ctorStoreCreationBytecode ++ wordBytes w) (hg : g ≤ msg.gas)
    (hstatic : msg.isStatic = false) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState state msg.currentTarget (U256.toBeBytes (0 : U256)) w)
      ctorStoreRuntimeBytecode := by
  have hcopy : memoryWrite (grow .empty [((0 : U256), (32 : U256))]) 0
      ⟨(bufferRead (ctorStoreCreationBytecode ++ wordBytes w) 28 32).toArray⟩ =
      writeWord .empty 0 w :=
    copy_eq_writeWord (ctorStoreArg_holds28 w)
  have hm : Holds (memoryWrite (grow .empty [((0 : U256), (32 : U256))]) 0
      ⟨(bufferRead (ctorStoreCreationBytecode ++ wordBytes w) 28 32).toArray⟩) 0
      (wordBytes w) := by
    rw [hcopy]; exact holds_writeWord rfl 0 w
  have hret := holds_copy (mem := writeWord .empty 0 w)
    (a := (0 : U256)) (len := (8 : U256)) (off := 0) (size_writeWord_mod rfl 0 w) (by decide)
    (holds_append_left (b := wordBytes w) ctorStoreCreation_holds20) (by decide)
  rw [← hcopy] at hret
  exact InitcodeBlocks.ctorStoreInit_block_0 hF (by rd_ov) hm hstatic hret (by decide +kernel)
    (RD.initState (state := state) (substate := substate) hcode hg)

/-! ## The Stele constructor -/

/-- A non-negative integer's word is its number. -/
theorem fromSigned_of_nonneg {i : Int} (h0 : 0 ≤ i) :
    U256.fromSigned i = BitVec.ofNat 256 i.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp [U256.fromSigned, BitVec.ofInt_natCast]

theorem ctorStoreAssign (evm : Evm fork Nat) (L : Store) (imms : Store) (i : Int)
    (h0 : 0 ≤ i) (hbase : L.get? "stored" = none) :
    assignStorageRef? ctorStoreConfig
        { contract := CtorStore.contract, locals := L, immutables := imms } evm
        .storage { base := "stored", steps := [] } (.int i)
      = .ok ({ contract := CtorStore.contract, locals := L, immutables := imms },
             setOwnStorage evm ((ownStorage evm).store 0 (BitVec.ofNat 256 i.toNat))) := by
  have her : evalStorageRef ctorStoreConfig
      { contract := CtorStore.contract, locals := L, immutables := imms } evm
      { base := "stored", steps := [] } = .ok { base := "stored", steps := [] } := by
    simp [evalStorageRef, bind, EvalResult.bind, pure]
  have hty : storageTypeAt? CtorStore.contract.storage { base := "stored", steps := [] } =
      some (.elem (.int (.uint ⟨256, by decide⟩))) := by
    simp [storageTypeAt?, CtorStore.contract]
  have hbackend : ctorStoreConfig.storageBackend =
      solidityStorageBackend CtorStore.generatedStorageBackend.locate? := rfl
  have hloc : CtorStore.generatedStorageBackend.locate?
      { base := "stored", steps := [] } = some (.leaf (uint256Loc 0)) := rfl
  refine assignStorageRef_storage_scalar hbase her hty hbackend hloc (Or.inl ⟨_, rfl⟩) ?_
  rw [storageLocStore_uint256_int, fromSigned_of_nonneg h0]
  rfl

theorem ctorStoreCtorBodyReturns (evm : Evm fork Nat) (locals imms : Store) (i : Int)
    (h0 : 0 ≤ i)
    (hx : locals.get? "x" = some (.int i))
    (hbase : locals.get? "stored" = none) (hperm : evm.message.isStatic = false) :
    ExecTransitionBody fork ctorStoreConfig CtorStore.contract evm locals
      CtorStore.contract.ctor.body
      (.returned { contract := CtorStore.contract, locals := locals, immutables := imms }
        (setOwnStorage evm ((ownStorage evm).store 0 (BitVec.ofNat 256 i.toNat))) none)
      imms := by
  refine ExecFuncBody.execBlockOK
    (ExecBlock.consNormal (ExecStmt.assign (Or.inr hperm) ?_
      (ctorStoreAssign evm locals imms i h0 hbase)) ExecBlock.nil)
  show evalExpr? ctorStoreConfig _ evm (.var "x") = .ok (.int i)
  simp only [evalExpr?, EvalResult.ofOption, hx]

theorem ctorStoreSteleCtorExec (evm : Evm fork Nat) (i : Int) (h0 : 0 ≤ i)
    (hperm : evm.message.isStatic = false) :
    steleCtorExec fork ctorStoreConfig CtorStore.contract [.int i] evm
      (.returned
        { contract := CtorStore.contract
          locals := Std.HashMap.ofList
            (List.zip (CtorStore.contract.ctor.params.map Param.name) [.int i])
          immutables := ∅ }
        (setOwnStorage evm ((ownStorage evm).store 0 (BitVec.ofNat 256 i.toNat))) none) := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact ctorStoreCtorBodyReturns _ _ _ i h0
    (by simp [CtorStore.contract, CtorStore.ctor])
    (by simp [CtorStore.contract, CtorStore.ctor]) hperm

/-! ## Constructor refinement -/

/-- The creation/initcode bytecode refines the Stele constructor, at every supported fork, at the
    meter `Nat`. -/
theorem ctorStoreConstructorCorrect :
    typedConstructorRefinementNat ctorStoreConfig ctorStoreCreationBytecode CtorStore.contract
      (fun _ => ctorStoreRuntimeBytecode) := by
  intro fork hfork msg state substate g held args d hdeploy hcode _ hstatic
  rcases ctorStoreDeployment_shape hdeploy with ⟨i, rfl, h0, _, rfl⟩
  rcases RDend.xi (held := held)
      (ctorStoreInitcodeRun hfork (state := state) (substate := substate) _ hcode held hstatic)
    with hu | ⟨r, hr, herr, hout, hst⟩
  · exact .unconstrained hu
  · refine .execution (ctorStoreSteleCtorExec _ i h0 hstatic)
      (.success hr herr rfl ?_ hout)
    exact (stateEquiv_of_dropReads hst).trans
      (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv _ 0 _))

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime code it
    deploys. -/
theorem ctorStoreCorrect :
    contractRefinementNat ctorStoreConfig ctorStoreCreationBytecode CtorStore.contract :=
  contractRefinementNat.of_constant ctorStoreConstructorCorrect ctorStoreRuntimeCorrect

end Examples.CtorStore
