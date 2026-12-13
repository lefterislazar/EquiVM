import Examples.ERC20.Spec
import Examples.ERC20.Bytecode
import Examples.ERC20.CreationBytecode
import Examples.ERC20.InitcodeBlocks
import Examples.ERC20.Lemmas
import Reasoning.ABI
import Reasoning.Constructor
import Reasoning.Memory
import Reasoning.Storage
import Reasoning.SteleBody
import Reasoning.VyperImmutables

/-! # ERC20 — the constructor

The creation code is a compact hand-assembled straight-line prefix (`creation.hex`, listed in
`CreationBytecode.lean`), followed by the deployed runtime and the ABI-encoded `initialSupply`:

```
CALLVALUE DUP1 ISZERO PUSH1 0x09 JUMPI PUSH0 PUSH0 REVERT     ; non-payable guard
JUMPDEST POP PUSH1 0x80 PUSH1 0x40 MSTORE                      ; free-memory pointer
PUSH1 0x20 PUSH2 0x0acb PUSH1 0x40 CODECOPY PUSH1 0x40 MLOAD   ; initialSupply (offset 2763)
DUP1 CALLER PUSH0 MSTORE PUSH0 PUSH1 0x20 MSTORE PUSH1 0x40 PUSH0 KECCAK256
SSTORE PUSH1 0x02 SSTORE                                       ; balanceOf[caller], totalSupply
PUSH2 0x0a94 PUSH1 0x37 PUSH0 CODECOPY PUSH2 0x0a94 PUSH0 RETURN   ; the runtime (offset 55)
```

Its runs are the generated summaries of `InitcodeBlocks.lean` (over `erc20CreationBytecode ++ tail`,
here `tail = erc20Bytecode ++ wordBytes initialSupply`). -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Reasoning.VyperImmutables (holds_append_right holds_copy copy_eq_writeWord)
open EthLib.Execution.Evm.Logic (Holds holds_self)
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.InitcodeBlocks

variable {fork : Fork}

/-- The initcode: the constructor prefix, then the deployed runtime. -/
def erc20Initcode : ByteArray := erc20CreationBytecode ++ erc20Bytecode

theorem erc20CreationBytecode_size : erc20CreationBytecode.size = 55 := by decide +kernel

theorem erc20Bytecode_size : erc20Bytecode.size = 2708 := by decide +kernel

theorem erc20Initcode_size : erc20Initcode.size = 2763 := by
  rw [erc20Initcode, ByteArray.size_append, erc20CreationBytecode_size, erc20Bytecode_size]

/-! ## Deployment -/

/-- Solidity deployment accepts exactly one in-range integer, appended as its 32-byte word. -/
theorem erc20Deployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    erc20Config.selfDeployment erc20Initcode args = some deployedInitcode →
    ∃ i : Int,
      args = [.int i]
        ∧ 0 ≤ i
        ∧ i < ((EVM.twoPow 256 : Nat) : Int)
        ∧ deployedInitcode = erc20Initcode ++ wordBytes (BitVec.ofNat 256 i.toNat) := by
  intro h
  rcases args with _ | ⟨v, _ | ⟨v2, rest⟩⟩
  · simp [erc20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
      encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, uint256Int] at h
  · cases v with
    | int i =>
        by_cases hb : 0 ≤ i ∧ i < ((EVM.twoPow 256 : Nat) : Int)
        · refine ⟨i, rfl, hb.1, hb.2, ?_⟩
          simp [erc20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, uint256Int,
            staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          rw [ite_eq_left hb] at h
          simp only [Option.bind_some, Option.some.injEq] at h
          rw [← h, toByteArray_eq_toBytesBE]
        · simp [erc20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, uint256Int,
            staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          rw [ite_eq_right hb] at h
          simp at h
    | _ =>
        simp [erc20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
          encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, uint256Int,
          staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
  · cases v <;>
      simp [erc20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, uint256Int,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h

/-! ## The initcode runs -/

/-- The runtime sits in the deployed initcode at offset 55. -/
theorem erc20Ctor_holdsRuntime (w : U256) :
    Holds (erc20CreationBytecode ++ (erc20Bytecode ++ wordBytes w)) 55 erc20Bytecode := by
  have h := holds_append_right (a := erc20CreationBytecode) (off := 0)
    (holds_append_left (b := wordBytes w) (holds_self erc20Bytecode))
  rwa [erc20CreationBytecode_size] at h

/-- The constructor argument sits right after the runtime, at offset 2763. -/
theorem erc20Ctor_holdsArg (w : U256) :
    Holds (erc20CreationBytecode ++ (erc20Bytecode ++ wordBytes w)) 2763 (wordBytes w) := by
  have h := holds_append_right (a := erc20CreationBytecode)
    (holds_append_right (a := erc20Bytecode) (off := 0) (holds_self (wordBytes w)))
  rwa [erc20CreationBytecode_size, erc20Bytecode_size] at h

/-- Non-zero call value: the guard reverts. -/
theorem erc20InitcodeNonpayableRevert (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat} (tail : ByteArray)
    (hcode : msg.code = erc20CreationBytecode ++ tail) (hg : g ≤ msg.gas) (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  erc20Init_block_6 hF (by rd_ov) (erc20Init_block_0_fallthrough hF (by rd_ov)
    (by simp [isZero]; exact hwv) (RD.initState (state := state) (substate := substate) hcode hg))

/-- Zero call value: the two `SSTORE`s, then the runtime is returned. -/
theorem erc20InitcodeSuccess (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat} (w : U256)
    (hcode : msg.code = erc20CreationBytecode ++ (erc20Bytecode ++ wordBytes w)) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hstatic : msg.isStatic = false) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller))) w)
        msg.currentTarget (U256.toBeBytes (2 : U256)) w)
      erc20Bytecode := by
  have hcopy : memoryWrite (grow (writeWord .empty (64 : U256) (128 : U256))
      [((64 : U256), (32 : U256))]) 64
      ⟨(bufferRead (erc20CreationBytecode ++ (erc20Bytecode ++ wordBytes w)) 2763 32).toArray⟩ =
      writeWord (writeWord .empty (64 : U256) (128 : U256)) 64 w :=
    copy_eq_writeWord (erc20Ctor_holdsArg w)
  have hmod : (writeWord (writeWord .empty (64 : U256) (128 : U256)) 64 w).size % 32 = 0 :=
    size_writeWord_mod (size_writeWord_mod rfl _ _) _ _
  have h9 := erc20Init_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState (state := state) (substate := substate) hcode hg)
  exact erc20Init_block_9 hF (by rd_ov) (out := erc20Bytecode)
    (by rw [hcopy]; exact holds_writeWord (size_writeWord_mod rfl _ _) 64 w)
    (by rw [hcopy]; exact holds_writeWord_key_slot hmod) (by simp [size_wordBytes]) hstatic
    (by
      rw [hcopy]
      exact holds_copy (a := 0) (len := 2708) (off := 0)
        (size_writeWord_mod (size_writeWord_mod hmod _ _) _ _) (by decide)
        (erc20Ctor_holdsRuntime w) (by rw [erc20Bytecode_size]; decide))
    erc20Bytecode_size h9

/-! ## The Stele constructor -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The constructor's locals. -/
abbrev erc20CtorLocals (w : U256) : Store :=
  Std.HashMap.ofList [("initialSupply", .int (Int.ofNat w.toNat))]

abbrev erc20CtorFrame (w : U256) : Frame :=
  { contract := erc20Contract, locals := erc20CtorLocals w, immutables := ∅ }

/-- After `balanceOf[msg.sender] = initialSupply`. -/
def erc20CtorBalancePostState (evm : Evm fork Meter) (w : U256) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (erc20BalanceOfSlot (.address evm.message.caller)) w)

/-- After `totalSupply = initialSupply`. -/
def erc20CtorPostState (evm : Evm fork Meter) (w : U256) : Evm fork Meter :=
  setOwnStorage (erc20CtorBalancePostState evm w)
    ((ownStorage (erc20CtorBalancePostState evm w)).store 2 w)

/-- The storage map after `balanceOf[caller] = w`. -/
def erc20CtorBalanceSlots (s : SlotMap) (caller : Address) (w : U256) : SlotMap :=
  s.store (erc20BalanceOfSlot (.address caller)) w

/-- The storage map the constructor leaves: also `totalSupply = w`. -/
def erc20CtorSlots (s : SlotMap) (caller : Address) (w : U256) : SlotMap :=
  (erc20CtorBalanceSlots s caller w).store 2 w

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The storage map the constructor body leaves reads as `erc20CtorSlots`. -/
theorem ownStorage_erc20CtorPostState_load (evm : Evm fork Meter) (w k : U256) :
    (ownStorage (erc20CtorPostState evm w)).load k =
      (erc20CtorSlots (ownStorage evm) evm.message.caller w).load k := by
  simp only [erc20CtorPostState, erc20CtorBalancePostState, erc20CtorSlots,
    erc20CtorBalanceSlots, load_ownStorage_setOwnStorage, SlotMap.load_store]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
@[simp] theorem erc20CtorPostState_message (evm : Evm fork Meter) (w : U256) :
    (erc20CtorPostState evm w).message = evm.message := rfl

theorem erc20CtorLocals_get_initialSupply (w : U256) :
    (erc20CtorLocals w).get? "initialSupply" = some (.int (Int.ofNat w.toNat)) := by
  simp [erc20CtorLocals]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_erc20Ctor_initialSupply (evm : Evm fork Meter) (w : U256) :
    evalExpr? erc20Config (erc20CtorFrame w) evm (.var "initialSupply") =
      .ok (.int (Int.ofNat w.toNat)) := by
  simp [evalExpr?, EvalResult.ofOption, erc20CtorLocals]

theorem erc20CtorAssignBalance (evm : Evm fork Meter) (w : U256) :
    assignStorageRef? erc20Config (erc20CtorFrame w) evm .storage (balanceOfRef sender)
        (.int (Int.ofNat w.toNat)) =
      .ok (erc20CtorFrame w, erc20CtorBalancePostState evm w) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout) (hbase := by simp [balanceOfRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef, sender,
        envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

theorem erc20CtorAssignTotalSupply (evm : Evm fork Meter) (w : U256) :
    assignStorageRef? erc20Config (erc20CtorFrame w) (erc20CtorBalancePostState evm w) .storage
        totalSupplyRef (.int (Int.ofNat w.toNat)) =
      .ok (erc20CtorFrame w, erc20CtorPostState evm w) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout)
    (er := { base := "totalSupply", steps := [] }) (hbase := by simp [totalSupplyRef])
    (her := by simp [evalStorageRef, evalStorageRefSteps, totalSupplyRef, bind, pure,
      EvalResult.bind])
    (hty := rfl) (hbackend := rfl) (hloc := rfl)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage _) _ _))

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExprs_erc20Ctor_event (evm : Evm fork Meter) (w : U256) :
    evalExprs? erc20Config (erc20CtorFrame w) evm
      [.cast (.intLit 0) (.elem .address), sender, .var "initialSupply"] =
      .ok [.address (ByteOrder.toBE 20 0), .address evm.message.caller,
        .int (Int.ofNat w.toNat)] := by
  simp [evalExprs?, evalExpr?, sender, envValue, EvalResult.bind, EvalResult.ofOption, bind,
    pure, castValue?]

theorem erc20SteleCtorExecReverts_nonpayable (evm : Evm fork Meter) (w : U256)
    (hwv : evm.message.value ≠ 0) :
    steleCtorExec fork erc20Config erc20Contract [.int (Int.ofNat w.toNat)] evm .reverted := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact bodyReverts_nonPayable hwv

theorem erc20SteleCtorExecSuccess (evm : Evm fork Meter) (w : U256)
    (hwv : evm.message.value = 0) (hs : evm.message.isStatic = false) :
    steleCtorExec fork erc20Config erc20Contract [.int (Int.ofNat w.toNat)] evm
      (.returned (erc20CtorFrame w) (erc20CtorPostState evm w) none) := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_erc20Ctor_initialSupply evm w)
      (erc20CtorAssignBalance evm w)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_erc20Ctor_initialSupply _ w)
      (erc20CtorAssignTotalSupply evm w)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (evalExprs_erc20Ctor_event _ w))
      ExecBlock.nil

end Stele

/-! ## Constructor refinement -/

/-- The initcode refines the Stele constructor, at every supported fork, at the meter `Nat`. -/
theorem erc20ConstructorCorrect :
    typedConstructorRefinementNat erc20Config erc20Initcode erc20Contract
      (fun _ => erc20Bytecode) := by
  intro fork hfork msg state substate g held args d hdeploy hcode _ hstatic
  rcases erc20Deployment_shape hdeploy with ⟨i, rfl, h0, hlt, rfl⟩
  have hi : i = Int.ofNat (BitVec.ofNat 256 i.toNat).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hlt; simp [EVM.twoPow] at this; omega)]
    simp [Int.toNat_of_nonneg h0]
  rw [hi]
  have hcode' : msg.code = erc20CreationBytecode ++
      (erc20Bytecode ++ wordBytes (BitVec.ofNat 256 i.toNat)) := by
    rw [hcode, erc20Initcode, ByteArray.append_assoc]
  by_cases hwv : msg.value = 0
  · rcases RDend.xi (held := held) (erc20InitcodeSuccess hfork (state := state)
        (substate := substate) _ hcode' held hwv hstatic) with hu | ⟨r, hr, herr, hout, hst⟩
    · exact .unconstrained hu
    · refine .execution (erc20SteleCtorExecSuccess _ _ hwv hstatic) (.success hr herr rfl ?_ hout)
      exact (stateEquiv_of_dropReads hst).trans
        (storeEquiv (E := erc20CtorBalancePostState (startFrame msg state substate g) _)
          (storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _)
            (erc20BalanceOfSlot (.address msg.caller)) _) 2 _)
  · rcases RDend.xi (held := held) (erc20InitcodeNonpayableRevert hfork (state := state)
        (substate := substate) _ hcode' held hwv) with hu | ⟨r, hr, herr⟩
    · exact .unconstrained hu
    · exact .execution (erc20SteleCtorExecReverts_nonpayable _ _ hwv) (.revert hr herr rfl)

end ERC20
