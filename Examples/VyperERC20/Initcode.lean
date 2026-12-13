import Examples.VyperERC20.Spec
import Examples.VyperERC20.Bytecode
import Examples.VyperERC20.CreationBytecode
import Examples.VyperERC20.InitcodeBlocks
import Examples.VyperERC20.Common
import Examples.ERC20.Lemmas
import Reasoning.ABI
import Reasoning.Constructor
import Reasoning.Memory
import Reasoning.Storage
import Reasoning.SteleBody
import Reasoning.Vyper
import Reasoning.VyperImmutables

/-! # Vyper ERC20 — the constructor

The creation code is the 107-byte constructor prefix of
`vyper --no-bytecode-metadata -f bytecode ERC20.vy` (`creation.hex`, listed in
`CreationBytecode.lean`), followed by the deployed runtime and the ABI-encoded `initialSupply`:

```
CALLVALUE PUSH2 0x0067 JUMPI                                   ; non-payable guard (→ 103)
PUSH1 0x20 PUSH2 0x039e PUSH0 CODECOPY PUSH0 MLOAD             ; initialSupply (offset 926)
PUSH0 CALLER PUSH1 0x20 MSTORE PUSH0 MSTORE PUSH1 0x40 PUSH0 KECCAK256 SSTORE  ; balanceOf[caller]
PUSH1 0x20 PUSH2 0x039e PUSH0 CODECOPY PUSH0 MLOAD PUSH1 0x02 SSTORE           ; totalSupply
CALLER PUSH0 PUSH32 <Transfer> PUSH1 0x20 PUSH2 0x039e PUSH1 0x40 CODECOPY PUSH1 0x20 PUSH1 0x40 LOG3
PUSH2 0x0333 PUSH2 0x006b PUSH2 0x0000 CODECOPY PUSH2 0x0333 PUSH2 0x0000 RETURN  ; the runtime
JUMPDEST PUSH0 DUP1 REVERT
```

Its runs are the generated summaries of `InitcodeBlocks.lean` (over `vyperERC20CreationBytecode ++
tail`, here `tail = vyperERC20Bytecode ++ wordBytes initialSupply`).  The `Transfer` event the
bytecode logs has no counterpart in the Stele constructor (logs are not compared). -/

/-- The initcode: the constructor prefix, then the deployed runtime (root namespace, like
    `vyperERC20Bytecode`). -/
def vyperERC20Initcode : ByteArray := vyperERC20CreationBytecode ++ vyperERC20Bytecode

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Reasoning.VyperImmutables (holds_append_right holds_copy copy_eq_writeWord)
open EthLib.Execution.Evm.Logic (Holds holds_self)
open EthLib.Execution.State (TransactionState)
open Examples.VyperERC20.InitcodeBlocks

variable {fork : Fork}

theorem vyperERC20CreationBytecode_size : vyperERC20CreationBytecode.size = 107 := by
  decide +kernel

theorem vyperERC20Bytecode_size : vyperERC20Bytecode.size = 819 := by decide +kernel

theorem vyperERC20Initcode_size : vyperERC20Initcode.size = 926 := by
  rw [vyperERC20Initcode, ByteArray.size_append, vyperERC20CreationBytecode_size,
    vyperERC20Bytecode_size]

/-! ## Deployment -/

/-- Deployment accepts exactly one in-range integer, appended as its 32-byte word. -/
theorem vyperERC20Deployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    vyperERC20Config.selfDeployment vyperERC20Initcode args = some deployedInitcode →
    ∃ i : Int,
      args = [.int i]
        ∧ 0 ≤ i
        ∧ i < ((EVM.twoPow 256 : Nat) : Int)
        ∧ deployedInitcode = vyperERC20Initcode ++ wordBytes (BitVec.ofNat 256 i.toNat) := by
  intro h
  rcases args with _ | ⟨v, _ | ⟨v2, rest⟩⟩
  · simp [vyperERC20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
      encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, ERC20.uint256,
      ERC20.uint256Int] at h
  · cases v with
    | int i =>
        by_cases hb : 0 ≤ i ∧ i < ((EVM.twoPow 256 : Nat) : Int)
        · refine ⟨i, rfl, hb.1, hb.2, ?_⟩
          simp [vyperERC20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, ERC20.uint256,
            ERC20.uint256Int, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
            encodeABIWord?] at h
          rw [ite_eq_left hb] at h
          simp only [Option.bind_some, Option.some.injEq] at h
          rw [← h, toByteArray_eq_toBytesBE]
        · simp [vyperERC20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, ERC20.uint256,
            ERC20.uint256Int, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
            encodeABIWord?] at h
          rw [ite_eq_right hb] at h
          simp at h
    | _ =>
        simp [vyperERC20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
          encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, ERC20.uint256,
          ERC20.uint256Int, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
          encodeABIWord?] at h
  · cases v <;>
      simp [vyperERC20Config, genSolidityConstructorDeployment, erc20Contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, ERC20.uint256,
        ERC20.uint256Int, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
        encodeABIWord?] at h

/-! ## The initcode runs -/

/-- The runtime sits in the deployed initcode at offset 107. -/
theorem vyperERC20Ctor_holdsRuntime (w : U256) :
    Holds (vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ wordBytes w)) (107 + 0)
      vyperERC20Bytecode := by
  have h := holds_append_right (a := vyperERC20CreationBytecode) (off := 0)
    (holds_append_left (b := wordBytes w) (holds_self vyperERC20Bytecode))
  rwa [vyperERC20CreationBytecode_size] at h

/-- The constructor argument sits right after the runtime, at offset 926. -/
theorem vyperERC20Ctor_holdsArg (w : U256) :
    Holds (vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ wordBytes w)) 926 (wordBytes w) := by
  have h := holds_append_right (a := vyperERC20CreationBytecode)
    (holds_append_right (a := vyperERC20Bytecode) (off := 0) (holds_self (wordBytes w)))
  rwa [vyperERC20CreationBytecode_size, vyperERC20Bytecode_size] at h

/-- Non-zero call value: the guard jumps to the revert at 103. -/
theorem vyperERC20InitcodeNonpayableRevert (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat} (tail : ByteArray)
    (hcode : msg.code = vyperERC20CreationBytecode ++ tail) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  vyperERC20Init_block_103 hF (by rd_ov) (vyperERC20Init_block_0_taken hF (by rd_ov) hwv
    (RD.initState (state := state) (substate := substate) hcode hg))

/-- Zero call value: the two `SSTORE`s, the event, then the runtime is returned. -/
theorem vyperERC20InitcodeSuccess (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat} (w : U256)
    (hcode : msg.code = vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ wordBytes w))
    (hg : g ≤ msg.gas) (hwv : msg.value = 0) (hstatic : msg.isStatic = false) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller))) w)
        msg.currentTarget (U256.toBeBytes (2 : U256)) w)
      vyperERC20Bytecode := by
  -- the three `CODECOPY`s of the argument are `MSTORE`s of it
  have harg := vyperERC20Ctor_holdsArg w
  have hcopy0 : memoryWrite (grow .empty [((0 : U256), (32 : U256))]) 0
      ⟨(bufferRead (vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ wordBytes w)) 926
        32).toArray⟩ = writeWord .empty (0 : U256) w :=
    copy_eq_writeWord harg
  have m0 : (writeWord .empty (0 : U256) w).size % 32 = 0 := size_writeWord_mod rfl _ _
  have m2 : (writeWord (writeWord (writeWord .empty (0 : U256) w) (32 : U256) msg.caller.toU256)
      (0 : U256) (0 : U256)).size % 32 = 0 := by mem_mod
  have hcopy1 : memoryWrite (grow (writeWord (writeWord (writeWord .empty (0 : U256) w) (32 : U256)
      msg.caller.toU256) (0 : U256) (0 : U256)) [((0 : U256), (32 : U256))]) 0
      ⟨(bufferRead (vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ wordBytes w)) 926
        32).toArray⟩ =
      writeWord (writeWord (writeWord (writeWord .empty (0 : U256) w) (32 : U256)
        msg.caller.toU256) (0 : U256) (0 : U256)) (0 : U256) w :=
    copy_eq_writeWord harg
  have m3 : (writeWord (writeWord (writeWord (writeWord .empty (0 : U256) w) (32 : U256)
      msg.caller.toU256) (0 : U256) (0 : U256)) (0 : U256) w).size % 32 = 0 := by mem_mod
  have hcopy2 : memoryWrite (grow (writeWord (writeWord (writeWord (writeWord .empty (0 : U256) w)
      (32 : U256) msg.caller.toU256) (0 : U256) (0 : U256)) (0 : U256) w)
      [((64 : U256), (32 : U256))]) 64
      ⟨(bufferRead (vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ wordBytes w)) 926
        32).toArray⟩ =
      writeWord (writeWord (writeWord (writeWord (writeWord .empty (0 : U256) w) (32 : U256)
        msg.caller.toU256) (0 : U256) (0 : U256)) (0 : U256) w) (64 : U256) w :=
    copy_eq_writeWord harg
  have h5 := vyperERC20Init_block_0_fallthrough hF (by rd_ov) hwv
    (RD.initState (state := state) (substate := substate) hcode hg)
  exact vyperERC20Init_block_5 hF (by rd_ov) (out := vyperERC20Bytecode)
    (by rw [hcopy0]; exact holds_writeWord rfl 0 w)
    (by rw [hcopy0]; exact holds_writeWord_slot_key m0) (by simp) hstatic
    (by rw [hcopy0, hcopy1]; exact holds_writeWord m2 0 w)
    (by
      rw [hcopy0, hcopy1, hcopy2]
      exact holds_copy (a := 0) (len := 819) (off := 0)
        (size_grow_mod (size_writeWord_mod m3 _ _) _) (by decide)
        (vyperERC20Ctor_holdsRuntime w) (by rw [vyperERC20Bytecode_size]; decide))
    vyperERC20Bytecode_size h5

/-! ## The Stele constructor -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The constructor's locals. -/
abbrev vyperERC20CtorLocals (w : U256) : Store :=
  Std.HashMap.ofList [("initialSupply", .int (Int.ofNat w.toNat))]

abbrev vyperERC20CtorFrame (w : U256) : Frame :=
  { contract := erc20Contract, locals := vyperERC20CtorLocals w, immutables := ∅ }

/-- After `balanceOf[msg.sender] = initialSupply`. -/
abbrev vyperERC20CtorBalancePostState (evm : Evm fork Meter) (w : U256) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (erc20BalanceOfSlot (.address evm.message.caller)) w)

/-- After `totalSupply = initialSupply`. -/
abbrev vyperERC20CtorPostState (evm : Evm fork Meter) (w : U256) : Evm fork Meter :=
  setOwnStorage (vyperERC20CtorBalancePostState evm w)
    ((ownStorage (vyperERC20CtorBalancePostState evm w)).store 2 w)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_vyperERC20Ctor_initialSupply (evm : Evm fork Meter) (w : U256) :
    evalExpr? vyperERC20Config (vyperERC20CtorFrame w) evm (.var "initialSupply") =
      .ok (.int (Int.ofNat w.toNat)) := by
  simp [evalExpr?, EvalResult.ofOption, vyperERC20CtorLocals]

theorem vyperERC20CtorAssignBalance (evm : Evm fork Meter) (w : U256) :
    assignStorageRef? vyperERC20Config (vyperERC20CtorFrame w) evm .storage (balanceOfRef sender)
        (.int (Int.ofNat w.toNat)) =
      .ok (vyperERC20CtorFrame w, vyperERC20CtorBalancePostState evm w) :=
  assign_balanceOf rfl (by simp [vyperERC20CtorLocals]) (evalExpr_sender evm) w

theorem vyperERC20CtorAssignTotalSupply (evm : Evm fork Meter) (w : U256) :
    assignStorageRef? vyperERC20Config (vyperERC20CtorFrame w)
        (vyperERC20CtorBalancePostState evm w) .storage totalSupplyRef (.int (Int.ofNat w.toNat)) =
      .ok (vyperERC20CtorFrame w, vyperERC20CtorPostState evm w) :=
  assignStorageRef_storage_vyper_scalar (layout := erc20StorageLayout)
    (er := { base := "totalSupply", steps := [] })
    (by simp [vyperERC20CtorLocals, totalSupplyRef, ERC20.totalSupplyRef])
    (by simp [evalStorageRef, evalStorageRefSteps, ERC20.totalSupplyRef, bind, pure,
      EvalResult.bind])
    rfl rfl rfl erc20StorageLayout_totalSupply (Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage _) _ _))

theorem vyperERC20SteleCtorExecReverts_nonpayable (evm : Evm fork Meter) (w : U256)
    (hwv : evm.message.value ≠ 0) :
    steleCtorExec fork vyperERC20Config erc20Contract [.int (Int.ofNat w.toNat)] evm .reverted := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact bodyReverts_nonPayable hwv

theorem vyperERC20SteleCtorExecSuccess (evm : Evm fork Meter) (w : U256)
    (hwv : evm.message.value = 0) (hs : evm.message.isStatic = false) :
    steleCtorExec fork vyperERC20Config erc20Contract [.int (Int.ofNat w.toNat)] evm
      (.returned (vyperERC20CtorFrame w) (vyperERC20CtorPostState evm w) none) := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_vyperERC20Ctor_initialSupply evm w) (vyperERC20CtorAssignBalance evm w)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_vyperERC20Ctor_initialSupply _ w) (vyperERC20CtorAssignTotalSupply evm w))
      ExecBlock.nil

end Stele

/-! ## Constructor refinement -/

/-- The initcode refines the Stele constructor, at every supported fork, at the meter `Nat`. -/
theorem vyperERC20ConstructorCorrect :
    typedConstructorRefinementNat vyperERC20Config vyperERC20Initcode erc20Contract
      (fun _ => vyperERC20Bytecode) := by
  intro fork hfork msg state substate g held args d hdeploy hcode _ hstatic
  rcases vyperERC20Deployment_shape hdeploy with ⟨i, rfl, h0, hlt, rfl⟩
  have hi : i = Int.ofNat (BitVec.ofNat 256 i.toNat).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hlt; simp [EVM.twoPow] at this; omega)]
    simp [Int.toNat_of_nonneg h0]
  rw [hi]
  have hcode' : msg.code = vyperERC20CreationBytecode ++
      (vyperERC20Bytecode ++ wordBytes (BitVec.ofNat 256 i.toNat)) := by
    rw [hcode, vyperERC20Initcode, ByteArray.append_assoc]
  by_cases hwv : msg.value = 0
  · rcases RDend.xi (held := held) (vyperERC20InitcodeSuccess hfork (state := state)
        (substate := substate) _ hcode' held hwv hstatic) with hu | ⟨r, hr, herr, hout, hst⟩
    · exact .unconstrained hu
    · refine .execution (vyperERC20SteleCtorExecSuccess _ _ hwv hstatic)
        (.success hr herr rfl ?_ hout)
      exact (stateEquiv_of_dropReads hst).trans
        (storeEquiv (E := vyperERC20CtorBalancePostState (startFrame msg state substate g) _)
          (storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _)
            (erc20BalanceOfSlot (.address msg.caller)) _) 2 _)
  · rcases RDend.xi (held := held) (vyperERC20InitcodeNonpayableRevert hfork (state := state)
        (substate := substate) _ hcode' held hwv) with hu | ⟨r, hr, herr⟩
    · exact .unconstrained hu
    · exact .execution (vyperERC20SteleCtorExecReverts_nonpayable _ _ hwv) (.revert hr herr rfl)

end VyperERC20
