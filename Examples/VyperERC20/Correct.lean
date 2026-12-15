import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Examples.VyperERC20.Bytecode
import Examples.VyperERC20.Storage
import Examples.VyperERC20.TotalSupply
import Examples.VyperERC20.BalanceOf
import Examples.VyperERC20.Allowance
import Examples.VyperERC20.Approve
import Examples.VyperERC20.Transfer
import Examples.VyperERC20.TransferFromRuntime
import Examples.VyperERC20.CreationBlocks_001
import Stele.Refine
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Stepping
import Reasoning.Reach
import Reasoning.Solc
import Reasoning.Initcode
import Reasoning.Memory
import Reasoning.SteleBody
import Mathlib.Tactic.IntervalCases

variable {fork : Ethereum.Fork}


/-!
# Vyper ERC20 — correctness entrypoints

This file wires the Vyper-compiled ERC20 artifact into the same equivalence statements used by the
Solidity ERC20 example.  The source-level behavior and ABI are the existing ERC20 Stele contract;
the storage layout and bytecode are Vyper-specific.

The bytecode side chains the generated block summaries: `CreationBlocks_001` for the
constructor, `RuntimeBlocks_*` for the dispatcher and the function arms (one file per function).
-/

open Stele
open ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option linter.unusedSimpArgs false

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace VyperERC20

theorem vyperDispatchIndexWord {sel : UInt256} {m : Nat}
    (hmod : sel.toNat % 7 = m) :
    UInt256.mod sel ⟨7⟩ = UInt256.ofNat m := by
  apply u256_inj
  unfold UInt256.mod
  rw [if_neg (by decide : ¬ ((⟨7⟩ : UInt256).val == 0))]
  show sel.toNat % 7 = (UInt256.ofNat m).toNat
  rw [hmod]
  have hm7 : m < 7 := by
    rw [← hmod]
    exact Nat.mod_lt _ (by decide)
  have hmlt : m < UInt256.size := lt_trans hm7 (by decide)
  exact (ulit_toNat' m hmlt).symm

end VyperERC20

end

namespace VyperERC20

abbrev contract : ContractDecl :=
  erc20Contract

abbrev config : Config :=
  vyperERC20Config

/-! ## Constructor source side -/

def erc20CtorLocals (initialSupply : Int) : Store :=
  Std.HashMap.ofList
    (List.zip (erc20Contract.ctor.params.map Param.name) [.int initialSupply])

theorem erc20CtorLocals_get_initialSupply (initialSupply : Int) :
    (erc20CtorLocals initialSupply).get? "initialSupply" = some (.int initialSupply) := by
  unfold erc20CtorLocals
  simp [erc20Contract, constructorDecl]

theorem erc20CtorLocals_get_balanceOf (initialSupply : Int) :
    (erc20CtorLocals initialSupply).get? "balanceOf" = none := by
  unfold erc20CtorLocals
  simp [erc20Contract, constructorDecl]

theorem erc20CtorLocals_get_totalSupply (initialSupply : Int) :
    (erc20CtorLocals initialSupply).get? "totalSupply" = none := by
  unfold erc20CtorLocals
  simp [erc20Contract, constructorDecl]

def erc20CtorBalancePostState (evm : EVM.State) (initialSupply : UInt256) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner
    (erc20BalanceOfSlot (.address evm.executionEnv.source)) initialSupply

def erc20CtorPostState (evm : EVM.State) (initialSupply : UInt256) : EVM.State :=
  Stele.EVM.storageStore (erc20CtorBalancePostState evm initialSupply)
    (erc20CtorBalancePostState evm initialSupply).executionEnv.codeOwner ⟨2⟩ initialSupply

theorem erc20Deployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    config.selfDeployment vyperERC20Initcode args = some deployedInitcode →
    ∃ i : Int,
      args = [.int i]
        ∧ 0 ≤ i
        ∧ i < Int.ofNat (EVM.twoPow 256)
        ∧ deployedInitcode =
          vyperERC20Initcode ++ (EVM.Word.toBytesBE (EVM.word i.toNat)).toByteArray := by
  intro h
  cases args with
  | nil =>
      simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
        constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?, uint256, uint256Int, ERC20.uint256, ERC20.uint256Int] at h
  | cons arg rest =>
      cases rest with
      | cons arg2 rest =>
          cases arg <;>
            simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
              constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
              abiTupleHeadSize?, uint256, uint256Int, ERC20.uint256, ERC20.uint256Int,
              staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
      | nil =>
          cases arg with
          | int i =>
              by_cases hbounds : 0 ≤ i ∧ i < Int.ofNat (EVM.twoPow 256)
              · simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                  constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
                  abiTupleHeadSize?, uint256, uint256Int, ERC20.uint256, ERC20.uint256Int,
                  staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
                change (((if 0 ≤ i ∧ i < Int.ofNat (EVM.twoPow 256) then
                    some (EVM.word i.toNat) else none).bind
                    fun word => some word.toBytesBE).bind
                    fun args => some (vyperERC20Initcode ++ args.toByteArray)) =
                  some deployedInitcode at h
                split at h
                · simp at h
                  exact ⟨i, rfl, hbounds.1, hbounds.2, h.symm⟩
                · rename_i hnot
                  exact False.elim (hnot hbounds)
              · simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                  constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
                  abiTupleHeadSize?, uint256, uint256Int, ERC20.uint256, ERC20.uint256Int,
                  staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
                change (((if 0 ≤ i ∧ i < Int.ofNat (EVM.twoPow 256) then
                    some (EVM.word i.toNat) else none).bind
                    fun word => some word.toBytesBE).bind
                    fun args => some (vyperERC20Initcode ++ args.toByteArray)) =
                  some deployedInitcode at h
                split at h
                · rename_i hpos
                  exact False.elim (hbounds hpos)
                · simp at h
          | bool b =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | address a =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | array xs =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | tuple xs =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | fixedBytes n bs =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | bytes =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | struct name fields =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | unit =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
          | storageRef er ty =>
              simp [config, vyperERC20Config, genSolidityConstructorDeployment, erc20Contract,
                constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?,
                uint256, ERC20.uint256, ERC20.uint256Int, staticABIEncodedSize?,
                isDynamicABIType, encodeABIValue?, encodeABIWord?] at h

theorem erc20CtorAssignBalance (evm : EVM.State) (initialSupply : Int)
    (h0 : 0 ≤ initialSupply)
    (hlt : initialSupply < Int.ofNat (EVM.twoPow 256)) :
    assignStorageRef? config
      { contract := erc20Contract, locals := erc20CtorLocals initialSupply }
      evm .storage (balanceOfRef sender) (.int initialSupply) =
        .ok ({ contract := erc20Contract, locals := erc20CtorLocals initialSupply },
          erc20CtorBalancePostState evm (EVM.word initialSupply.toNat)) := by
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := erc20CtorLocals_get_balanceOf initialSupply)
      (her := by
        simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, balanceOfRef, sender,
          ERC20.balanceOfRef, ERC20.sender, envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind,
          pure, evalExpr?])
      (hty := by simp [storageTypeAt?, erc20Contract,
        ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
      (hloc := vyperERC20Config_storage_balanceOf (.address evm.executionEnv.source))
  have hword :
      (EVM.word initialSupply.toNat).toNat = initialSupply.toNat :=
    constructorUInt256Word_toNat initialSupply h0 hlt
  have hint : Int.ofNat (EVM.word initialSupply.toNat).toNat = initialSupply := by
    calc
      Int.ofNat (EVM.word initialSupply.toNat).toNat = Int.ofNat initialSupply.toNat := by
        rw [hword]
      _ = initialSupply := by
        exact Int.toNat_of_nonneg h0
  conv_lhs => rw [← hint]
  erw [storageLocStore_uint256]
  rfl

theorem erc20CtorAssignTotalSupply (evm : EVM.State) (initialSupply : Int)
    (h0 : 0 ≤ initialSupply)
    (hlt : initialSupply < Int.ofNat (EVM.twoPow 256)) :
    assignStorageRef? config
      { contract := erc20Contract, locals := erc20CtorLocals initialSupply }
      evm .storage totalSupplyRef (.int initialSupply) =
        .ok ({ contract := erc20Contract, locals := erc20CtorLocals initialSupply },
          Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨2⟩
            (EVM.word initialSupply.toNat)) := by
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := erc20CtorLocals_get_totalSupply initialSupply)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, totalSupplyRef, ERC20.totalSupplyRef,
          EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, erc20Contract,
        ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage])
      (hloc := vyperERC20Config_storage_totalSupply)
  have hword :
      (EVM.word initialSupply.toNat).toNat = initialSupply.toNat :=
    constructorUInt256Word_toNat initialSupply h0 hlt
  have hint : Int.ofNat (EVM.word initialSupply.toNat).toNat = initialSupply := by
    calc
      Int.ofNat (EVM.word initialSupply.toNat).toNat = Int.ofNat initialSupply.toNat := by
        rw [hword]
      _ = initialSupply := by
        exact Int.toNat_of_nonneg h0
  conv_lhs => rw [← hint]
  erw [storageLocStore_uint256]

theorem erc20SteleCtorExecReverts_nonpayable
    {σ : AccountMap}
    {g : UInt256}
    {A : Substate}
    {I : ExecutionEnv}
    (initialSupply : Int)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec fork config erc20Contract [.int initialSupply]
      σ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ (Sat256.ofUInt256 g) A I)
    (argsStore := erc20CtorLocals initialSupply)
    ?_ rfl ?_ ?_
  · rfl
  · simp [erc20CtorLocals, erc20Contract, constructorDecl]
  · exact bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (locals := erc20CtorLocals initialSupply) hwv

theorem erc20SteleCtorExecSuccess
    {σ : AccountMap}
    {g : UInt256}
    {A : Substate}
    {I : ExecutionEnv}
    (initialSupply : Int)
    (h0 : 0 ≤ initialSupply)
    (hlt : initialSupply < Int.ofNat (EVM.twoPow 256))
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec fork config erc20Contract [.int initialSupply]
      σ g A I
      (.returned
        { contract := erc20Contract, locals := erc20CtorLocals initialSupply }
        (erc20CtorPostState
          (initState σ (Sat256.ofUInt256 g) A I)
          (EVM.word initialSupply.toNat))
        none) := by
  refine steleCtorExec.intro
    (evmState := initState σ (Sat256.ofUInt256 g) A I)
    (argsStore := erc20CtorLocals initialSupply)
    ?_ rfl ?_ ?_
  · rfl
  · simp [erc20CtorLocals, erc20Contract, constructorDecl]
  · refine ExecFuncBody.execBlockOK ?_
    let frame : Frame := { contract := erc20Contract, locals := erc20CtorLocals initialSupply }
    let evm0 := initState σ (Sat256.ofUInt256 g) A I
    let evm1 := erc20CtorBalancePostState evm0 (EVM.word initialSupply.toNat)
    refine ExecBlock.consNormal (stele' := frame) (evm' := evm0)
      (ExecStmt.requireTrue (evalCallvalueEq_true (cfg := config)
        (stele := frame) (evm := evm0) (by simpa [evm0, initState] using hwv))) ?_
    refine ExecBlock.consNormal (stele' := frame) (evm' := evm1) ?_ ?_
    · exact ExecStmt.assign
        (hperm := Or.inr (by simpa [evm0, initState] using hperm))
        (value := .int initialSupply)
        (by
          show evalExpr? config frame evm0 (.var "initialSupply") = .ok (.int initialSupply)
          unfold frame
          simp only [evalExpr?, erc20CtorLocals_get_initialSupply, EvalResult.ofOption])
        (by
          unfold evm1 evm0 frame
          exact erc20CtorAssignBalance
            (initState σ (Sat256.ofUInt256 g) A I)
            initialSupply h0 hlt)
    · refine ExecBlock.consNormal ?_ ExecBlock.nil
      exact ExecStmt.assign
        (hperm := Or.inr (by simpa [evm1, evm0, erc20CtorBalancePostState, initState] using hperm))
        (value := .int initialSupply)
        (by
          show evalExpr? config frame evm1 (.var "initialSupply") = .ok (.int initialSupply)
          unfold frame
          simp only [evalExpr?, erc20CtorLocals_get_initialSupply, EvalResult.ofOption])
        (by
          unfold evm1 frame
          simpa [erc20CtorPostState, storageStore_executionEnv] using
            erc20CtorAssignTotalSupply
              (erc20CtorBalancePostState
                (initState σ (Sat256.ofUInt256 g) A I)
                (EVM.word initialSupply.toNat))
              initialSupply h0 hlt)

/-! ## Constructor bytecode side -/

theorem vyperERC20CreationBytecode_size : vyperERC20CreationBytecode.size = 107 := rfl

theorem vyperERC20Bytecode_size : vyperERC20Bytecode.size = 819 := rfl

theorem vyperERC20Initcode_size : vyperERC20Initcode.size = 926 := by
  rw [vyperERC20Initcode, ByteArray.size_append, vyperERC20CreationBytecode_size,
    vyperERC20Bytecode_size]

theorem vyperERC20Initcode_runtime_window :
    vyperERC20Initcode.extract 107 (107 + 819) = vyperERC20Bytecode := by
  unfold vyperERC20Initcode
  exact extract_append_right' vyperERC20CreationBytecode vyperERC20Bytecode 107 (107 + 819)
    vyperERC20CreationBytecode_size.symm
    (by rw [vyperERC20CreationBytecode_size, vyperERC20Bytecode_size])

def erc20CtorCode (initialSupply : UInt256) : ByteArray :=
  vyperERC20Initcode ++ (EVM.Word.toBytesBE initialSupply).toByteArray

/-- The constructor code as the generated creation summaries see it. -/
theorem erc20CtorCode_eq (initialSupply : UInt256) :
    erc20CtorCode initialSupply = vyperERC20CreationBytecode ++
      (vyperERC20Bytecode ++ (EVM.Word.toBytesBE initialSupply).toByteArray) :=
  ByteArray.append_assoc

theorem erc20CtorCode_size (initialSupply : UInt256) :
    (erc20CtorCode initialSupply).size = 958 := by
  rw [erc20CtorCode, ByteArray.size_append, vyperERC20Initcode_size,
    word_toBytesBE_toByteArray_size]

theorem erc20CtorArg_extract (initialSupply : UInt256) :
    (erc20CtorCode initialSupply).extract 926 (926 + 32) =
      (EVM.Word.toBytesBE initialSupply).toByteArray := by
  unfold erc20CtorCode
  exact extract_append_right' vyperERC20Initcode (EVM.Word.toBytesBE initialSupply).toByteArray
    926 (926 + 32)
    vyperERC20Initcode_size.symm
    (by rw [vyperERC20Initcode_size, word_toBytesBE_toByteArray_size])

/-- `codecopy(0, 926, 32)` of the constructor argument, then `mload(0)`. -/
theorem erc20CtorArg_memLoad (initialSupply : UInt256) (M : ByteArray) :
    memLoad (⟨0⟩ : UInt256) ((vyperERC20CreationBytecode ++
      (vyperERC20Bytecode ++ (EVM.Word.toBytesBE initialSupply).toByteArray)).write
        (UInt256.ofNat 926).toNat M (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) =
      initialSupply := by
  rw [← erc20CtorCode_eq, ulit_toNat' 926 (by decide), ulit_toNat' 32 (by decide)]
  have hsrc : 926 + 32 ≤ (erc20CtorCode initialSupply).size := by rw [erc20CtorCode_size]
  have hread := write0_read_back_from_gen (erc20CtorCode initialSupply) M 926 32 (by decide)
    hsrc (by decide)
  rw [erc20CtorArg_extract, word_toBytesBE_toByteArray_eq_toByteArray] at hread
  have hsz := write0_size_ge_32 (erc20CtorCode initialSupply) M 926 hsrc
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl]
  exact mloadWordValue_of_readWithPadding (off := ⟨0⟩) (show 0 < _ by omega) hread

/-- `codecopy(0, 107, 819)` of the runtime, then `return(0, 819)`. -/
theorem erc20CtorReturn_read (initialSupply : UInt256) (M : ByteArray) :
    ((vyperERC20CreationBytecode ++
      (vyperERC20Bytecode ++ (EVM.Word.toBytesBE initialSupply).toByteArray)).write
        (UInt256.ofNat 107).toNat M (UInt256.ofNat 0).toNat (UInt256.ofNat 819).toNat).readWithPadding
      (UInt256.ofNat 0).toNat (UInt256.ofNat 819).toNat = vyperERC20Bytecode := by
  rw [← erc20CtorCode_eq, ulit_toNat' 107 (by decide), ulit_toNat' 0 (by decide),
    ulit_toNat' 819 (by decide)]
  rw [write0_read_back_from_gen (erc20CtorCode initialSupply) M 107 819 (by decide)
    (by rw [erc20CtorCode_size]; omega) (by decide)]
  have hleft :
      (erc20CtorCode initialSupply).extract 107 (107 + 819) =
        vyperERC20Initcode.extract 107 (107 + 819) := by
    have h := extract_append_left vyperERC20Initcode
      (EVM.Word.toBytesBE initialSupply).toByteArray 107 (107 + 819)
      (by rw [vyperERC20Initcode_size])
    simpa [erc20CtorCode] using h
  rw [hleft, vyperERC20Initcode_runtime_window]

open vyperERC20CreationBlocks in
theorem erc20InitcodeNonpayableRevert
    {σ : AccountMap}
    {A : Substate}
    {I : ExecutionEnv}
    {g : Sat256}
    (tail : ByteArray)
    (hcode : I.code = vyperERC20Initcode ++ tail)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork (vyperERC20Initcode ++ tail) g
      (initState σ g A I) := by
  have hc : vyperERC20Initcode ++ tail =
      vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ tail) := ByteArray.append_assoc
  rw [hc] at hcode ⊢
  have rd0 :
      RD fork (vyperERC20CreationBytecode ++ (vyperERC20Bytecode ++ tail)) I g
        (initState σ g A I) ⟨0⟩ []
        ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  exact vyperERC20Creation_block_103 (by decide)
    (vyperERC20Creation_block_0_taken (by decide) hwv rd0)

open vyperERC20CreationBlocks in
theorem erc20InitcodeSuccess
    {σ : AccountMap}
    {A : Substate}
    {I : ExecutionEnv}
    {g : Sat256}
    (initialSupply : UInt256)
    (hcode : I.code = erc20CtorCode initialSupply)
    (hperm : I.perm = true)
    (hwv : I.weiValue = ⟨0⟩) :
    RDret fork (erc20CtorCode initialSupply) g
      (initState σ g A I)
      (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (erc20BalanceOfSlot (.address I.source)) initialSupply)
          ⟨2⟩ initialSupply)
      vyperERC20Bytecode := by
  rw [erc20CtorCode_eq] at hcode ⊢
  have rd0 :
      RD fork (vyperERC20CreationBytecode ++
          (vyperERC20Bytecode ++ (EVM.Word.toBytesBE initialSupply).toByteArray)) I g
        (initState σ g A I) ⟨0⟩ []
        ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20Creation_block_0_fallthrough (by decide) hwv rd0
  have r2 := vyperERC20Creation_block_5 (by decide) hperm r1
  simp only [erc20CtorArg_memLoad, erc20CtorReturn_read] at r2
  rw [keccakS _ _ _ hO, ofNat_addrWord] at r2
  exact r2

def erc20SelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩
  | 1 => ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩
  | 2 => ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩
  | 3 => ⟨#[0x70, 0xa0, 0x82, 0x31]⟩
  | 4 => ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩
  | _ => ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩

/-- Memory after the dispatcher's lookup of bucket 4, which holds no selector. -/
def selectorMissDispatchMem : ByteArray :=
  vyperERC20DispatchMem 4

theorem erc20Dispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg erc20Contract cd = none := by
  refine dispatchMsg_none_of_all_ne (contract := erc20Contract) (hfallback := rfl) (hreceive := rfl) ?_
  intro t ht
  simp [erc20Contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · have hfalse : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == cd.extract 0 4) = false := by
      by_cases hbeq : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == cd.extract 0 4) = true
      · have hs := byteArray_size_eq_of_beq hbeq
        have hleft : (⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray).size = 4 := rfl
        rw [hleft, ByteArray.size_extract] at hs
        omega
      · simpa using hbeq
    simpa [selectorOf, vyperERC20ApproveSelectorBytes] using hfalse
  · have hfalse : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = false := by
      by_cases hbeq : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = true
      · have hs := byteArray_size_eq_of_beq hbeq
        have hleft : (⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray).size = 4 := rfl
        rw [hleft, ByteArray.size_extract] at hs
        omega
      · simpa using hbeq
    simpa [selectorOf, vyperERC20TotalSupplySelectorBytes] using hfalse
  · have hfalse : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = false := by
      by_cases hbeq : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = true
      · have hs := byteArray_size_eq_of_beq hbeq
        have hleft : (⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray).size = 4 := rfl
        rw [hleft, ByteArray.size_extract] at hs
        omega
      · simpa using hbeq
    simpa [selectorOf, vyperERC20TransferFromSelectorBytes] using hfalse
  · have hfalse : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == cd.extract 0 4) = false := by
      by_cases hbeq : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == cd.extract 0 4) = true
      · have hs := byteArray_size_eq_of_beq hbeq
        have hleft : (⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray).size = 4 := rfl
        rw [hleft, ByteArray.size_extract] at hs
        omega
      · simpa using hbeq
    simpa [selectorOf, vyperERC20BalanceOfSelectorBytes] using hfalse
  · have hfalse : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == cd.extract 0 4) = false := by
      by_cases hbeq : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == cd.extract 0 4) = true
      · have hs := byteArray_size_eq_of_beq hbeq
        have hleft : (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray).size = 4 := rfl
        rw [hleft, ByteArray.size_extract] at hs
        omega
      · simpa using hbeq
    simpa [selectorOf, vyperERC20TransferSelectorBytes] using hfalse
  · have hfalse : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == cd.extract 0 4) = false := by
      by_cases hbeq : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == cd.extract 0 4) = true
      · have hs := byteArray_size_eq_of_beq hbeq
        have hleft : (⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray).size = 4 := rfl
        rw [hleft, ByteArray.size_extract] at hs
        omega
      · simpa using hbeq
    simpa [selectorOf, vyperERC20AllowanceSelectorBytes] using hfalse

theorem erc20Dispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 6 → (erc20SelBytes i == cd.extract 0 4) = false) :
    dispatchMsg erc20Contract cd = none := by
  refine dispatchMsg_none_of_all_ne (contract := erc20Contract) (hfallback := rfl) (hreceive := rfl) ?_
  intro t ht
  simp [erc20Contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [selectorOf, vyperERC20ApproveSelectorBytes] using! hnm 0 (by decide)
  · simpa [selectorOf, vyperERC20TotalSupplySelectorBytes] using! hnm 1 (by decide)
  · simpa [selectorOf, vyperERC20TransferFromSelectorBytes] using! hnm 2 (by decide)
  · simpa [selectorOf, vyperERC20BalanceOfSelectorBytes] using! hnm 3 (by decide)
  · simpa [selectorOf, vyperERC20TransferSelectorBytes] using! hnm 4 (by decide)
  · simpa [selectorOf, vyperERC20AllowanceSelectorBytes] using! hnm 5 (by decide)


abbrev vyperRuntimeSelectorWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

theorem erc20X_balanceOfReach_of_mod0 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 0) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨623⟩
      [vyperRuntimeSelectorWord I] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 0 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20X_approveReach_of_mod1 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 1) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨206⟩
      [vyperRuntimeSelectorWord I] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 1 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20X_transferFromReach_of_mod2 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 2) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [vyperRuntimeSelectorWord I] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 2 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20X_transferReach_of_mod3 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 3) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [vyperRuntimeSelectorWord I] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 3 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20X_selectorMissReach_of_mod4 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 4) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨797⟩
      [vyperRuntimeSelectorWord I] selectorMissDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 4 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20X_totalSupplyReach_of_mod5 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 5) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨769⟩
      [vyperRuntimeSelectorWord I] runtimeDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 5 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20X_allowanceReach_of_mod6 {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 6) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [vyperRuntimeSelectorWord I] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C :=
  vyperERC20Bucket 6 _ hcode hmod (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20BalanceOfSelectorMiss {σ A I} {g : Sat256}
    (hneq : vyperRuntimeSelectorWord I ≠ balanceOfSelectorWord)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨623⟩
      [vyperRuntimeSelectorWord I] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact vyperERC20Blocks.vyperERC20_block_797 (by rd_stack)
    (vyperERC20Blocks.vyperERC20_block_623_taken (by rd_stack) (u256_xor_ne_zero_of_ne hneq) r0)

theorem erc20ApproveSelectorMiss {σ A I} {g : Sat256}
    (hneq : vyperRuntimeSelectorWord I ≠ approveSelectorWord)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨206⟩
      [vyperRuntimeSelectorWord I] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact vyperERC20Blocks.vyperERC20_block_797 (by rd_stack)
    (vyperERC20Blocks.vyperERC20_block_206_taken (by rd_stack) (u256_xor_ne_zero_of_ne hneq) r0)

theorem erc20TransferFromSelectorMiss {σ A I} {g : Sat256}
    (hneq : vyperRuntimeSelectorWord I ≠ transferFromSelectorWord)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨331⟩
      [vyperRuntimeSelectorWord I] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact vyperERC20Blocks.vyperERC20_block_797 (by rd_stack)
    (vyperERC20Blocks.vyperERC20_block_331_taken (by rd_stack) (u256_xor_ne_zero_of_ne hneq) r0)

theorem erc20TransferSelectorMiss {σ A I} {g : Sat256}
    (hneq : vyperRuntimeSelectorWord I ≠ transferSelectorWord)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨24⟩
      [vyperRuntimeSelectorWord I] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact vyperERC20Blocks.vyperERC20_block_797 (by rd_stack)
    (vyperERC20Blocks.vyperERC20_block_24_taken (by rd_stack) (u256_xor_ne_zero_of_ne hneq) r0)

theorem erc20TotalSupplySelectorMiss {σ A I} {g : Sat256}
    (hneq : vyperRuntimeSelectorWord I ≠ totalSupplySelectorWord)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨769⟩
      [vyperRuntimeSelectorWord I] runtimeDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact vyperERC20Blocks.vyperERC20_block_797 (by rd_stack)
    (vyperERC20Blocks.vyperERC20_block_769_taken (by rd_stack) (u256_xor_ne_zero_of_ne hneq) r0)

theorem erc20AllowanceSelectorMiss {σ A I} {g : Sat256}
    (hneq : vyperRuntimeSelectorWord I ≠ allowanceSelectorWord)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [vyperRuntimeSelectorWord I] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact vyperERC20Blocks.vyperERC20_block_797 (by rd_stack)
    (vyperERC20Blocks.vyperERC20_block_681_taken (by rd_stack) (u256_xor_ne_zero_of_ne hneq) r0)

theorem erc20SelectorMissRuntime_mod4
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode)
    (hmod : (vyperRuntimeSelectorWord I).toNat % 7 = 4)
    (hdisp : dispatchMsg erc20Contract I.calldata = none) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, rd797⟩ := erc20X_selectorMissReach_of_mod4
    (σ := σ)     (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hmod
  exact (vyperERC20Blocks.vyperERC20_block_797 (by rd_stack) rd797)
    |>.reEquivNoDispatch hcode hdisp

theorem erc20TransferFromRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  exact erc20TransferFromBodyCore hcode hwv hsize
    (by
      have hcd : I.calldata.extract 0 4 = (⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) :=
        (byteArray_eq_of_beq hsel).symm
      refine dispatchMsg_eq_some_of_split
        (pre := [ERC20.approveTransition, ERC20.totalSupplyTransition])
        (post := [ERC20.balanceOfTransition, transferTransition, ERC20.allowanceTransition])
        rfl rfl ?_ (by rw [selectorOf, vyperERC20TransferFromSelectorBytes]; exact hsel)
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide
      · rw [selectorOf, vyperERC20TotalSupplySelectorBytes, hcd]; decide)
    hsel
    (erc20X_transferFromReach (fork := fork) (σ := σ)
      (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel)

theorem erc20NoDispatchRuntimeCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode)
    (hnm : ∀ i, i < 6 → (erc20SelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork config contract σ g A I := by
  by_cases hsz4 : 4 ≤ I.calldata.size
  · have hdisp : dispatchMsg erc20Contract I.calldata = none := erc20Dispatch_none_nomatch hnm
    set m : Nat := (vyperRuntimeSelectorWord I).toNat % 7 with hm
    have hm_lt : m < 7 := by
      rw [hm]
      exact Nat.mod_lt _ (by decide)
    interval_cases m
    · have hneq : vyperRuntimeSelectorWord I ≠ balanceOfSelectorWord := by
        exact selectorWord_ne_of_selector_false hsz4 (by decide) (hnm 3 (by decide))
      exact (erc20BalanceOfSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_balanceOfReach_of_mod0
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ approveSelectorWord := by
        exact selectorWord_ne_of_selector_false hsz4 (by decide) (hnm 0 (by decide))
      exact (erc20ApproveSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_approveReach_of_mod1
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ transferFromSelectorWord := by
        exact selectorWord_ne_of_selector_false hsz4 (by decide) (hnm 2 (by decide))
      exact (erc20TransferFromSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_transferFromReach_of_mod2
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ transferSelectorWord := by
        exact selectorWord_ne_of_selector_false hsz4 (by decide) (hnm 4 (by decide))
      exact (erc20TransferSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_transferReach_of_mod3
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · exact erc20SelectorMissRuntime_mod4 hcode hm.symm hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ totalSupplySelectorWord := by
        exact selectorWord_ne_of_selector_false hsz4 (by decide) (hnm 1 (by decide))
      exact (erc20TotalSupplySelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_totalSupplyReach_of_mod5
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ allowanceSelectorWord := by
        exact selectorWord_ne_of_selector_false hsz4 (by decide) (hnm 5 (by decide))
      exact (erc20AllowanceSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_allowanceReach_of_mod6
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
  · have hshort : I.calldata.size < 4 := by omega
    have hdisp : dispatchMsg erc20Contract I.calldata = none := erc20Dispatch_none_short hshort
    set m : Nat := (vyperRuntimeSelectorWord I).toNat % 7 with hm
    have hm_lt : m < 7 := by
      rw [hm]
      exact Nat.mod_lt _ (by decide)
    interval_cases m
    · have hneq : vyperRuntimeSelectorWord I ≠ balanceOfSelectorWord := by
        exact selectorWord_ne_of_short hshort (by decide)
      exact (erc20BalanceOfSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_balanceOfReach_of_mod0
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ approveSelectorWord := by
        exact selectorWord_ne_of_short hshort (by decide)
      exact (erc20ApproveSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_approveReach_of_mod1
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ transferFromSelectorWord := by
        exact selectorWord_ne_of_short hshort (by decide)
      exact (erc20TransferFromSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_transferFromReach_of_mod2
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ transferSelectorWord := by
        exact selectorWord_ne_of_short hshort (by decide)
      exact (erc20TransferSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_transferReach_of_mod3
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · exact erc20SelectorMissRuntime_mod4 hcode hm.symm hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ totalSupplySelectorWord := by
        exact selectorWord_ne_of_short hshort (by decide)
      exact (erc20TotalSupplySelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_totalSupplyReach_of_mod5
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp
    · have hneq : vyperRuntimeSelectorWord I ≠ allowanceSelectorWord := by
        exact selectorWord_ne_of_short hshort (by decide)
      exact (erc20AllowanceSelectorMiss
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) hneq
        (erc20X_allowanceReach_of_mod6
          (σ := σ) (A := A)
          (I := I) (g := Sat256.ofUInt256 g) hcode hm.symm)).reEquivNoDispatch hcode hdisp

theorem erc20NoDispatchRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (_hwv : I.weiValue = ⟨0⟩)
    (_hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 6 → (erc20SelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork config contract σ g A I :=
  erc20NoDispatchRuntimeCore hcode hnm

theorem erc20RuntimeNonPayableOfDispatch
    {t : TransitionDecl}
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode)
    (hd : dispatchMsg erc20Contract I.calldata = some t)
    (hbody : ∀ callargs, ExecTransitionBody fork config erc20Contract
      (initState σ (Sat256.ofUInt256 g) A I) callargs t.body .reverted)
    (hrev : RDrev fork vyperERC20Bytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I)) :
    runtimeRefinementFor fork config contract σ g A I := by
  by_cases hdec : config.externalABI.decodeCalldata? (t.params.map Param.name)
      (transitionSignature t).paramTypes I.calldata = none
  · exact hrev.reEquivDecodingFailed hcode hd hdec
  · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
    exact hrev.reEquivElim hcode fun _ _ hrevert =>
      reEquiv_execution hd hca (hbody callargs) (by rw [hrevert]; exact .revert rfl rfl)

theorem erc20ApproveNonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, r0⟩ := erc20X_approveReach (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel
  have r1 := vyperERC20Blocks.vyperERC20_block_206_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_218_taken (by rd_stack) (guard_wv hwv) r1
  exact erc20RuntimeNonPayableOfDispatch hcode (erc20Dispatch_approve hsel)
    (fun _ => bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (evm := initState σ (Sat256.ofUInt256 g) A I) hwv)
    (vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2)

theorem erc20TotalSupplyNonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsel : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, r0⟩ := erc20X_totalSupplyReach (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel
  have r1 := vyperERC20Blocks.vyperERC20_block_769_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_781_taken (by rd_stack) hwv r1
  exact erc20RuntimeNonPayableOfDispatch hcode (erc20Dispatch_totalSupply hsel)
    (fun _ => bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (evm := initState σ (Sat256.ofUInt256 g) A I) hwv)
    (vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2)

theorem erc20Dispatch_transferFrom {cd : ByteArray}
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferFromTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [ERC20.approveTransition, ERC20.totalSupplyTransition])
    (post := [ERC20.balanceOfTransition, transferTransition, ERC20.allowanceTransition])
    rfl rfl ?_ (by rw [selectorOf, vyperERC20TransferFromSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20TotalSupplySelectorBytes, hcd]; decide

theorem erc20TransferFromNonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, r0⟩ := erc20X_transferFromReach (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel
  have r1 := vyperERC20Blocks.vyperERC20_block_331_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_343_taken (by rd_stack) (guard_wv hwv) r1
  exact erc20RuntimeNonPayableOfDispatch hcode (erc20Dispatch_transferFrom hsel)
    (fun _ => bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (evm := initState σ (Sat256.ofUInt256 g) A I) hwv)
    (vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2)

theorem erc20BalanceOfNonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, r0⟩ := erc20X_balanceOfReach (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel
  have r1 := vyperERC20Blocks.vyperERC20_block_623_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_635_taken (by rd_stack) (guard_wv hwv) r1
  exact erc20RuntimeNonPayableOfDispatch hcode (erc20Dispatch_balanceOf hsel)
    (fun _ => bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (evm := initState σ (Sat256.ofUInt256 g) A I) hwv)
    (vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2)

theorem erc20TransferNonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, r0⟩ := erc20X_transferReach (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel
  have r1 := vyperERC20Blocks.vyperERC20_block_24_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_36_taken (by rd_stack) (guard_wv hwv) r1
  exact erc20RuntimeNonPayableOfDispatch hcode (erc20Dispatch_transfer hsel)
    (fun _ => bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (evm := initState σ (Sat256.ofUInt256 g) A I) hwv)
    (vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2)

theorem erc20AllowanceNonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork config contract σ g A I := by
  obtain ⟨_, _, r0⟩ := erc20X_allowanceReach (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hsel
  have r1 := vyperERC20Blocks.vyperERC20_block_681_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_693_taken (by rd_stack) (guard_wv hwv) r1
  exact erc20RuntimeNonPayableOfDispatch hcode (erc20Dispatch_allowance hsel)
    (fun _ => bodyReverts_nonPayable (cfg := config) (contract := erc20Contract)
      (evm := initState σ (Sat256.ofUInt256 g) A I) hwv)
    (vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2)

theorem erc20NonPayableRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (_hsize : I.calldata.size < UInt256.size) :
    runtimeRefinementFor fork config contract σ g A I := by
  by_cases h0 : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true
  · exact erc20ApproveNonPayableRuntime hcode hwv h0
  · by_cases h1 : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true
    · exact erc20TotalSupplyNonPayableRuntime hcode hwv h1
    · by_cases h2 : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true
      · exact erc20TransferFromNonPayableRuntime hcode hwv h2
      · by_cases h3 : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true
        · exact erc20BalanceOfNonPayableRuntime hcode hwv h3
        · by_cases h4 : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true
          · exact erc20TransferNonPayableRuntime hcode hwv h4
          · by_cases h5 : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true
            · exact erc20AllowanceNonPayableRuntime hcode hwv h5
            · exact erc20NoDispatchRuntimeCore hcode (fun i hi => by
                interval_cases i
                · simpa using! h0
                · simpa using! h1
                · simpa using! h2
                · simpa using! h3
                · simpa using! h4
                · simpa using! h5)

/-- Runtime equivalence for the Vyper 0.4.3 ERC20 runtime bytecode.

The dispatcher routing is explicit here.  The proven Vyper function-body obligations cover
`approve`, `totalSupply`, `balanceOf`, `transfer`, and `allowance`; only `transferFrom`
success remains isolated above as a bytecode obligation. -/
theorem runtimeCorrect :
    runtimeRefinement config vyperERC20Bytecode contract := by
  refine ⟨fun fork _hfork σ g A I hcode hsize => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases h0 : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true
    · exact erc20ApproveRuntimeSuccess hcode hwv hsize h0
    · by_cases h1 : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true
      · exact erc20TotalSupplyRuntime hcode hwv h1
      · by_cases h2 : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true
        · exact erc20TransferFromRuntime hcode hwv hsize h2
        · by_cases h3 : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true
          · exact erc20BalanceOfRuntimeSuccess hcode hwv hsize h3
          · by_cases h4 : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true
            · exact erc20TransferRuntimeSuccess hcode hwv hsize h4
            · by_cases h5 : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true
              · exact erc20AllowanceRuntimeSuccess hcode hwv hsize h5
              · refine erc20NoDispatchRuntime hcode hwv hsize ?_
                intro i hi
                interval_cases i
                · simpa using! h0
                · simpa using! h1
                · simpa using! h2
                · simpa using! h3
                · simpa using! h4
                · simpa using! h5
  · exact erc20NonPayableRuntime hcode hwv hsize

/-- Constructor equivalence for the Vyper 0.4.3 ERC20 deployment bytecode. -/
theorem constructorCorrect :
    typedConstructorRefinement config vyperERC20Initcode contract (fun _ => vyperERC20Bytecode) := by
  intro fork _hfork σ g A I
      args deployedInitcode hdeploy hcode hcalldata hperm
  rcases erc20Deployment_shape hdeploy with ⟨initialSupply, hargs, h0, hlt, hdeployed⟩
  subst args
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hcodeCtor : I.code = erc20CtorCode (EVM.word initialSupply.toNat) := by
      rw [hcode, hdeployed]
      unfold erc20CtorCode
      rfl
    have hrd := erc20InitcodeSuccess (fork := fork)
      (σ := σ) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) (EVM.word initialSupply.toNat) hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using! hOOG))
    · have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using! hX)
      have hσ' : s.accountMap =
          sstoreAccountMap I.codeOwner
            (sstoreAccountMap I.codeOwner σ (erc20BalanceOfSlot (.address I.source))
              (EVM.word initialSupply.toNat))
            ⟨2⟩ (EVM.word initialSupply.toNat) :=
        hacc
      rw [hσ'] at hsuccess
      refine typedConstructorRefinementFor.execution hsuccess
        (erc20SteleCtorExecSuccess (fork := fork) (hperm := by assumption)
          (σ := σ) (g := g) (A := A) (I := I)
          initialSupply h0 hlt hwv) ?_
      refine ctorResultEquiv.success rfl rfl ?_ rfl
      simp [erc20CtorPostState, erc20CtorBalancePostState, storageStore_accountMap,
        storageStore_executionEnv, initState]
  · let tail := (EVM.Word.toBytesBE (EVM.word initialSupply.toNat)).toByteArray
    have hcodeTail : I.code = vyperERC20Initcode ++ tail := by
      rw [hcode, hdeployed]
    have hrd := erc20InitcodeNonpayableRevert (fork := fork)
      (σ := σ) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) tail hcodeTail hwv
    rcases hrd.xiResult hcodeTail with hOOG | ⟨g', o, hrev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using! hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using! hrev)
        (erc20SteleCtorExecReverts_nonpayable
          (σ := σ) (g := g) (A := A) (I := I)
          initialSupply hwv) ?_
      exact ctorResultEquiv.revert rfl rfl

/-- Full Vyper ERC20 equivalence, combining constructor and runtime obligations. -/
theorem contractCorrect :
    contractRefinement config vyperERC20Initcode contract :=
  contractRefinement.of_constant constructorCorrect runtimeCorrect

end VyperERC20
