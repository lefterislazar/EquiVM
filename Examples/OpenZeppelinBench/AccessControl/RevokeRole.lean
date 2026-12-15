import Reasoning.WordArithmetic
import Reasoning.Memory
import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `revokeRole(bytes32,address)` proof

The external wrapper is at pc 280; `onlyRole` and the `_revokeRole` routine (pc 683) are the
shared `Common` routines `acCheckRolePass`/`acCheckRoleRevert` and `acRevoke*`.
-/

abbrev revokeRoleRoleWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev revokeRoleAccountWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev revokeRoleRoleValue (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)

abbrev revokeRoleAccountValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (revokeRoleAccountWord I).toNat)

abbrev revokeRoleStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "role" (revokeRoleRoleValue I)).insert "account"
    (revokeRoleAccountValue I)

def revokeRoleRoleKey (I : ExecutionEnv) : KeyValue :=
  .fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)

def revokeRoleAccountKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (revokeRoleAccountWord I).toNat)

def revokeRoleAdminSlot (I : ExecutionEnv) : UInt256 :=
  roleAdminSlot (revokeRoleRoleKey I)

def revokeRoleAdminWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminSlot I)

def revokeRoleAdminValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width (EVM.Word.toBytesBE (revokeRoleAdminWord evm I))

def revokeRoleAdminKey (evm : EVM.State) (I : ExecutionEnv) : KeyValue :=
  .fixedBytes bytes32Width (EVM.Word.toBytesBE (revokeRoleAdminWord evm I))

def revokeRoleSenderKey (evm : EVM.State) : KeyValue :=
  .address evm.executionEnv.source

def revokeRoleStoreWithAdmin (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (revokeRoleStore I).insert "adminRole" (revokeRoleAdminValue evm I)

def revokeRoleAdminHasRoleSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (revokeRoleAdminKey evm I) (revokeRoleSenderKey evm)

def revokeRoleTargetSlot (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (revokeRoleRoleKey I) (revokeRoleAccountKey I)

def revokeRoleClearLowByteWord (w : UInt256) : UInt256 :=
  UInt256.land w (UInt256.lnot ⟨255⟩)

def revokeRolePostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)
    (revokeRoleClearLowByteWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)))

def revokeRoleAdminEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles", steps := [.mindex (revokeRoleRoleKey I), .field "adminRole"] }

def revokeRoleAdminHasRoleEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles",
    steps := [.mindex (revokeRoleAdminKey evm I), .field "hasRole",
      .mindex (revokeRoleSenderKey evm)] }

def revokeRoleTargetEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles",
    steps := [.mindex (revokeRoleRoleKey I), .field "hasRole",
      .mindex (revokeRoleAccountKey I)] }

theorem revokeRoleStore_role (I : ExecutionEnv) :
    (revokeRoleStore I).get? "role" = some (revokeRoleRoleValue I) := by
  rw [revokeRoleStore, store_get_ne _ _ (by decide), store_get_self]

theorem revokeRoleStore_account (I : ExecutionEnv) :
    (revokeRoleStore I).get? "account" = some (revokeRoleAccountValue I) := by
  rw [revokeRoleStore, store_get_self]

theorem revokeRoleStore_roles (I : ExecutionEnv) :
    (revokeRoleStore I).get? "_roles" = none := by
  rw [revokeRoleStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  exact Std.HashMap.getElem?_empty

theorem revokeRoleStoreWithAdmin_role (evm : EVM.State) (I : ExecutionEnv) :
    (revokeRoleStoreWithAdmin evm I).get? "role" = some (revokeRoleRoleValue I) := by
  rw [revokeRoleStoreWithAdmin, store_get_ne _ _ (by decide), revokeRoleStore_role]

theorem revokeRoleStoreWithAdmin_account (evm : EVM.State) (I : ExecutionEnv) :
    (revokeRoleStoreWithAdmin evm I).get? "account" = some (revokeRoleAccountValue I) := by
  rw [revokeRoleStoreWithAdmin, store_get_ne _ _ (by decide), revokeRoleStore_account]

theorem revokeRoleStoreWithAdmin_adminRole (evm : EVM.State) (I : ExecutionEnv) :
    (revokeRoleStoreWithAdmin evm I).get? "adminRole" =
      some (revokeRoleAdminValue evm I) := by
  rw [revokeRoleStoreWithAdmin, store_get_self]

theorem revokeRoleStoreWithAdmin_roles (evm : EVM.State) (I : ExecutionEnv) :
    (revokeRoleStoreWithAdmin evm I).get? "_roles" = none := by
  rw [revokeRoleStoreWithAdmin, store_get_ne _ _ (by decide), revokeRoleStore_roles]

theorem evalExpr_revokeRole_role (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := revokeRoleStore I } evm
      (.var "role") = .ok (revokeRoleRoleValue I) := by
  rw [evalExpr?, revokeRoleStore_role]
  rfl

theorem evalExpr_revokeRole_account (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.var "account") = .ok (revokeRoleAccountValue I) := by
  rw [evalExpr?, revokeRoleStoreWithAdmin_account]
  rfl

theorem evalExpr_revokeRole_role_withAdmin (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.var "role") = .ok (revokeRoleRoleValue I) := by
  rw [evalExpr?, revokeRoleStoreWithAdmin_role]
  rfl

theorem evalExpr_revokeRole_adminRole (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.var "adminRole") = .ok (revokeRoleAdminValue evm I) := by
  rw [evalExpr?, revokeRoleStoreWithAdmin_adminRole]
  rfl

theorem evalStorageRef_revokeRole_admin (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalStorageRef config { contract := contract, locals := revokeRoleStore I } evm
      (roleAdminRef (.var "role")) = .ok (revokeRoleAdminEvaledRef I) := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleAdminRef,
    evalExpr_revokeRole_role, revokeRoleAdminEvaledRef, revokeRoleRoleValue, revokeRoleRoleKey,
    show bytes32Width = abiBytes32Width from rfl,
    valueToKey_bytes32_of_length hlen, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem evalExpr_revokeRole_admin (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalExpr? config { contract := contract, locals := revokeRoleStore I } evm
      (.storage (roleAdminRef (.var "role"))) = .ok (revokeRoleAdminValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bytes bytes32Width)
    (loc := bytes32Loc (revokeRoleAdminSlot I))
    (hbase := revokeRoleStore_roles I)
    (her := evalStorageRef_revokeRole_admin evm I hsz68)
    (hty := by
      simp [storageTypeAt?, revokeRoleAdminEvaledRef, contract, storageDecls, roleDataSt,
        bytes32St, storageTypeStep?])
    (hloc := by
      rfl)]
  rw [accessControlStorageLocLoad_bytes32]
  simp [revokeRoleAdminValue, revokeRoleAdminWord, bytes32Width]

theorem evalStorageRef_revokeRole_adminHasRole (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (roleHasRoleRef (.var "adminRole") sender) =
        .ok (revokeRoleAdminHasRoleEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleHasRoleRef, sender,
    envValue, evalExpr_revokeRole_adminRole, revokeRoleAdminHasRoleEvaledRef,
    revokeRoleAdminValue, revokeRoleAdminKey, revokeRoleSenderKey,
    show bytes32Width = abiBytes32Width from rfl,
    valueToKey_bytes32_toBytesBE, valueToKey_address,
    EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalExpr_revokeRole_adminHasRole_true (evm : EVM.State) (I : ExecutionEnv)
    (hnz : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "adminRole") sender)) = .ok (.bool true) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (revokeRoleAdminHasRoleSlot evm I))
    (hbase := revokeRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_revokeRole_adminHasRole evm I)
    (hty := by
      simp [storageTypeAt?, revokeRoleAdminHasRoleEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_true evm _ hnz]

theorem evalExpr_revokeRole_adminHasRole_false (evm : EVM.State) (I : ExecutionEnv)
    (hzero : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminHasRoleSlot evm I))
        ⟨255⟩ = ⟨0⟩) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "adminRole") sender)) = .ok (.bool false) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (revokeRoleAdminHasRoleSlot evm I))
    (hbase := revokeRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_revokeRole_adminHasRole evm I)
    (hty := by
      simp [storageTypeAt?, revokeRoleAdminHasRoleEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_false evm _ hzero]

theorem evalStorageRef_revokeRole_target (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalStorageRef config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (roleHasRoleRef (.var "role") (.var "account")) =
        .ok (revokeRoleTargetEvaledRef I) := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleHasRoleRef,
    evalExpr_revokeRole_role_withAdmin, evalExpr_revokeRole_account, revokeRoleTargetEvaledRef,
    revokeRoleRoleValue, revokeRoleRoleKey, revokeRoleAccountValue, revokeRoleAccountKey,
    show bytes32Width = abiBytes32Width from rfl,
    valueToKey_bytes32_of_length hlen, valueToKey_address,
    EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem evalExpr_revokeRole_target_true (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hnz : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "account"))) = .ok (.bool true) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (revokeRoleTargetSlot I))
    (hbase := revokeRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_revokeRole_target evm I hsz68)
    (hty := by
      simp [storageTypeAt?, revokeRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_true evm _ hnz]

theorem evalExpr_revokeRole_target_false (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hzero : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "account"))) = .ok (.bool false) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (revokeRoleTargetSlot I))
    (hbase := revokeRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_revokeRole_target evm I hsz68)
    (hty := by
      simp [storageTypeAt?, revokeRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_false evm _ hzero]

theorem revokeRoleAssignTarget (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    assignStorageRef? config { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm
      .storage (roleHasRoleRef (.var "role") (.var "account")) (.bool false) =
        .ok ({ contract := contract, locals := revokeRoleStoreWithAdmin evm I },
          revokeRolePostState evm I) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (er := revokeRoleTargetEvaledRef I) (ty := boolSt)
      (loc := boolLoc (revokeRoleTargetSlot I))
      (value := .bool false)
      (evm' := revokeRolePostState evm I)
      (hbase := revokeRoleStoreWithAdmin_roles evm I)
      (her := evalStorageRef_revokeRole_target evm I hsz68)
      (hty := by
        simp [storageTypeAt?, revokeRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
          boolSt, storageTypeStep?])
      (hloc := by
        simpa [config, revokeRoleTargetEvaledRef, revokeRoleTargetSlot] using
          storageLayout_hasRole (revokeRoleRoleKey I) (revokeRoleAccountKey I))
      (hleaf := Or.inl ⟨_, rfl⟩)
      (hstore := by
        simpa [boolLoc, boolOffset0Loc, revokeRoleClearLowByteWord] using!
          storageLocStore_bool_false_offset0 evm (revokeRoleTargetSlot I))

theorem accessControlRevokeRoleBodyReturns_write (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (revokeRoleStore I) revokeRoleTransition.body
      (.returned { contract := contract, locals := revokeRoleStoreWithAdmin evm I }
        (revokeRolePostState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_revokeRole_admin evm I hsz68)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_revokeRole_adminHasRole_true evm I hadmin)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteTrue (result := .ok
      ({ contract := contract, locals := revokeRoleStoreWithAdmin evm I } : Frame)
      (revokeRolePostState evm I))
      (evalExpr_revokeRole_target_true evm I hsz68 htarget) ?_) ?_
  · refine ExecBlock.consNormal
      (ExecStmt.assign
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        (by simp [evalExpr?, pure]) (revokeRoleAssignTarget evm I hsz68)) ?_
    exact ExecBlock.nil
  exact ExecBlock.nil

/-- Static mode: the body halts at the role write inside the `if`. -/
theorem accessControlRevokeRoleBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (revokeRoleStore I) revokeRoleTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_revokeRole_admin evm I hsz68)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_revokeRole_adminHasRole_true evm I hadmin)) ?_
  refine ExecBlock.consStatic
    (ExecStmt.iteTrue (evalExpr_revokeRole_target_true evm I hsz68 htarget) ?_)
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (revokeRoleAssignTarget evm I hsz68) hperm)

theorem accessControlRevokeRoleBodyReturns_noop (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩) :
    ExecTransitionBody fork config contract evm (revokeRoleStore I) revokeRoleTransition.body
      (.returned { contract := contract, locals := revokeRoleStoreWithAdmin evm I } evm none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_revokeRole_admin evm I hsz68)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_revokeRole_adminHasRole_true evm I hadmin)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse (result := .ok
      ({ contract := contract, locals := revokeRoleStoreWithAdmin evm I } : Frame) evm)
      (evalExpr_revokeRole_target_false evm I hsz68 htarget) ?_) ?_
  · exact ExecBlock.nil
  exact ExecBlock.nil

theorem accessControlRevokeRoleBodyReverts_admin (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (revokeRoleAdminHasRoleSlot evm I))
        ⟨255⟩ = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (revokeRoleStore I) revokeRoleTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_revokeRole_admin evm I hsz68)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_revokeRole_adminHasRole_false evm I hadmin))

theorem revokeRoleSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xd5, 0x47, 0x74, 0x1f]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xd5, 0x47, 0x74, 0x1f]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_revokeRole {cd : ByteArray}
    (hsel : ((⟨#[0xd5, 0x47, 0x74, 0x1f]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some revokeRoleTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xd5, 0x47, 0x74, 0x1f]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [defaultAdminRoleTransition, getRoleAdminTransition, grantRoleTransition,
      hasRoleTransition, renounceRoleTransition])
    (post := [supportsInterfaceTransition]) rfl rfl ?_
    (by rw [selectorOf, revokeRoleSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, defaultAdminRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, getRoleAdminSelectorBytes, hcd]; decide
  · rw [selectorOf, grantRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, hasRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, renounceRoleSelectorBytes, hcd]; decide

theorem accessControlDecode_revokeRole_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus) :
    decodeCalldata (revokeRoleTransition.params.map Param.name)
      (transitionSignature revokeRoleTransition).paramTypes I.calldata = some (revokeRoleStore I) := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = some (revokeRoleStore I)
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, revokeRoleStore,
    revokeRoleRoleValue, revokeRoleAccountValue, revokeRoleAccountWord]
    using decodeCalldata_bytes32_address_ok (cd := I.calldata) (x := "role")
      (y := "account") hsz68 hbig hcanonAccount

theorem accessControlDecode_revokeRole_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (revokeRoleTransition.params.map Param.name)
      (transitionSignature revokeRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_short (cd := I.calldata) (x := "role")
      (y := "account") hsz4 hshort

theorem accessControlDecode_revokeRole_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (revokeRoleTransition.params.map Param.name)
      (transitionSignature revokeRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_huge (cd := I.calldata) (x := "role")
      (y := "account") hbig

theorem accessControlDecode_revokeRole_none_noncanon_account {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncAccount : ¬ (revokeRoleAccountWord I).toNat < EVM.addressModulus) :
    decodeCalldata (revokeRoleTransition.params.map Param.name)
      (transitionSignature revokeRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, revokeRoleAccountWord]
    using decodeCalldata_bytes32_address_none_noncanon (cd := I.calldata) (x := "role")
      (y := "account") hsz68 hbig hncAccount

/-! ## EVM traces over the block summaries -/

def revokeRoleStorageWordAt (σ : AccountMap) (owner : AccountAddress) (slot : UInt256) : UInt256 :=
  σ.get? owner |>.option ⟨0⟩ (fun acc => acc.storage.getD slot ⟨0⟩)

def revokeRoleAdminStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  revokeRoleStorageWordAt σ I.codeOwner (revokeRoleAdminSlot I)

def revokeRoleAdminHasRoleSlotFromWord (adminWord : UInt256) (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (.fixedBytes bytes32Width (EVM.Word.toBytesBE adminWord)) (.address I.source)

def revokeRoleAdminHasRoleStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  revokeRoleStorageWordAt σ I.codeOwner
    (revokeRoleAdminHasRoleSlotFromWord (revokeRoleAdminStorageWord σ I) I)

def revokeRoleTargetStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  revokeRoleStorageWordAt σ I.codeOwner (revokeRoleTargetSlot I)

def revokeRolePostMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (revokeRoleTargetSlot I)
    (revokeRoleClearLowByteWord (revokeRoleTargetStorageWord σ I))

theorem revokeRoleRoleKeyValueToWord {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size) :
    keyValueToWord (revokeRoleRoleKey I) = revokeRoleRoleWord I := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [revokeRoleRoleKey, keyValueToWord, bytes32Width, hlen]
  unfold revokeRoleRoleWord calldataWord
  rw [uInt256OfByteArray_eq]
  apply congrArg UInt256.ofNat
  unfold fromByteArrayBigEndian
  rw [byteArray_toList_eq (I.calldata.readBytes 4 32),
    readBytes_at_toList I.calldata 4 (by omega) (by decide), ← byteArray_toList_eq I.calldata]

/-- `_roles[role].adminRole` in the `Common` storage vocabulary. -/
abbrev revokeRoleAdminW (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  acStore σ I.codeOwner (acAdminSlot (revokeRoleRoleWord I))

theorem revokeRoleAdminStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) :
    revokeRoleAdminStorageWord σ I = revokeRoleAdminW σ I := by
  unfold revokeRoleAdminStorageWord revokeRoleAdminSlot
  rw [acAdminSlot_eq (revokeRoleRoleKeyValueToWord hsz68)]
  rfl

theorem revokeRoleAdminHasRoleStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) :
    revokeRoleAdminHasRoleStorageWord σ I =
      acStore σ I.codeOwner (acRoleSlot (revokeRoleAdminW σ I) (UInt256.ofNat I.source.val)) := by
  unfold revokeRoleAdminHasRoleStorageWord revokeRoleAdminHasRoleSlotFromWord
  rw [acRoleSlot_eq (rk := .fixedBytes bytes32Width _) (keyValueToWord_fixedBytes32 _)
    (keyValueToWord_address _), revokeRoleAdminStorageWord_eq hsz68]
  rfl

theorem revokeRoleTargetStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (revokeRoleAccountWord I).toNat < EVM.addressModulus) :
    revokeRoleTargetStorageWord σ I =
      acStore σ I.codeOwner (acRoleSlot (revokeRoleRoleWord I) (revokeRoleAccountWord I)) := by
  unfold revokeRoleTargetStorageWord revokeRoleTargetSlot revokeRoleAccountKey
  rw [acRoleSlot_eq (revokeRoleRoleKeyValueToWord hsz68)
    (keyValueToWord_address_of_canonical _ hcanon)]
  rfl

theorem revokeRolePostMap_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (revokeRoleAccountWord I).toNat < EVM.addressModulus) :
    revokeRolePostMap σ I =
      sstoreAccountMap I.codeOwner σ (acRoleSlot (revokeRoleRoleWord I) (revokeRoleAccountWord I))
        (acClearWord (acStore σ I.codeOwner
          (acRoleSlot (revokeRoleRoleWord I) (revokeRoleAccountWord I)))) := by
  unfold revokeRolePostMap
  rw [revokeRoleTargetStorageWord_eq hsz68 hcanon, revokeRoleTargetSlot, revokeRoleAccountKey,
    acRoleSlot_eq (revokeRoleRoleKeyValueToWord hsz68)
      (keyValueToWord_address_of_canonical _ hcanon),
    revokeRoleClearLowByteWord, acClearWord, u256_land_comm]
  rfl

open accessControlBenchBlocks in
/-- The external wrapper (block 280) enters the `(bytes32, address)` decoder at pc 922. -/
theorem accessControlRevokeRoleX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 922)
        [UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 294, UInt256.ofNat 233,
          sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd⟩ := hreach
  exact ⟨_, _, accessControlBench_block_280 (by rd_stack) rd⟩

open accessControlBenchBlocks in
/-- The decoder, the wrapper (block 294) and the `adminRole` load reach `_checkRole` at 527. -/
theorem accessControlRevokeRoleX_adminLoaded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ mem aw k C, acMem mem ∧ RD fork accessControlBenchBytecode I g (initState σ g A I)
      (UInt256.ofNat 527)
      [revokeRoleAdminW σ I, UInt256.ofNat 517, revokeRoleAdminW σ I, revokeRoleAccountWord I,
        revokeRoleRoleWord I, UInt256.ofNat 233, sel]
      mem aw ByteArray.empty σ k C := by
  obtain ⟨_, _, r922⟩ := accessControlRevokeRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  obtain ⟨_, _, r294⟩ := acDecode922 r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize)
    hcanonAccount (by jump_dest) (by rd_stack)
  exact acAdmin491 (accessControlBench_block_294 (by rd_stack) r294) acMem_free (by rd_stack)

open accessControlBenchBlocks in
/-- `onlyRole(getRoleAdmin(role))` passes: `_revokeRole` is entered at 683. -/
theorem accessControlRevokeRoleX_authorized {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (revokeRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ mem aw k C, acMem mem ∧ RD fork accessControlBenchBytecode I g (initState σ g A I)
      (UInt256.ofNat 683)
      [revokeRoleAccountWord I, revokeRoleRoleWord I, UInt256.ofNat 389, revokeRoleAdminW σ I,
        revokeRoleAccountWord I, revokeRoleRoleWord I, UInt256.ofNat 233, sel]
      mem aw ByteArray.empty σ k C := by
  obtain ⟨_, _, _, _, hm, r527⟩ := accessControlRevokeRoleX_adminLoaded hsz68 hsize hszhi
    hcanonAccount hreach
  rw [revokeRoleAdminHasRoleStorageWord_eq hsz68] at hadmin
  obtain ⟨_, _, _, _, hm', r517⟩ := acCheckRolePass r527 hm hadmin (by jump_dest) (by rd_stack)
  exact ⟨_, _, _, _, hm', accessControlBench_block_517 (by rd_stack) r517⟩

/-- `onlyRole(getRoleAdmin(role))` fails: `AccessControlUnauthorizedAccount` revert. -/
theorem accessControlRevokeRoleX_unauthorized {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (revokeRoleAdminHasRoleStorageWord σ I) ⟨255⟩ = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, _, hm, r527⟩ := accessControlRevokeRoleX_adminLoaded hsz68 hsize hszhi
    hcanonAccount hreach
  rw [revokeRoleAdminHasRoleStorageWord_eq hsz68] at hadmin
  exact acCheckRoleRevert r527 hm hadmin (by rd_stack)

open accessControlBenchBlocks in
/-- `account` does not hold `role`: nothing is written and the call returns empty. -/
theorem accessControlRevokeRoleX_noop {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (revokeRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land (revokeRoleTargetStorageWord σ I) ⟨255⟩ = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ ByteArray.empty := by
  obtain ⟨_, _, _, _, hm, r683⟩ := accessControlRevokeRoleX_authorized hsz68 hsize hszhi
    hcanonAccount hadmin hreach
  rw [revokeRoleTargetStorageWord_eq hsz68 hcanonAccount] at htarget
  obtain ⟨_, _, _, _, _, r389⟩ := acRevokeNoop r683 hm hcanonAccount htarget (by jump_dest)
    (by rd_stack)
  exact accessControlBench_block_233 (by rd_stack)
    (accessControlBench_block_389 (by rd_stack) (by jump_dest) r389)

open accessControlBenchBlocks in
/-- `account` holds `role`: the flag is cleared (live) or the `SSTORE` halts (static). -/
theorem accessControlRevokeRoleX_write {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (revokeRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land (revokeRoleTargetStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork accessControlBenchBytecode g (initState σ g A I)
      (revokeRolePostMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork accessControlBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, _, _, hm, r683⟩ := accessControlRevokeRoleX_authorized hsz68 hsize hszhi
    hcanonAccount hadmin hreach
  rw [revokeRoleTargetStorageWord_eq hsz68 hcanonAccount] at htarget
  cases hperm : I.perm
  · exact Or.inr ⟨rfl, acRevokeStatic r683 hm hcanonAccount htarget hperm (by rd_stack)⟩
  · obtain ⟨_, _, _, _, r389⟩ := acRevokeWrite r683 hm hcanonAccount htarget hperm
      (by jump_dest) (by rd_stack)
    rw [revokeRolePostMap_eq hsz68 hcanonAccount]
    exact Or.inl ⟨rfl, accessControlBench_block_233 (by rd_stack)
      (accessControlBench_block_389 (by rd_stack) (by jump_dest) r389)⟩

theorem accessControlRevokeRoleX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlRevokeRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Len r922 (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

theorem accessControlRevokeRoleX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlRevokeRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Len r922 (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

theorem accessControlRevokeRoleX_noncanon_account {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (revokeRoleAccountWord I)
      (UInt256.land (revokeRoleAccountWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨280⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlRevokeRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Noncanon r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

theorem accessControlRevokeRoleBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xd5, 0x47, 0x74, 0x1f]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨280⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := revokeRoleSelector_size (by simpa [selIs] using hsel)
  have hd := accessControlDispatch_revokeRole (cd := I.calldata)
    (by simpa [selIs] using hsel)
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonAccount : (revokeRoleAccountWord I).toNat < EVM.addressModulus
      · have hdec := accessControlDecode_revokeRole_ok (I := I) hsz68 hbig hcanonAccount
        by_cases hadmin :
            UInt256.land (revokeRoleAdminHasRoleStorageWord σ I) ⟨255⟩ = ⟨0⟩
        · have hadminStele :
              UInt256.land
                (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                  (revokeRoleAdminHasRoleSlot evmS I)) ⟨255⟩ = ⟨0⟩ := by
            simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
              revokeRoleAdminHasRoleStorageWord, revokeRoleStorageWordAt,
              revokeRoleAdminHasRoleSlotFromWord, revokeRoleAdminHasRoleSlot,
              revokeRoleAdminKey, revokeRoleAdminWord, revokeRoleAdminStorageWord,
              revokeRoleSenderKey] using! hadmin
          have hbody := accessControlRevokeRoleBodyReverts_admin (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv) hsz68 hadminStele
          exact (accessControlRevokeRoleX_unauthorized (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonAccount hadmin hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hadminNonzero :
              UInt256.land (revokeRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩ := hadmin
          have hadminStele :
              UInt256.land
                (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                  (revokeRoleAdminHasRoleSlot evmS I)) ⟨255⟩ ≠ ⟨0⟩ := by
            simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
              revokeRoleAdminHasRoleStorageWord, revokeRoleStorageWordAt,
              revokeRoleAdminHasRoleSlotFromWord, revokeRoleAdminHasRoleSlot,
              revokeRoleAdminKey, revokeRoleAdminWord, revokeRoleAdminStorageWord,
              revokeRoleSenderKey] using! hadminNonzero
          by_cases htarget :
              UInt256.land (revokeRoleTargetStorageWord σ I) ⟨255⟩ = ⟨0⟩
          · have htargetStele :
                UInt256.land
                  (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                    (revokeRoleTargetSlot I)) ⟨255⟩ = ⟨0⟩ := by
              simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
                revokeRoleTargetStorageWord, revokeRoleStorageWordAt] using! htarget
            have hbody := accessControlRevokeRoleBodyReturns_noop (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv) hsz68 hadminStele htargetStele
            exact (accessControlRevokeRoleX_noop (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hcanonAccount hadminNonzero htarget hreach)
              |>.reEquivExecution hcode hd hdec hbody (returnEquiv.fallthrough rfl rfl (by
                simp [revokeRoleTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
          · have htargetNonzero :
                UInt256.land (revokeRoleTargetStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩ := htarget
            have htargetStele :
                UInt256.land
                  (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                    (revokeRoleTargetSlot I)) ⟨255⟩ ≠ ⟨0⟩ := by
              simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
                revokeRoleTargetStorageWord, revokeRoleStorageWordAt] using! htargetNonzero
            by_cases hperm : I.perm = true
            · have hbody := accessControlRevokeRoleBodyReturns_write (fork := fork) (hperm := hperm) evmS I
                (by simp only [evmS, initState]; exact hwv) hsz68 hadminStele htargetStele
              exact (permSplit_true hperm (accessControlRevokeRoleX_write
                  (g := Sat256.ofUInt256 g) hsz68 hsize hbig hcanonAccount hadminNonzero
                  htargetNonzero hreach))
                |>.reEquivExecutionGen hcode hd hdec hbody
                  (by
                    simp [revokeRolePostState, revokeRolePostMap, evmS, initState,
                      storageStore_accountMap,
                      Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
                      revokeRoleTargetStorageWord, revokeRoleStorageWordAt])
                  (returnEquiv.fallthrough rfl rfl (by
                simp [revokeRoleTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
            · have hpf : I.perm = false := by simpa using hperm
              have hbody := accessControlRevokeRoleBodyStatic (fork := fork) evmS I
                (by simp only [evmS, initState]; exact hwv) hsz68 hadminStele htargetStele
                (by simp only [evmS, initState]; exact hpf)
              exact (permSplit_false hpf (accessControlRevokeRoleX_write
                  (g := Sat256.ofUInt256 g) hsz68 hsize hbig hcanonAccount hadminNonzero
                  htargetNonzero hreach))
                |>.reEquivStaticHalt hcode hd hdec hbody
      · have hdec := accessControlDecode_revokeRole_none_noncanon_account
          (I := I) hsz68 hbig hcanonAccount
        have hnc : UInt256.eq (revokeRoleAccountWord I)
            (UInt256.land (revokeRoleAccountWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonAccount (solcAddrCanonical_of_clean he))
        exact (accessControlRevokeRoleX_noncanon_account (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := accessControlDecode_revokeRole_none_huge (I := I) hbigge
      exact (accessControlRevokeRoleX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := accessControlDecode_revokeRole_none_short (I := I) hsz4 hshort
    exact (accessControlRevokeRoleX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.AccessControl
