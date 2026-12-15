import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `grantRole(bytes32,address)` proof

The external wrapper is at pc 214; `onlyRole` and the `_grantRole` routine (pc 540) are the
shared `Common` routines `acCheckRolePass`/`acCheckRoleRevert` and `acGrant*`.
-/

abbrev grantRoleRoleWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev grantRoleAccountWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev grantRoleRoleValue (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)

abbrev grantRoleAccountValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (grantRoleAccountWord I).toNat)

abbrev grantRoleStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "role" (grantRoleRoleValue I)).insert "account"
    (grantRoleAccountValue I)

def grantRoleRoleKey (I : ExecutionEnv) : KeyValue :=
  .fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)

def grantRoleAccountKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (grantRoleAccountWord I).toNat)

def grantRoleAdminSlot (I : ExecutionEnv) : UInt256 :=
  roleAdminSlot (grantRoleRoleKey I)

def grantRoleAdminWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminSlot I)

def grantRoleAdminValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width (EVM.Word.toBytesBE (grantRoleAdminWord evm I))

def grantRoleAdminKey (evm : EVM.State) (I : ExecutionEnv) : KeyValue :=
  .fixedBytes bytes32Width (EVM.Word.toBytesBE (grantRoleAdminWord evm I))

def grantRoleSenderKey (evm : EVM.State) : KeyValue :=
  .address evm.executionEnv.source

def grantRoleStoreWithAdmin (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (grantRoleStore I).insert "adminRole" (grantRoleAdminValue evm I)

def grantRoleAdminHasRoleSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (grantRoleAdminKey evm I) (grantRoleSenderKey evm)

def grantRoleTargetSlot (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (grantRoleRoleKey I) (grantRoleAccountKey I)

def grantRoleSetTrueWord (w : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land w (UInt256.lnot ⟨255⟩)) ⟨1⟩

def grantRolePostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)
    (grantRoleSetTrueWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)))

def grantRoleAdminEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles", steps := [.mindex (grantRoleRoleKey I), .field "adminRole"] }

def grantRoleAdminHasRoleEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles",
    steps := [.mindex (grantRoleAdminKey evm I), .field "hasRole",
      .mindex (grantRoleSenderKey evm)] }

def grantRoleTargetEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles",
    steps := [.mindex (grantRoleRoleKey I), .field "hasRole",
      .mindex (grantRoleAccountKey I)] }

theorem grantRoleStore_role (I : ExecutionEnv) :
    (grantRoleStore I).get? "role" = some (grantRoleRoleValue I) := by
  rw [grantRoleStore, store_get_ne _ _ (by decide), store_get_self]

theorem grantRoleStore_account (I : ExecutionEnv) :
    (grantRoleStore I).get? "account" = some (grantRoleAccountValue I) := by
  rw [grantRoleStore, store_get_self]

theorem grantRoleStore_roles (I : ExecutionEnv) :
    (grantRoleStore I).get? "_roles" = none := by
  rw [grantRoleStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  exact Std.HashMap.getElem?_empty

theorem grantRoleStoreWithAdmin_role (evm : EVM.State) (I : ExecutionEnv) :
    (grantRoleStoreWithAdmin evm I).get? "role" = some (grantRoleRoleValue I) := by
  rw [grantRoleStoreWithAdmin, store_get_ne _ _ (by decide), grantRoleStore_role]

theorem grantRoleStoreWithAdmin_account (evm : EVM.State) (I : ExecutionEnv) :
    (grantRoleStoreWithAdmin evm I).get? "account" = some (grantRoleAccountValue I) := by
  rw [grantRoleStoreWithAdmin, store_get_ne _ _ (by decide), grantRoleStore_account]

theorem grantRoleStoreWithAdmin_adminRole (evm : EVM.State) (I : ExecutionEnv) :
    (grantRoleStoreWithAdmin evm I).get? "adminRole" = some (grantRoleAdminValue evm I) := by
  rw [grantRoleStoreWithAdmin, store_get_self]

theorem grantRoleStoreWithAdmin_roles (evm : EVM.State) (I : ExecutionEnv) :
    (grantRoleStoreWithAdmin evm I).get? "_roles" = none := by
  rw [grantRoleStoreWithAdmin, store_get_ne _ _ (by decide), grantRoleStore_roles]

theorem evalExpr_grantRole_role (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := grantRoleStore I } evm
      (.var "role") = .ok (grantRoleRoleValue I) := by
  rw [evalExpr?, grantRoleStore_role]
  rfl

theorem evalExpr_grantRole_account (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.var "account") = .ok (grantRoleAccountValue I) := by
  rw [evalExpr?, grantRoleStoreWithAdmin_account]
  rfl

theorem evalExpr_grantRole_role_withAdmin (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.var "role") = .ok (grantRoleRoleValue I) := by
  rw [evalExpr?, grantRoleStoreWithAdmin_role]
  rfl

theorem evalExpr_grantRole_adminRole (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.var "adminRole") = .ok (grantRoleAdminValue evm I) := by
  rw [evalExpr?, grantRoleStoreWithAdmin_adminRole]
  rfl

theorem evalStorageRef_grantRole_admin (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalStorageRef config { contract := contract, locals := grantRoleStore I } evm
      (roleAdminRef (.var "role")) = .ok (grantRoleAdminEvaledRef I) := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleAdminRef,
    evalExpr_grantRole_role, grantRoleAdminEvaledRef, grantRoleRoleValue, grantRoleRoleKey,
    show bytes32Width = abiBytes32Width from rfl, valueToKey_bytes32_of_length hlen,
      EvalResult.bind, EvalResult.ofOption, bind,
    pure]

theorem evalExpr_grantRole_admin (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalExpr? config { contract := contract, locals := grantRoleStore I } evm
      (.storage (roleAdminRef (.var "role"))) = .ok (grantRoleAdminValue evm I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bytes bytes32Width)
    (loc := bytes32Loc (grantRoleAdminSlot I))
    (hbase := grantRoleStore_roles I)
    (her := evalStorageRef_grantRole_admin evm I hsz68)
    (hty := by
      simp [storageTypeAt?, grantRoleAdminEvaledRef, contract, storageDecls, roleDataSt,
        bytes32St, storageTypeStep?])
    (hloc := by
      rfl)]
  rw [accessControlStorageLocLoad_bytes32]
  simp [grantRoleAdminValue, grantRoleAdminWord, bytes32Width]

theorem evalStorageRef_grantRole_adminHasRole (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (roleHasRoleRef (.var "adminRole") sender) =
        .ok (grantRoleAdminHasRoleEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleHasRoleRef, sender,
    envValue, evalExpr_grantRole_adminRole, grantRoleAdminHasRoleEvaledRef,
    grantRoleAdminValue, grantRoleAdminKey, grantRoleSenderKey,
    show bytes32Width = abiBytes32Width from rfl, valueToKey_bytes32_toBytesBE, valueToKey_address,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalExpr_grantRole_adminHasRole_true (evm : EVM.State) (I : ExecutionEnv)
    (hnz : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "adminRole") sender)) = .ok (.bool true) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (grantRoleAdminHasRoleSlot evm I))
    (hbase := grantRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_grantRole_adminHasRole evm I)
    (hty := by
      simp [storageTypeAt?, grantRoleAdminHasRoleEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_true evm _ hnz]

theorem evalExpr_grantRole_adminHasRole_false (evm : EVM.State) (I : ExecutionEnv)
    (hzero : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminHasRoleSlot evm I))
        ⟨255⟩ = ⟨0⟩) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "adminRole") sender)) = .ok (.bool false) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (grantRoleAdminHasRoleSlot evm I))
    (hbase := grantRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_grantRole_adminHasRole evm I)
    (hty := by
      simp [storageTypeAt?, grantRoleAdminHasRoleEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_false evm _ hzero]

theorem evalStorageRef_grantRole_target (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalStorageRef config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (roleHasRoleRef (.var "role") (.var "account")) =
        .ok (grantRoleTargetEvaledRef I) := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleHasRoleRef,
    evalExpr_grantRole_role_withAdmin, evalExpr_grantRole_account, grantRoleTargetEvaledRef,
    grantRoleRoleValue, grantRoleRoleKey, grantRoleAccountValue, grantRoleAccountKey,
    show bytes32Width = abiBytes32Width from rfl, valueToKey_bytes32_of_length hlen,
      valueToKey_address,
    EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem evalExpr_grantRole_target_true (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hnz : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "account"))) = .ok (.bool true) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (grantRoleTargetSlot I))
    (hbase := grantRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_grantRole_target evm I hsz68)
    (hty := by
      simp [storageTypeAt?, grantRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_true evm _ hnz]

theorem evalExpr_grantRole_target_false (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hzero : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "account"))) = .ok (.bool false) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (grantRoleTargetSlot I))
    (hbase := grantRoleStoreWithAdmin_roles evm I)
    (her := evalStorageRef_grantRole_target evm I hsz68)
    (hty := by
      simp [storageTypeAt?, grantRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_false evm _ hzero]

theorem evalExpr_grantRole_target_not_true (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hzero : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.unary .not (.storage (roleHasRoleRef (.var "role") (.var "account")))) =
        .ok (.bool true) := by
  simp [evalExpr?, EvalResult.bind, bind, evalUnaryOp?, EvalResult.ofOption,
    evalExpr_grantRole_target_false evm I hsz68 hzero]

theorem evalExpr_grantRole_target_not_false (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hnz : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      (.unary .not (.storage (roleHasRoleRef (.var "role") (.var "account")))) =
        .ok (.bool false) := by
  simp [evalExpr?, EvalResult.bind, bind, evalUnaryOp?, EvalResult.ofOption,
    evalExpr_grantRole_target_true evm I hsz68 hnz]

theorem grantRoleAssignTarget (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    assignStorageRef? config { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm
      .storage (roleHasRoleRef (.var "role") (.var "account")) (.bool true) =
        .ok ({ contract := contract, locals := grantRoleStoreWithAdmin evm I },
          grantRolePostState evm I) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (er := grantRoleTargetEvaledRef I) (ty := boolSt)
      (loc := boolLoc (grantRoleTargetSlot I))
      (value := .bool true)
      (evm' := grantRolePostState evm I)
      (hbase := grantRoleStoreWithAdmin_roles evm I)
      (her := evalStorageRef_grantRole_target evm I hsz68)
      (hty := by
        simp [storageTypeAt?, grantRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
          boolSt, storageTypeStep?])
      (hloc := by
        simpa [config, grantRoleTargetEvaledRef, grantRoleTargetSlot] using
          storageLayout_hasRole (grantRoleRoleKey I) (grantRoleAccountKey I))
      (hleaf := Or.inl ⟨_, rfl⟩)
      (hstore := by
        simpa [boolLoc, boolOffset0Loc, grantRoleSetTrueWord] using!
          storageLocStore_bool_true_offset0 evm (grantRoleTargetSlot I))

theorem accessControlGrantRoleBodyReturns_write (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (grantRoleStore I) grantRoleTransition.body
      (.returned { contract := contract, locals := grantRoleStoreWithAdmin evm I }
        (grantRolePostState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_grantRole_admin evm I hsz68)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_grantRole_adminHasRole_true evm I hadmin)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteTrue (result := .ok
      ({ contract := contract, locals := grantRoleStoreWithAdmin evm I } : Frame)
      (grantRolePostState evm I))
      (evalExpr_grantRole_target_not_true evm I hsz68 htarget) ?_) ?_
  · refine ExecBlock.consNormal
      (ExecStmt.assign
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        (by simp [evalExpr?, pure]) (grantRoleAssignTarget evm I hsz68)) ?_
    exact ExecBlock.nil
  exact ExecBlock.nil

/-- Static mode: the body halts at the role write inside the `if`. -/
theorem accessControlGrantRoleBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (grantRoleStore I) grantRoleTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_grantRole_admin evm I hsz68)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_grantRole_adminHasRole_true evm I hadmin)) ?_
  refine ExecBlock.consStatic
    (ExecStmt.iteTrue (evalExpr_grantRole_target_not_true evm I hsz68 htarget) ?_)
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (grantRoleAssignTarget evm I hsz68) hperm)

theorem accessControlGrantRoleBodyReturns_noop (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminHasRoleSlot evm I))
        ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩) :
    ExecTransitionBody fork config contract evm (grantRoleStore I) grantRoleTransition.body
      (.returned { contract := contract, locals := grantRoleStoreWithAdmin evm I } evm none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_grantRole_admin evm I hsz68)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_grantRole_adminHasRole_true evm I hadmin)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse (result := .ok
      ({ contract := contract, locals := grantRoleStoreWithAdmin evm I } : Frame) evm)
      (evalExpr_grantRole_target_not_false evm I hsz68 htarget) ?_) ?_
  · exact ExecBlock.nil
  exact ExecBlock.nil

theorem accessControlGrantRoleBodyReverts_admin (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hadmin : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (grantRoleAdminHasRoleSlot evm I))
        ⟨255⟩ = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (grantRoleStore I) grantRoleTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_grantRole_admin evm I hsz68)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_grantRole_adminHasRole_false evm I hadmin))

theorem grantRoleSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x2f, 0x2f, 0xf1, 0x5d]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x2f, 0x2f, 0xf1, 0x5d]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_grantRole {cd : ByteArray}
    (hsel : ((⟨#[0x2f, 0x2f, 0xf1, 0x5d]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some grantRoleTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x2f, 0x2f, 0xf1, 0x5d]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [defaultAdminRoleTransition, getRoleAdminTransition])
    (post := [hasRoleTransition, renounceRoleTransition, revokeRoleTransition,
      supportsInterfaceTransition]) rfl rfl ?_
    (by rw [selectorOf, grantRoleSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, defaultAdminRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, getRoleAdminSelectorBytes, hcd]; decide

theorem accessControlDecode_grantRole_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus) :
    decodeCalldata (grantRoleTransition.params.map Param.name)
      (transitionSignature grantRoleTransition).paramTypes I.calldata = some (grantRoleStore I) := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = some (grantRoleStore I)
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, grantRoleStore,
    grantRoleRoleValue, grantRoleAccountValue, grantRoleAccountWord]
    using decodeCalldata_bytes32_address_ok (cd := I.calldata) (x := "role")
      (y := "account") hsz68 hbig hcanonAccount

theorem accessControlDecode_grantRole_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (grantRoleTransition.params.map Param.name)
      (transitionSignature grantRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_short (cd := I.calldata) (x := "role")
      (y := "account") hsz4 hshort

theorem accessControlDecode_grantRole_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (grantRoleTransition.params.map Param.name)
      (transitionSignature grantRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_huge (cd := I.calldata) (x := "role")
      (y := "account") hbig

theorem accessControlDecode_grantRole_none_noncanon_account {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncAccount : ¬ (grantRoleAccountWord I).toNat < EVM.addressModulus) :
    decodeCalldata (grantRoleTransition.params.map Param.name)
      (transitionSignature grantRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, grantRoleAccountWord]
    using decodeCalldata_bytes32_address_none_noncanon (cd := I.calldata) (x := "role")
      (y := "account") hsz68 hbig hncAccount

/-! ## EVM traces over the block summaries -/

def grantRoleStorageWordAt (σ : AccountMap) (owner : AccountAddress) (slot : UInt256) : UInt256 :=
  σ.get? owner |>.option ⟨0⟩ (fun acc => acc.storage.getD slot ⟨0⟩)

def grantRoleAdminStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  grantRoleStorageWordAt σ I.codeOwner (grantRoleAdminSlot I)

def grantRoleAdminHasRoleSlotFromWord (adminWord : UInt256) (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (.fixedBytes bytes32Width (EVM.Word.toBytesBE adminWord)) (.address I.source)

def grantRoleAdminHasRoleStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  grantRoleStorageWordAt σ I.codeOwner
    (grantRoleAdminHasRoleSlotFromWord (grantRoleAdminStorageWord σ I) I)

def grantRoleTargetStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  grantRoleStorageWordAt σ I.codeOwner (grantRoleTargetSlot I)

def grantRolePostMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (grantRoleTargetSlot I)
    (grantRoleSetTrueWord (grantRoleTargetStorageWord σ I))

theorem grantRoleRoleKeyValueToWord {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size) :
    keyValueToWord (grantRoleRoleKey I) = grantRoleRoleWord I := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [grantRoleRoleKey, keyValueToWord, bytes32Width, hlen]
  unfold grantRoleRoleWord calldataWord
  rw [uInt256OfByteArray_eq]
  apply congrArg UInt256.ofNat
  unfold fromByteArrayBigEndian
  rw [byteArray_toList_eq (I.calldata.readBytes 4 32),
    readBytes_at_toList I.calldata 4 (by omega) (by decide), ← byteArray_toList_eq I.calldata]

/-- `_roles[role].adminRole` in the `Common` storage vocabulary. -/
abbrev grantRoleAdminW (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  acStore σ I.codeOwner (acAdminSlot (grantRoleRoleWord I))

theorem grantRoleAdminStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) :
    grantRoleAdminStorageWord σ I = grantRoleAdminW σ I := by
  unfold grantRoleAdminStorageWord grantRoleAdminSlot
  rw [acAdminSlot_eq (grantRoleRoleKeyValueToWord hsz68)]
  rfl

theorem grantRoleAdminHasRoleStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) :
    grantRoleAdminHasRoleStorageWord σ I =
      acStore σ I.codeOwner (acRoleSlot (grantRoleAdminW σ I) (UInt256.ofNat I.source.val)) := by
  unfold grantRoleAdminHasRoleStorageWord grantRoleAdminHasRoleSlotFromWord
  rw [acRoleSlot_eq (rk := .fixedBytes bytes32Width _) (keyValueToWord_fixedBytes32 _)
    (keyValueToWord_address _), grantRoleAdminStorageWord_eq hsz68]
  rfl

theorem grantRoleTargetStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (grantRoleAccountWord I).toNat < EVM.addressModulus) :
    grantRoleTargetStorageWord σ I =
      acStore σ I.codeOwner (acRoleSlot (grantRoleRoleWord I) (grantRoleAccountWord I)) := by
  unfold grantRoleTargetStorageWord grantRoleTargetSlot grantRoleAccountKey
  rw [acRoleSlot_eq (grantRoleRoleKeyValueToWord hsz68)
    (keyValueToWord_address_of_canonical _ hcanon)]
  rfl

theorem grantRolePostMap_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (grantRoleAccountWord I).toNat < EVM.addressModulus) :
    grantRolePostMap σ I =
      sstoreAccountMap I.codeOwner σ (acRoleSlot (grantRoleRoleWord I) (grantRoleAccountWord I))
        (acSetWord (acStore σ I.codeOwner
          (acRoleSlot (grantRoleRoleWord I) (grantRoleAccountWord I)))) := by
  unfold grantRolePostMap
  rw [grantRoleTargetStorageWord_eq hsz68 hcanon, grantRoleTargetSlot, grantRoleAccountKey,
    acRoleSlot_eq (grantRoleRoleKeyValueToWord hsz68)
      (keyValueToWord_address_of_canonical _ hcanon),
    grantRoleSetTrueWord, acSetWord, u256_lor_comm, u256_land_comm]
  rfl

open accessControlBenchBlocks in
/-- The external wrapper (block 214) enters the `(bytes32, address)` decoder at pc 922. -/
theorem accessControlGrantRoleX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 922)
        [UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 228, UInt256.ofNat 233,
          sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd⟩ := hreach
  exact ⟨_, _, accessControlBench_block_214 (by rd_stack) rd⟩

open accessControlBenchBlocks in
/-- The decoder, the wrapper (block 228) and the `adminRole` load reach `_checkRole` at 527. -/
theorem accessControlGrantRoleX_adminLoaded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ mem aw k C, acMem mem ∧ RD fork accessControlBenchBytecode I g (initState σ g A I)
      (UInt256.ofNat 527)
      [grantRoleAdminW σ I, UInt256.ofNat 379, grantRoleAdminW σ I, grantRoleAccountWord I,
        grantRoleRoleWord I, UInt256.ofNat 233, sel]
      mem aw ByteArray.empty σ k C := by
  obtain ⟨_, _, r922⟩ := accessControlGrantRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  obtain ⟨_, _, r228⟩ := acDecode922 r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize)
    hcanonAccount (by jump_dest) (by rd_stack)
  exact acAdmin353 (accessControlBench_block_228 (by rd_stack) r228) acMem_free (by rd_stack)

open accessControlBenchBlocks in
/-- `onlyRole(getRoleAdmin(role))` passes: `_grantRole` is entered at 540. -/
theorem accessControlGrantRoleX_authorized {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (grantRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ mem aw k C, acMem mem ∧ RD fork accessControlBenchBytecode I g (initState σ g A I)
      (UInt256.ofNat 540)
      [grantRoleAccountWord I, grantRoleRoleWord I, UInt256.ofNat 389, grantRoleAdminW σ I,
        grantRoleAccountWord I, grantRoleRoleWord I, UInt256.ofNat 233, sel]
      mem aw ByteArray.empty σ k C := by
  obtain ⟨_, _, _, _, hm, r527⟩ := accessControlGrantRoleX_adminLoaded hsz68 hsize hszhi
    hcanonAccount hreach
  rw [grantRoleAdminHasRoleStorageWord_eq hsz68] at hadmin
  obtain ⟨_, _, _, _, hm', r379⟩ := acCheckRolePass r527 hm hadmin (by jump_dest) (by rd_stack)
  exact ⟨_, _, _, _, hm', accessControlBench_block_379 (by rd_stack) r379⟩

/-- `onlyRole(getRoleAdmin(role))` fails: `AccessControlUnauthorizedAccount` revert. -/
theorem accessControlGrantRoleX_unauthorized {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (grantRoleAdminHasRoleStorageWord σ I) ⟨255⟩ = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, _, hm, r527⟩ := accessControlGrantRoleX_adminLoaded hsz68 hsize hszhi
    hcanonAccount hreach
  rw [grantRoleAdminHasRoleStorageWord_eq hsz68] at hadmin
  exact acCheckRoleRevert r527 hm hadmin (by rd_stack)

open accessControlBenchBlocks in
/-- `account` already holds `role`: nothing is written and the call returns empty. -/
theorem accessControlGrantRoleX_noop {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (grantRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land (grantRoleTargetStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ ByteArray.empty := by
  obtain ⟨_, _, _, _, hm, r540⟩ := accessControlGrantRoleX_authorized hsz68 hsize hszhi
    hcanonAccount hadmin hreach
  rw [grantRoleTargetStorageWord_eq hsz68 hcanonAccount] at htarget
  obtain ⟨_, _, _, _, _, r389⟩ := acGrantNoop r540 hm hcanonAccount htarget (by jump_dest)
    (by rd_stack)
  exact accessControlBench_block_233 (by rd_stack)
    (accessControlBench_block_389 (by rd_stack) (by jump_dest) r389)

open accessControlBenchBlocks in
/-- `account` lacks `role`: the flag is set (live) or the `SSTORE` halts (static). -/
theorem accessControlGrantRoleX_write {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus)
    (hadmin : UInt256.land (grantRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩)
    (htarget : UInt256.land (grantRoleTargetStorageWord σ I) ⟨255⟩ = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork accessControlBenchBytecode g (initState σ g A I)
      (grantRolePostMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork accessControlBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, _, _, hm, r540⟩ := accessControlGrantRoleX_authorized hsz68 hsize hszhi
    hcanonAccount hadmin hreach
  rw [grantRoleTargetStorageWord_eq hsz68 hcanonAccount] at htarget
  cases hperm : I.perm
  · exact Or.inr ⟨rfl, acGrantStatic r540 hm hcanonAccount htarget hperm (by rd_stack)⟩
  · obtain ⟨_, _, _, _, r389⟩ := acGrantWrite r540 hm hcanonAccount htarget hperm
      (by jump_dest) (by rd_stack)
    rw [grantRolePostMap_eq hsz68 hcanonAccount]
    exact Or.inl ⟨rfl, accessControlBench_block_233 (by rd_stack)
      (accessControlBench_block_389 (by rd_stack) (by jump_dest) r389)⟩

theorem accessControlGrantRoleX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlGrantRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Len r922 (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

theorem accessControlGrantRoleX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlGrantRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Len r922 (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

theorem accessControlGrantRoleX_noncanon_account {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (grantRoleAccountWord I)
      (UInt256.land (grantRoleAccountWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨214⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlGrantRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Noncanon r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

theorem accessControlGrantRoleBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x2f, 0x2f, 0xf1, 0x5d]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨214⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := grantRoleSelector_size (by simpa [selIs] using hsel)
  have hd := accessControlDispatch_grantRole (cd := I.calldata)
    (by simpa [selIs] using hsel)
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonAccount : (grantRoleAccountWord I).toNat < EVM.addressModulus
      · have hdec := accessControlDecode_grantRole_ok (I := I) hsz68 hbig hcanonAccount
        by_cases hadmin :
            UInt256.land (grantRoleAdminHasRoleStorageWord σ I) ⟨255⟩ = ⟨0⟩
        · have hadminStele :
              UInt256.land
                (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                  (grantRoleAdminHasRoleSlot evmS I)) ⟨255⟩ = ⟨0⟩ := by
            simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
              grantRoleAdminHasRoleStorageWord, grantRoleStorageWordAt,
              grantRoleAdminHasRoleSlotFromWord,
              grantRoleAdminHasRoleSlot, grantRoleAdminKey, grantRoleAdminWord,
              grantRoleAdminStorageWord, grantRoleSenderKey] using! hadmin
          have hbody := accessControlGrantRoleBodyReverts_admin (fork := fork) evmS I hsz68
            (by simp only [evmS, initState]; exact hwv) hadminStele
          exact (accessControlGrantRoleX_unauthorized (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonAccount hadmin hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hadminNonzero :
              UInt256.land (grantRoleAdminHasRoleStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩ := hadmin
          have hadminStele :
              UInt256.land
                (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                  (grantRoleAdminHasRoleSlot evmS I)) ⟨255⟩ ≠ ⟨0⟩ := by
            simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
              grantRoleAdminHasRoleStorageWord, grantRoleStorageWordAt,
              grantRoleAdminHasRoleSlotFromWord,
              grantRoleAdminHasRoleSlot, grantRoleAdminKey, grantRoleAdminWord,
              grantRoleAdminStorageWord, grantRoleSenderKey] using! hadminNonzero
          by_cases htarget :
              UInt256.land (grantRoleTargetStorageWord σ I) ⟨255⟩ = ⟨0⟩
          · have htargetStele :
                UInt256.land
                  (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                    (grantRoleTargetSlot I)) ⟨255⟩ = ⟨0⟩ := by
              simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
                grantRoleTargetStorageWord, grantRoleStorageWordAt] using!
                  htarget
            by_cases hperm : I.perm = true
            · have hbody := accessControlGrantRoleBodyReturns_write (fork := fork) (hperm := hperm) evmS I hsz68
                (by simp only [evmS, initState]; exact hwv) hadminStele htargetStele
              exact (permSplit_true hperm (accessControlGrantRoleX_write
                  (g := Sat256.ofUInt256 g) hsz68 hsize hbig hcanonAccount hadminNonzero
                  htarget hreach))
                |>.reEquivExecutionGen hcode hd hdec hbody
                  (by
                    simp [grantRolePostState, grantRolePostMap, evmS, initState,
                      storageStore_accountMap,
                      Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
                      grantRoleTargetStorageWord, grantRoleStorageWordAt])
                  (returnEquiv.fallthrough rfl rfl (by
                simp [grantRoleTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
            · have hpf : I.perm = false := by simpa using hperm
              have hbody := accessControlGrantRoleBodyStatic (fork := fork) evmS I hsz68
                (by simp only [evmS, initState]; exact hwv) hadminStele htargetStele
                (by simp only [evmS, initState]; exact hpf)
              exact (permSplit_false hpf (accessControlGrantRoleX_write
                  (g := Sat256.ofUInt256 g) hsz68 hsize hbig hcanonAccount hadminNonzero
                  htarget hreach))
                |>.reEquivStaticHalt hcode hd hdec hbody
          · have htargetNonzero :
                UInt256.land (grantRoleTargetStorageWord σ I) ⟨255⟩ ≠ ⟨0⟩ := htarget
            have htargetStele :
                UInt256.land
                  (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                    (grantRoleTargetSlot I)) ⟨255⟩ ≠ ⟨0⟩ := by
              simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
                grantRoleTargetStorageWord, grantRoleStorageWordAt] using!
                  htargetNonzero
            have hbody := accessControlGrantRoleBodyReturns_noop (fork := fork) evmS I hsz68
              (by simp only [evmS, initState]; exact hwv) hadminStele htargetStele
            exact (accessControlGrantRoleX_noop (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hcanonAccount hadminNonzero htargetNonzero hreach)
              |>.reEquivExecution hcode hd hdec hbody (returnEquiv.fallthrough rfl rfl (by
                simp [grantRoleTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
      · have hdec := accessControlDecode_grantRole_none_noncanon_account
          (I := I) hsz68 hbig hcanonAccount
        have hnc : UInt256.eq (grantRoleAccountWord I)
            (UInt256.land (grantRoleAccountWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonAccount (solcAddrCanonical_of_clean he))
        exact (accessControlGrantRoleX_noncanon_account (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := accessControlDecode_grantRole_none_huge (I := I) hbigge
      exact (accessControlGrantRoleX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := accessControlDecode_grantRole_none_short (I := I) hsz4 hshort
    exact (accessControlGrantRoleX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.AccessControl
