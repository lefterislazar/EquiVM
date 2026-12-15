import Reasoning.Memory
import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `renounceRole(bytes32,address)` proof

The external wrapper is at pc 235; after the caller check (pc 395) it runs the shared
`_revokeRole` routine (pc 683, `Common`'s `acRevoke*`).
-/

abbrev renounceRoleRoleWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev renounceRoleCallerWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev renounceRoleRoleValue (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)

abbrev renounceRoleCallerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (renounceRoleCallerWord I).toNat)

abbrev renounceRoleStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "role" (renounceRoleRoleValue I)).insert "callerConfirmation"
    (renounceRoleCallerValue I)

def renounceRoleCallerKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (renounceRoleCallerWord I).toNat)

def renounceRoleTargetSlot (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot
    (.fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32))
    (renounceRoleCallerKey I)

def renounceRoleClearLowByteWord (w : UInt256) : UInt256 :=
  UInt256.land w (UInt256.lnot ⟨255⟩)

def renounceRolePostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)
    (renounceRoleClearLowByteWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)))

def renounceRoleSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def renounceRoleTargetEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles",
    steps := [.mindex (.fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)),
      .field "hasRole", .mindex (renounceRoleCallerKey I)] }

def renounceRoleStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD (renounceRoleTargetSlot I) ⟨0⟩)

abbrev renounceRoleMaskedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (renounceRoleStorageWord σ I) ⟨255⟩

def renounceRolePostMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (renounceRoleTargetSlot I)
    (renounceRoleClearLowByteWord (renounceRoleStorageWord σ I))

theorem renounceRoleSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x36, 0x56, 0x8a, 0xbe]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x36, 0x56, 0x8a, 0xbe]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_renounceRole {cd : ByteArray}
    (hsel : ((⟨#[0x36, 0x56, 0x8a, 0xbe]⟩ : ByteArray) == cd.extract 0 4) =
      true) :
    dispatchMsg contract cd = some renounceRoleTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x36, 0x56, 0x8a, 0xbe]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [defaultAdminRoleTransition, getRoleAdminTransition, grantRoleTransition,
      hasRoleTransition])
    (post := [revokeRoleTransition, supportsInterfaceTransition]) rfl rfl ?_
    (by rw [selectorOf, renounceRoleSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, defaultAdminRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, getRoleAdminSelectorBytes, hcd]; decide
  · rw [selectorOf, grantRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, hasRoleSelectorBytes, hcd]; decide

theorem accessControlDecode_renounceRole_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (renounceRoleTransition.params.map Param.name)
      (transitionSignature renounceRoleTransition).paramTypes I.calldata =
        some (renounceRoleStore I) := by
  show decodeCalldata ["role", "callerConfirmation"] [bytes32, addr] I.calldata =
    some (renounceRoleStore I)
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, renounceRoleStore,
    renounceRoleRoleValue, renounceRoleCallerValue, renounceRoleCallerWord]
    using decodeCalldata_bytes32_address_ok (cd := I.calldata) (x := "role")
      (y := "callerConfirmation") hsz68 hbig hcanon

theorem accessControlDecode_renounceRole_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (renounceRoleTransition.params.map Param.name)
      (transitionSignature renounceRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "callerConfirmation"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_short (cd := I.calldata) (x := "role")
      (y := "callerConfirmation") hsz4 hshort

theorem accessControlDecode_renounceRole_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (renounceRoleTransition.params.map Param.name)
      (transitionSignature renounceRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "callerConfirmation"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_huge (cd := I.calldata) (x := "role")
      (y := "callerConfirmation") hbig

theorem accessControlDecode_renounceRole_none_noncanon_caller {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncCaller : ¬ (renounceRoleCallerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (renounceRoleTransition.params.map Param.name)
      (transitionSignature renounceRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "callerConfirmation"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, renounceRoleCallerWord]
    using decodeCalldata_bytes32_address_none_noncanon (cd := I.calldata) (x := "role")
      (y := "callerConfirmation") hsz68 hbig hncCaller

theorem renounceRoleSourceWord_toNat (I : ExecutionEnv) :
    (renounceRoleSourceWord I).toNat = I.source.val := by
  unfold renounceRoleSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem renounceRoleSource_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (renounceRoleSourceWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [renounceRoleSourceWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem renounceRoleCallerWord_eq_sourceWord_of_address {I : ExecutionEnv}
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus)
    (haddr : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = I.source) :
    renounceRoleCallerWord I = renounceRoleSourceWord I := by
  apply u256_inj
  have hval := congrArg Fin.val haddr
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by
      simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  rw [renounceRoleSourceWord_toNat]
  exact hval

theorem renounceRoleCallerAddress_eq_source_of_word {I : ExecutionEnv}
    (hword : renounceRoleCallerWord I = renounceRoleSourceWord I) :
    AccountAddress.ofNat (renounceRoleCallerWord I).toNat = I.source := by
  rw [hword, renounceRoleSource_ofNat]


theorem renounceRoleRoleKeyValueToWord {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size) :
    keyValueToWord (.fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32)) =
      renounceRoleRoleWord I := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [keyValueToWord, bytes32Width, hlen]
  unfold renounceRoleRoleWord calldataWord
  rw [uInt256OfByteArray_eq]
  apply congrArg UInt256.ofNat
  unfold fromByteArrayBigEndian
  rw [byteArray_toList_eq (I.calldata.readBytes 4 32),
    readBytes_at_toList I.calldata 4 (by omega) (by decide)]
  rw [byteArray_toList_eq]

theorem renounceRoleTargetSlot_eq {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus) :
    renounceRoleTargetSlot I = acRoleSlot (renounceRoleRoleWord I) (renounceRoleCallerWord I) := by
  unfold renounceRoleTargetSlot renounceRoleCallerKey
  exact acRoleSlot_eq (renounceRoleRoleKeyValueToWord hsz68)
    (keyValueToWord_address_of_canonical _ hcanon)

theorem renounceRoleStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus) :
    renounceRoleStorageWord σ I =
      acStore σ I.codeOwner (acRoleSlot (renounceRoleRoleWord I) (renounceRoleCallerWord I)) := by
  unfold renounceRoleStorageWord
  rw [renounceRoleTargetSlot_eq hsz68 hcanon]
  rfl

theorem renounceRolePostMap_eq {σ : AccountMap} {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus) :
    renounceRolePostMap σ I =
      sstoreAccountMap I.codeOwner σ
        (acRoleSlot (renounceRoleRoleWord I) (renounceRoleCallerWord I))
        (acClearWord (acStore σ I.codeOwner
          (acRoleSlot (renounceRoleRoleWord I) (renounceRoleCallerWord I)))) := by
  unfold renounceRolePostMap
  rw [renounceRoleStorageWord_eq hsz68 hcanon, renounceRoleTargetSlot_eq hsz68 hcanon,
    renounceRoleClearLowByteWord, acClearWord, u256_land_comm]
  rfl

theorem renounceRoleStore_role (I : ExecutionEnv) :
    (renounceRoleStore I).get? "role" = some (renounceRoleRoleValue I) := by
  rw [renounceRoleStore, store_get_ne _ _ (by decide), store_get_self]

theorem renounceRoleStore_callerConfirmation (I : ExecutionEnv) :
    (renounceRoleStore I).get? "callerConfirmation" =
      some (renounceRoleCallerValue I) := by
  rw [renounceRoleStore, store_get_self]

theorem renounceRoleStore_roles (I : ExecutionEnv) :
    (renounceRoleStore I).get? "_roles" = none := by
  rw [renounceRoleStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  exact Std.HashMap.getElem?_empty

theorem evalExpr_renounceRole_role (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm
      (.var "role") = .ok (renounceRoleRoleValue I) := by
  rw [evalExpr?, renounceRoleStore_role]
  rfl

theorem evalExpr_renounceRole_callerConfirmation (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm
      (.var "callerConfirmation") = .ok (renounceRoleCallerValue I) := by
  rw [evalExpr?, renounceRoleStore_callerConfirmation]
  rfl

theorem evalExpr_renounceRole_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_renounceRole_callerConfirmation_eq_true (evm : EVM.State)
    (I : ExecutionEnv)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat =
      evm.executionEnv.source) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm
      (.binary .eq (.var "callerConfirmation") sender) = .ok (.bool true) := by
  simp only [evalExpr?, evalExpr_renounceRole_callerConfirmation,
    evalExpr_renounceRole_sender, bind, EvalResult.bind, evalBinaryOp?]
  unfold renounceRoleCallerValue
  rw [hcaller]
  simp [BEq.beq]

theorem evalExpr_renounceRole_callerConfirmation_eq_false (evm : EVM.State)
    (I : ExecutionEnv)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat ≠
      evm.executionEnv.source) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm
      (.binary .eq (.var "callerConfirmation") sender) = .ok (.bool false) := by
  simp only [evalExpr?, evalExpr_renounceRole_callerConfirmation,
    evalExpr_renounceRole_sender, bind, EvalResult.bind, evalBinaryOp?]
  unfold renounceRoleCallerValue
  rw [show ((.address (AccountAddress.ofNat (renounceRoleCallerWord I).toNat) : Value) ==
      .address evm.executionEnv.source) = false by
    simp [BEq.beq, hcaller]]

theorem evalStorageRef_renounceRole_target (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalStorageRef config { contract := contract, locals := renounceRoleStore I } evm
      (roleHasRoleRef (.var "role") (.var "callerConfirmation")) =
        .ok (renounceRoleTargetEvaledRef I) := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, roleHasRoleRef,
    evalExpr_renounceRole_role, evalExpr_renounceRole_callerConfirmation,
    renounceRoleTargetEvaledRef, renounceRoleRoleValue, renounceRoleCallerValue,
    renounceRoleCallerKey, show bytes32Width = abiBytes32Width from rfl,
      valueToKey_bytes32_of_length hlen,
    valueToKey_address, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure]

theorem evalExpr_renounceRole_target_true (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hnz : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "callerConfirmation"))) =
        .ok (.bool true) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (renounceRoleTargetSlot I))
    (hbase := renounceRoleStore_roles I)
    (her := evalStorageRef_renounceRole_target evm I hsz68)
    (hty := by
      simp [storageTypeAt?, renounceRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_true evm _ hnz]

theorem evalExpr_renounceRole_target_false (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hzero : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩) :
    evalExpr? config { contract := contract, locals := renounceRoleStore I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "callerConfirmation"))) =
        .ok (.bool false) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (loc := boolLoc (renounceRoleTargetSlot I))
    (hbase := renounceRoleStore_roles I)
    (her := evalStorageRef_renounceRole_target evm I hsz68)
    (hty := by
      simp [storageTypeAt?, renounceRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
        boolSt, storageTypeStep?])
    (hloc := by
      rfl)]
  erw [storageLocLoad_bool_offset0_false evm _ hzero]

theorem renounceRoleAssignTarget (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    assignStorageRef? config { contract := contract, locals := renounceRoleStore I } evm
      .storage (roleHasRoleRef (.var "role") (.var "callerConfirmation")) (.bool false) =
        .ok ({ contract := contract, locals := renounceRoleStore I },
          renounceRolePostState evm I) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (er := renounceRoleTargetEvaledRef I) (ty := boolSt)
      (loc := boolLoc (renounceRoleTargetSlot I))
      (value := .bool false)
      (evm' := renounceRolePostState evm I)
      (hbase := renounceRoleStore_roles I)
      (her := evalStorageRef_renounceRole_target evm I hsz68)
      (hty := by
        simp [storageTypeAt?, renounceRoleTargetEvaledRef, contract, storageDecls, roleDataSt,
          boolSt, storageTypeStep?])
      (hloc := by
        simpa [config, renounceRoleTargetEvaledRef, renounceRoleTargetSlot] using
          storageLayout_hasRole
            (.fixedBytes bytes32Width ((I.calldata.toList.drop 4).take 32))
            (renounceRoleCallerKey I))
      (hleaf := Or.inl ⟨_, rfl⟩)
      (hstore := by
        simpa [boolLoc, boolOffset0Loc, renounceRoleClearLowByteWord] using!
          storageLocStore_bool_false_offset0 evm (renounceRoleTargetSlot I))

theorem accessControlRenounceRoleBodyReturns_write (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = evm.executionEnv.source)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (renounceRoleStore I) renounceRoleTransition.body
      (.returned { contract := contract, locals := renounceRoleStore I }
        (renounceRolePostState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_renounceRole_callerConfirmation_eq_true evm I hcaller)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteTrue (result := .ok
      ({ contract := contract, locals := renounceRoleStore I } : Frame)
      (renounceRolePostState evm I))
      (evalExpr_renounceRole_target_true evm I hsz68 htarget) ?_) ?_
  · refine ExecBlock.consNormal
      (ExecStmt.assign
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        (by simp [evalExpr?, pure]) (renounceRoleAssignTarget evm I hsz68)) ?_
    exact ExecBlock.nil
  exact ExecBlock.nil

/-- Static mode: the body halts at the role write inside the `if`. -/
theorem accessControlRenounceRoleBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = evm.executionEnv.source)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)) ⟨255⟩ ≠
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (renounceRoleStore I) renounceRoleTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_renounceRole_callerConfirmation_eq_true evm I hcaller)) ?_
  refine ExecBlock.consStatic
    (ExecStmt.iteTrue (evalExpr_renounceRole_target_true evm I hsz68 htarget) ?_)
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (renounceRoleAssignTarget evm I hsz68)
      hperm)

theorem accessControlRenounceRoleBodyReturns_noop (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = evm.executionEnv.source)
    (htarget : UInt256.land
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (renounceRoleTargetSlot I)) ⟨255⟩ =
        ⟨0⟩) :
    ExecTransitionBody fork config contract evm (renounceRoleStore I) renounceRoleTransition.body
      (.returned { contract := contract, locals := renounceRoleStore I } evm none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_renounceRole_callerConfirmation_eq_true evm I hcaller)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse (result := .ok
      ({ contract := contract, locals := renounceRoleStore I } : Frame) evm)
      (evalExpr_renounceRole_target_false evm I hsz68 htarget) ?_) ?_
  · exact ExecBlock.nil
  exact ExecBlock.nil

theorem accessControlRenounceRoleBodyReverts_caller (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hcaller :
      AccountAddress.ofNat (renounceRoleCallerWord I).toNat ≠ evm.executionEnv.source) :
    ExecTransitionBody fork config contract evm (renounceRoleStore I) renounceRoleTransition.body
      .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_renounceRole_callerConfirmation_eq_false evm I hcaller))

/-! ## EVM traces over the block summaries -/

open accessControlBenchBlocks in
/-- The external wrapper (block 235) enters the `(bytes32, address)` decoder at pc 922. -/
theorem accessControlRenounceRoleX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 922)
        [UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 249, UInt256.ofNat 233,
          sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd⟩ := hreach
  exact ⟨_, _, accessControlBench_block_235 (by rd_stack) rd⟩

open accessControlBenchBlocks in
/-- The decoder and the wrapper (block 249) reach the caller check at 395. -/
theorem accessControlRenounceRoleX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 395)
      [renounceRoleCallerWord I, renounceRoleRoleWord I, UInt256.ofNat 233, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r922⟩ := accessControlRenounceRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  obtain ⟨_, _, r249⟩ := acDecode922 r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize)
    hcanon (by jump_dest) (by rd_stack)
  exact ⟨_, _, accessControlBench_block_249 (by rd_stack) r249⟩

open accessControlBenchBlocks in
/-- `callerConfirmation == msg.sender`: `_revokeRole` is entered at 683 (block 436). -/
theorem accessControlRenounceRoleX_caller_ok {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = I.source)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 683)
      [renounceRoleCallerWord I, renounceRoleRoleWord I, UInt256.ofNat 446,
        renounceRoleCallerWord I, renounceRoleRoleWord I, UInt256.ofNat 233, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r395⟩ := accessControlRenounceRoleX_decoded hsz68 hsize hszhi hcanon hreach
  have hword := renounceRoleCallerWord_eq_sourceWord_of_address hcanon hcaller
  have r436 := accessControlBench_block_395_taken (by rd_stack) (by
    rw [acAddrMask_right hcanon, hword]
    change UInt256.eq (renounceRoleSourceWord I) (renounceRoleSourceWord I) ≠ ⟨0⟩
    rw [u256_eq_refl]
    decide) r395
  exact ⟨_, _, accessControlBench_block_436 (by rd_stack) r436⟩

open accessControlBenchBlocks in
/-- `callerConfirmation != msg.sender`: `AccessControlBadConfirmation` revert (block 412). -/
theorem accessControlRenounceRoleX_caller_revert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat ≠ I.source)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r395⟩ := accessControlRenounceRoleX_decoded hsz68 hsize hszhi hcanon hreach
  exact accessControlBench_block_412 (by rd_stack)
    (accessControlBench_block_395_fallthrough (by rd_stack) (by
      rw [acAddrMask_right hcanon]
      change UInt256.eq (renounceRoleSourceWord I) (renounceRoleCallerWord I) = ⟨0⟩
      apply u256_eq_of_ne
      intro hsrc
      exact hcaller (renounceRoleCallerAddress_eq_source_of_word hsrc.symm)) r395)

open accessControlBenchBlocks in
/-- The caller does not hold `role`: nothing is written and the call returns empty. -/
theorem accessControlRenounceRoleX_noop {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = I.source)
    (htarget : renounceRoleMaskedWord σ I = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ ByteArray.empty := by
  obtain ⟨_, _, r683⟩ := accessControlRenounceRoleX_caller_ok hsz68 hsize hszhi hcanon hcaller
    hreach
  rw [renounceRoleMaskedWord, renounceRoleStorageWord_eq hsz68 hcanon] at htarget
  obtain ⟨_, _, _, _, _, r446⟩ := acRevokeNoop r683 acMem_free hcanon htarget (by jump_dest)
    (by rd_stack)
  exact accessControlBench_block_233 (by rd_stack)
    (accessControlBench_block_446 (by rd_stack) (by jump_dest) r446)

open accessControlBenchBlocks in
/-- The caller holds `role`: the flag is cleared (live) or the `SSTORE` halts (static). -/
theorem accessControlRenounceRoleX_write {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus)
    (hcaller : AccountAddress.ofNat (renounceRoleCallerWord I).toNat = I.source)
    (htarget : renounceRoleMaskedWord σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork accessControlBenchBytecode g (initState σ g A I)
      (renounceRolePostMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork accessControlBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r683⟩ := accessControlRenounceRoleX_caller_ok hsz68 hsize hszhi hcanon hcaller
    hreach
  rw [renounceRoleMaskedWord, renounceRoleStorageWord_eq hsz68 hcanon] at htarget
  cases hperm : I.perm
  · exact Or.inr ⟨rfl, acRevokeStatic r683 acMem_free hcanon htarget hperm (by rd_stack)⟩
  · obtain ⟨_, _, _, _, r446⟩ := acRevokeWrite r683 acMem_free hcanon htarget hperm
      (by jump_dest) (by rd_stack)
    rw [renounceRolePostMap_eq hsz68 hcanon]
    exact Or.inl ⟨rfl, accessControlBench_block_233 (by rd_stack)
      (accessControlBench_block_446 (by rd_stack) (by jump_dest) r446)⟩

theorem accessControlRenounceRoleX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlRenounceRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Len r922 (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

theorem accessControlRenounceRoleX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlRenounceRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Len r922 (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

theorem accessControlRenounceRoleX_noncanon_caller {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (renounceRoleCallerWord I)
      (UInt256.land (renounceRoleCallerWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨235⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlRenounceRoleX_toDecoder (σ := σ) (A := A) (g := g)
    (sel := sel) hreach
  exact acDecode922Noncanon r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

theorem accessControlRenounceRoleBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x36, 0x56, 0x8a, 0xbe]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨235⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := renounceRoleSelector_size (by simpa [selIs] using hsel)
  have hd := accessControlDispatch_renounceRole (cd := I.calldata)
    (by simpa [selIs] using hsel)
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (renounceRoleCallerWord I).toNat < EVM.addressModulus
      · have hdec := accessControlDecode_renounceRole_ok (I := I) hsz68 hbig hcanon
        by_cases hcaller :
            AccountAddress.ofNat (renounceRoleCallerWord I).toNat = I.source
        · have hcallerStele :
              AccountAddress.ofNat (renounceRoleCallerWord I).toNat = evmS.executionEnv.source := by
            simpa [evmS, initState] using hcaller
          by_cases htarget : renounceRoleMaskedWord σ I = ⟨0⟩
          · have htargetStele :
                UInt256.land
                  (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                    (renounceRoleTargetSlot I)) ⟨255⟩ = ⟨0⟩ := by
              simpa [renounceRoleMaskedWord, renounceRoleStorageWord, evmS, initState,
                Stele.EVM.storageLoad, State.lookupAccount] using! htarget
            have hbody := accessControlRenounceRoleBodyReturns_noop (fork := fork) evmS I hsz68
              (by simp only [evmS, initState]; exact hwv) hcallerStele htargetStele
            exact (accessControlRenounceRoleX_noop (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hcanon hcaller htarget hreach)
              |>.reEquivExecution hcode hd hdec hbody (returnEquiv.fallthrough rfl rfl (by
                simp [renounceRoleTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
          · have htargetNonzero : renounceRoleMaskedWord σ I ≠ ⟨0⟩ := htarget
            have htargetStele :
                UInt256.land
                  (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
                    (renounceRoleTargetSlot I)) ⟨255⟩ ≠ ⟨0⟩ := by
              simpa [renounceRoleMaskedWord, renounceRoleStorageWord, evmS, initState,
                Stele.EVM.storageLoad, State.lookupAccount] using! htargetNonzero
            by_cases hperm : I.perm = true
            · have hbody := accessControlRenounceRoleBodyReturns_write (fork := fork) (hperm := hperm) evmS I hsz68
                (by simp only [evmS, initState]; exact hwv) hcallerStele htargetStele
              exact (permSplit_true hperm (accessControlRenounceRoleX_write
                  (g := Sat256.ofUInt256 g) hsz68 hsize hbig hcanon hcaller htargetNonzero
                  hreach))
                |>.reEquivExecutionGen hcode hd hdec hbody
                  (by
                    simp [renounceRolePostState, renounceRolePostMap, evmS, initState,
                      storageStore_accountMap, Stele.EVM.storageLoad, State.lookupAccount,
                      Account.lookupStorage, renounceRoleStorageWord])
                  (returnEquiv.fallthrough rfl rfl (by
                simp [renounceRoleTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
            · have hpf : I.perm = false := by simpa using hperm
              have hbody := accessControlRenounceRoleBodyStatic (fork := fork) evmS I hsz68
                (by simp only [evmS, initState]; exact hwv) hcallerStele htargetStele
                (by simp only [evmS, initState]; exact hpf)
              exact (permSplit_false hpf (accessControlRenounceRoleX_write
                  (g := Sat256.ofUInt256 g) hsz68 hsize hbig hcanon hcaller htargetNonzero
                  hreach))
                |>.reEquivStaticHalt hcode hd hdec hbody
        · have hcallerStele :
              AccountAddress.ofNat (renounceRoleCallerWord I).toNat ≠ evmS.executionEnv.source := by
            simpa [evmS, initState] using hcaller
          have hbody := accessControlRenounceRoleBodyReverts_caller (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv) hcallerStele
          exact (accessControlRenounceRoleX_caller_revert (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanon hcaller hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := accessControlDecode_renounceRole_none_noncanon_caller
          (I := I) hsz68 hbig hcanon
        have hnc : UInt256.eq (renounceRoleCallerWord I)
            (UInt256.land (renounceRoleCallerWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
        exact (accessControlRenounceRoleX_noncanon_caller (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := accessControlDecode_renounceRole_none_huge (I := I) hbigge
      exact (accessControlRenounceRoleX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := accessControlDecode_renounceRole_none_short (I := I) hsz4 hshort
    exact (accessControlRenounceRoleX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.AccessControl
