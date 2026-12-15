import Reasoning.Memory
import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `hasRole(bytes32,address)` proof

The external wrapper at pc 254, the shared decoder at pc 922 and the nested `_roles` mapping
read at pc 451.
-/

abbrev hasRoleRoleWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev hasRoleAccountWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev hasRoleRoleBytes (I : ExecutionEnv) : List UInt8 :=
  (I.calldata.toList.drop 4).take 32

abbrev hasRoleRoleValue (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width (hasRoleRoleBytes I)

abbrev hasRoleAccountValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (hasRoleAccountWord I).toNat)

abbrev hasRoleStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "role" (hasRoleRoleValue I)).insert "account" (hasRoleAccountValue I)

abbrev hasRoleRoleKey (I : ExecutionEnv) : KeyValue :=
  .fixedBytes bytes32Width (hasRoleRoleBytes I)

abbrev hasRoleAccountKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (hasRoleAccountWord I).toNat)

def hasRoleSlot (I : ExecutionEnv) : UInt256 :=
  roleHasRoleSlot (hasRoleRoleKey I) (hasRoleAccountKey I)

def hasRoleStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (hasRoleSlot I) ⟨0⟩)

abbrev hasRoleMaskedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (hasRoleStorageWord σ I) ⟨255⟩

abbrev hasRoleReturnWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.isZero (UInt256.isZero (hasRoleMaskedWord σ I))

theorem hasRoleSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x91, 0xd1, 0x48, 0x54]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x91, 0xd1, 0x48, 0x54]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_hasRole {cd : ByteArray}
    (hsel : ((⟨#[0x91, 0xd1, 0x48, 0x54]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some hasRoleTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x91, 0xd1, 0x48, 0x54]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [defaultAdminRoleTransition, getRoleAdminTransition, grantRoleTransition])
    (post := [renounceRoleTransition, revokeRoleTransition, supportsInterfaceTransition])
    rfl rfl ?_ (by rw [selectorOf, hasRoleSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, defaultAdminRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, getRoleAdminSelectorBytes, hcd]; decide
  · rw [selectorOf, grantRoleSelectorBytes, hcd]; decide

theorem accessControlDecode_hasRole_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (hasRoleAccountWord I).toNat < EVM.addressModulus) :
    decodeCalldata (hasRoleTransition.params.map Param.name)
      (transitionSignature hasRoleTransition).paramTypes I.calldata = some (hasRoleStore I) := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = some (hasRoleStore I)
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, hasRoleStore,
    hasRoleRoleValue, hasRoleRoleBytes, hasRoleAccountValue, hasRoleAccountWord]
    using decodeCalldata_bytes32_address_ok (cd := I.calldata) (x := "role")
      (y := "account") hsz68 hbig hcanonAccount

theorem accessControlDecode_hasRole_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (hasRoleTransition.params.map Param.name)
      (transitionSignature hasRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_short (cd := I.calldata) (x := "role")
      (y := "account") hsz4 hshort

theorem accessControlDecode_hasRole_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (hasRoleTransition.params.map Param.name)
      (transitionSignature hasRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_address_none_huge (cd := I.calldata) (x := "role")
      (y := "account") hbig

theorem accessControlDecode_hasRole_none_noncanon_account {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncAccount : ¬ (hasRoleAccountWord I).toNat < EVM.addressModulus) :
    decodeCalldata (hasRoleTransition.params.map Param.name)
      (transitionSignature hasRoleTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role", "account"] [bytes32, addr] I.calldata = none
  simpa [bytes32, bytes32Width, addr, abiBytes32, abiBytes32Width, hasRoleAccountWord]
    using decodeCalldata_bytes32_address_none_noncanon (cd := I.calldata) (x := "role")
      (y := "account") hsz68 hbig hncAccount

theorem hasRoleStore_role (I : ExecutionEnv) :
    (hasRoleStore I).get? "role" = some (hasRoleRoleValue I) := by
  rw [hasRoleStore, store_get_ne _ _ (by decide), store_get_self]

theorem hasRoleStore_account (I : ExecutionEnv) :
    (hasRoleStore I).get? "account" = some (hasRoleAccountValue I) := by
  rw [hasRoleStore, store_get_self]

theorem hasRoleStore_role_getElem? (I : ExecutionEnv) :
    (hasRoleStore I)["role"]? = some (hasRoleRoleValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, hasRoleStore_role]

theorem hasRoleStore_account_getElem? (I : ExecutionEnv) :
    (hasRoleStore I)["account"]? = some (hasRoleAccountValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, hasRoleStore_account]

theorem hasRoleStore_roles (I : ExecutionEnv) :
    (hasRoleStore I).get? "_roles" = none := by
  rw [hasRoleStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

def hasRoleEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles",
    steps := [.mindex (hasRoleRoleKey I), .field "hasRole", .mindex (hasRoleAccountKey I)] }

theorem evalStorageRef_hasRole (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalStorageRef config { contract := contract, locals := hasRoleStore I } evm
      (roleHasRoleRef (.var "role") (.var "account")) =
        EvalResult.ok (hasRoleEvaledRef I) := by
  have hgrole := hasRoleStore_role_getElem? I
  have hgaccount := hasRoleStore_account_getElem? I
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : (hasRoleRoleBytes I).length = 32 := by
    rw [hasRoleRoleBytes, List.length_take, List.length_drop, htlen]
    omega
  simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, roleHasRoleRef,
    hasRoleEvaledRef, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
    Std.HashMap.get?_eq_getElem?, hgrole, hgaccount, hasRoleRoleValue,
    hasRoleAccountValue, show bytes32Width = abiBytes32Width from rfl,
    valueToKey_bytes32_of_length hlen,
    valueToKey_address]
  rfl

theorem evalExpr_hasRole_storage (evm : EVM.State) (I : ExecutionEnv)
    (hsz68 : 68 ≤ I.calldata.size) :
    evalExpr? config { contract := contract, locals := hasRoleStore I } evm
      (.storage (roleHasRoleRef (.var "role") (.var "account"))) =
        .ok (wordToElem .bool
          (UInt256.land
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (hasRoleSlot I)) ⟨255⟩)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (hbase := by simpa [roleHasRoleRef] using hasRoleStore_roles I)
    (her := evalStorageRef_hasRole evm I hsz68)
    (hty := by
      simp [storageTypeAt?, hasRoleEvaledRef, contract, storageDecls, roleDataSt, boolSt,
        storageTypeStep?])
    (hloc := by
      show config.storageBackend.locate? (hasRoleEvaledRef I) =
        some (.leaf (boolLoc (hasRoleSlot I)))
      simpa [config, hasRoleEvaledRef, hasRoleSlot] using
        storageLayout_hasRole (hasRoleRoleKey I) (hasRoleAccountKey I))]
  rw [show boolLoc (hasRoleSlot I) = boolOffset0Loc (hasRoleSlot I) from rfl,
    storageLocLoad_bool_offset0 evm (hasRoleSlot I)]

theorem accessControlHasRoleBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) (hsz68 : 68 ≤ I.calldata.size) :
    ExecTransitionBody fork config contract evm (hasRoleStore I) hasRoleTransition.body
      (.returned { contract := contract, locals := hasRoleStore I } evm
        (some [(wordToElem .bool
          (UInt256.land
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (hasRoleSlot I)) ⟨255⟩))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      simpa [roleHasRoleRef] using evalExpr_hasRole_storage evm I hsz68)

theorem hasRoleRoleKeyValueToWord {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size) :
    keyValueToWord (hasRoleRoleKey I) = hasRoleRoleWord I := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : (hasRoleRoleBytes I).length = 32 := by
    rw [hasRoleRoleBytes, List.length_take, List.length_drop, htlen]
    omega
  simp [hasRoleRoleKey, keyValueToWord, bytes32Width, hasRoleRoleBytes, hlen]
  unfold hasRoleRoleWord calldataWord
  rw [uInt256OfByteArray_eq]
  apply congrArg UInt256.ofNat
  unfold fromByteArrayBigEndian
  rw [byteArray_toList_eq (I.calldata.readBytes 4 32),
    readBytes_at_toList I.calldata 4 (by omega) (by decide), ← byteArray_toList_eq I.calldata]


/-! ## EVM traces over the block summaries -/

open accessControlBenchBlocks in
/-- The external wrapper (block 254) enters the shared `(bytes32, address)` decoder. -/
theorem accessControlHasRoleX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨254⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 922)
        [UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 268, UInt256.ofNat 145,
          sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  exact ⟨_, _, accessControlBench_block_254 (by rd_stack) r⟩

open accessControlBenchBlocks in
theorem accessControlX_hasRole {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonAccount : (hasRoleAccountWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨254⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (hasRoleReturnWord σ I)) := by
  obtain ⟨_, _, r922⟩ := accessControlHasRoleX_toDecoder (σ := σ) (A := A) (g := g) (sel := sel)
    hreach
  obtain ⟨_, _, r268⟩ := acDecode922 r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize)
    hcanonAccount (by jump_dest) (by rd_stack)
  have r451 := accessControlBench_block_268 (by rd_stack) r268
  obtain ⟨_, _, _, _, hm, r145⟩ := acHasRole451 r451 acMem_free hcanonAccount (by jump_dest)
    (by rd_stack)
  have hw : hasRoleStorageWord σ I =
      acStore σ I.codeOwner (acRoleSlot (hasRoleRoleWord I) (hasRoleAccountWord I)) := by
    rw [hasRoleStorageWord, hasRoleSlot, acRoleSlot_eq (hasRoleRoleKeyValueToWord hsz68)
      (keyValueToWord_address_of_canonical _ hcanonAccount)]
    rfl
  rw [show hasRoleReturnWord σ I = UInt256.isZero (UInt256.isZero
      (UInt256.land (hasRoleStorageWord σ I) ⟨255⟩)) from rfl, hw]
  exact acReturnBool145 r145 hm (by rd_stack)

theorem accessControlHasRoleX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨254⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlHasRoleX_toDecoder (σ := σ) (A := A) (g := g) (sel := sel)
    hreach
  exact acDecode922Len r922 (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

theorem accessControlHasRoleX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨254⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlHasRoleX_toDecoder (σ := σ) (A := A) (g := g) (sel := sel)
    hreach
  exact acDecode922Len r922 (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

theorem accessControlHasRoleX_noncanon_account {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (hasRoleAccountWord I)
      (UInt256.land (hasRoleAccountWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨254⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r922⟩ := accessControlHasRoleX_toDecoder (σ := σ) (A := A) (g := g) (sel := sel)
    hreach
  exact acDecode922Noncanon r922 (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

theorem accessControlHasRoleBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x91, 0xd1, 0x48, 0x54]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨254⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := hasRoleSelector_size hsel
  have hd := accessControlDispatch_hasRole (cd := I.calldata) (by simpa [selIs] using hsel)
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonAccount : (hasRoleAccountWord I).toNat < EVM.addressModulus
      · have hdec := accessControlDecode_hasRole_ok (I := I) hsz68 hbig hcanonAccount
        have hbody :
            ExecTransitionBody fork config contract
              (initState σ (Sat256.ofUInt256 g) A I)
              (hasRoleStore I)
              hasRoleTransition.body
              (.returned { contract := contract, locals := hasRoleStore I }
                (initState σ (Sat256.ofUInt256 g) A I)
                (some [(wordToElem .bool (hasRoleMaskedWord σ I))])) := by
          simpa [hasRoleStorageWord, hasRoleMaskedWord, hasRoleSlot, initState,
            Stele.EVM.storageLoad, State.lookupAccount] using!
              accessControlHasRoleBodyReturns
                (initState σ (Sat256.ofUInt256 g) A I) I
                (by simp only [initState]; exact hwv) hsz68
        exact (accessControlX_hasRole (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hcanonAccount hreach)
          |>.reEquivExecution hcode hd hdec hbody
            (returnEquiv_of_encode (by
              simpa [hasRoleMaskedWord, hasRoleReturnWord] using!
                boolWordReturnEncoding (hasRoleStorageWord σ I)))
      · have hdec := accessControlDecode_hasRole_none_noncanon_account
          (I := I) hsz68 hbig hcanonAccount
        have hnc : UInt256.eq (hasRoleAccountWord I)
            (UInt256.land (hasRoleAccountWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonAccount (solcAddrCanonical_of_clean he))
        exact (accessControlHasRoleX_noncanon_account (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := accessControlDecode_hasRole_none_huge (I := I) hbigge
      exact (accessControlHasRoleX_hugearg (g := Sat256.ofUInt256 g) hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := accessControlDecode_hasRole_none_short (I := I) hsz4 hshort
    exact (accessControlHasRoleX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.AccessControl
