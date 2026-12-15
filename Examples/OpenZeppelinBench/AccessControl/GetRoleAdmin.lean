import Reasoning.WordArithmetic
import Reasoning.Memory
import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.ABI
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `getRoleAdmin(bytes32)` proof

The body decodes a single `bytes32`, reads `_roles[role].adminRole`, and returns the
full storage word.
-/

abbrev getRoleAdminRoleWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev getRoleAdminRoleBytes (I : ExecutionEnv) : List UInt8 :=
  (I.calldata.toList.drop 4).take 32

abbrev getRoleAdminRoleValue (I : ExecutionEnv) : Value :=
  .fixedBytes bytes32Width (getRoleAdminRoleBytes I)

abbrev getRoleAdminStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "role" (getRoleAdminRoleValue I)

abbrev getRoleAdminRoleKey (I : ExecutionEnv) : KeyValue :=
  .fixedBytes bytes32Width (getRoleAdminRoleBytes I)

def getRoleAdminEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_roles", steps := [.mindex (getRoleAdminRoleKey I), .field "adminRole"] }

def getRoleAdminSlot (I : ExecutionEnv) : UInt256 :=
  roleAdminSlot (getRoleAdminRoleKey I)

def getRoleAdminLoc (I : ExecutionEnv) : StorageLoc :=
  bytes32Loc (getRoleAdminSlot I)

def getRoleAdminWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (getRoleAdminSlot I) ⟨0⟩)

def getRoleAdminCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (getRoleAdminSlot I)

theorem getRoleAdminKeyValueToWord {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    keyValueToWord (getRoleAdminRoleKey I) = getRoleAdminRoleWord I := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : (getRoleAdminRoleBytes I).length = 32 := by
    rw [getRoleAdminRoleBytes, List.length_take, List.length_drop, htlen]
    omega
  simp [keyValueToWord, bytes32Width, getRoleAdminRoleBytes, hlen]
  unfold getRoleAdminRoleWord calldataWord
  rw [uInt256OfByteArray_eq]
  apply congrArg UInt256.ofNat
  unfold fromByteArrayBigEndian
  rw [byteArray_toList_eq (I.calldata.readBytes 4 32),
    readBytes_at_toList I.calldata 4 (by omega) (by decide)]
  rw [byteArray_toList_eq]


theorem accessControlGetRoleAdminSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x24, 0x8a, 0x9c, 0xa3]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x24, 0x8a, 0x9c, 0xa3]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_getRoleAdmin {cd : ByteArray}
    (hsel : ((⟨#[0x24, 0x8a, 0x9c, 0xa3]⟩ : ByteArray) == cd.extract 0 4) =
      true) :
    dispatchMsg contract cd = some getRoleAdminTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x24, 0x8a, 0x9c, 0xa3]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (pre := [defaultAdminRoleTransition])
    (post := [grantRoleTransition, hasRoleTransition, renounceRoleTransition,
      revokeRoleTransition, supportsInterfaceTransition])
    rfl rfl ?_ (by rw [selectorOf, getRoleAdminSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  rw [selectorOf, defaultAdminRoleSelectorBytes, hcd]
  decide

theorem accessControlDecode_getRoleAdmin_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4) :
    decodeCalldata (getRoleAdminTransition.params.map Param.name)
      (transitionSignature getRoleAdminTransition).paramTypes I.calldata =
        some (getRoleAdminStore I) := by
  show decodeCalldata ["role"] [bytes32] I.calldata = some (getRoleAdminStore I)
  simpa [bytes32, bytes32Width, abiBytes32, abiBytes32Width, getRoleAdminStore,
    getRoleAdminRoleValue, getRoleAdminRoleBytes]
    using decodeCalldata_bytes32_ok (cd := I.calldata) (x := "role") hsz36 hbig

theorem accessControlDecode_getRoleAdmin_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (getRoleAdminTransition.params.map Param.name)
      (transitionSignature getRoleAdminTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role"] [bytes32] I.calldata = none
  simpa [bytes32, bytes32Width, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_none_short (cd := I.calldata) (x := "role") hsz4 hshort

theorem accessControlDecode_getRoleAdmin_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (getRoleAdminTransition.params.map Param.name)
      (transitionSignature getRoleAdminTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["role"] [bytes32] I.calldata = none
  simpa [bytes32, bytes32Width, abiBytes32, abiBytes32Width]
    using decodeCalldata_bytes32_none_huge (cd := I.calldata) (x := "role") hbig

theorem accessControlGetRoleAdminBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) (hsz36 : 36 ≤ I.calldata.size) :
  ExecTransitionBody fork config contract evm (getRoleAdminStore I) getRoleAdminTransition.body
      (.returned { contract := contract, locals := getRoleAdminStore I } evm
        (some [(.fixedBytes bytes32Width
          (EVM.Word.toBytesBE (getRoleAdminCurrent evm I)))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      have her :
          evalStorageRef config { contract := contract, locals := getRoleAdminStore I } evm
            (roleAdminRef (.var "role")) = .ok (getRoleAdminEvaledRef I) := by
        have htlen : I.calldata.toList.length = I.calldata.size := by
          rw [byteArray_toList_eq, Array.length_toList]
          rfl
        have hlen : (getRoleAdminRoleBytes I).length = 32 := by
          rw [getRoleAdminRoleBytes, List.length_take, List.length_drop, htlen]
          omega
        simp [evalStorageRef, evalStorageRefStep, roleAdminRef, getRoleAdminStore,
          getRoleAdminRoleValue, getRoleAdminRoleKey, getRoleAdminEvaledRef,
          show bytes32Width = abiBytes32Width from rfl,
    valueToKey_bytes32_of_length hlen, EvalResult.bind,
          EvalResult.ofOption, bind, pure, evalExpr?]
      have hty :
          storageTypeAt? contract.storage (getRoleAdminEvaledRef I) =
            some (.elem (.bytes bytes32Width)) := by
        simp [getRoleAdminEvaledRef, storageTypeAt?, storageTypeStep?, contract, storageDecls,
          roleDataStruct, roleDataSt, bytes32St]
      have hloc :
          config.storageBackend.locate? (getRoleAdminEvaledRef I) =
            some (.leaf (getRoleAdminLoc I)) := by
        simpa [config, getRoleAdminEvaledRef, getRoleAdminLoc, getRoleAdminSlot] using
          storageLayout_adminRole (getRoleAdminRoleKey I)
      rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bytes bytes32Width)
        (hbase := by simp [getRoleAdminStore, roleAdminRef])
        (her := her) (hty := hty) (hloc := hloc)]
      rw [show storageLocLoad evm (getRoleAdminLoc I) =
          .fixedBytes bytes32Width
            (EVM.Word.toBytesBE (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
              (getRoleAdminSlot I))) by
        simpa [getRoleAdminLoc] using!
          accessControlStorageLocLoad_bytes32 evm (getRoleAdminSlot I)]
      simp [getRoleAdminCurrent])

/-! ## EVM traces over the block summaries -/

open accessControlBenchBlocks in
/-- The external wrapper (block 166) enters the `bytes32` decoder at pc 899. -/
theorem accessControlGetRoleAdminX_toDecoder {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨166⟩ [accessControlSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 899)
      [UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 180, UInt256.ofNat 200,
        accessControlSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd166⟩ := hreach
  exact ⟨_, _, accessControlBench_block_166 (by rd_stack) rd166⟩

open accessControlBenchBlocks in
theorem accessControlGetRoleAdminX_decodeRevert {σ A I} {g : Sat256}
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨166⟩ [accessControlSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd899⟩ := accessControlGetRoleAdminX_toDecoder
    (σ := σ) (A := A) (g := g) hreach
  exact accessControlBench_block_912 (by rd_stack)
    (accessControlBench_block_899_fallthrough (by rd_stack) (by erw [hslt]; decide) rd899)

open accessControlBenchBlocks in
/-- The decoder (blocks 899, 915), the `_roles[role].adminRole` load (block 180) and the
    `bytes32` return epilogue. -/
theorem accessControlGetRoleAdminX {σ A I} {g : Sat256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨166⟩ [accessControlSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (getRoleAdminWord σ I)) := by
  obtain ⟨_, _, rd899⟩ := accessControlGetRoleAdminX_toDecoder
    (σ := σ) (A := A) (g := g) hreach
  have rd915 := accessControlBench_block_899_taken (by rd_stack)
    (by erw [solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize]; decide) rd899
  have rd180 := accessControlBench_block_915 (by rd_stack) (by jump_dest) rd915
  obtain ⟨_, _, rd200⟩ := accessControlBench_block_180 (by rd_stack) (by jump_dest) rd180
  have rd200 := rd200.acCast
    (stk' := [acStore σ I.codeOwner (acAdminSlot (getRoleAdminRoleWord I)),
      accessControlSelWord I])
    (by simp only [rd_block]; rw [acKeccak2]; rfl) rfl rfl
  have hw : getRoleAdminWord σ I =
      acStore σ I.codeOwner (acAdminSlot (getRoleAdminRoleWord I)) := by
    rw [getRoleAdminWord, getRoleAdminSlot, acAdminSlot_eq (getRoleAdminKeyValueToWord hsz36)]
    rfl
  rw [hw]
  exact acReturnWord200 rd200 (acMem_two acMem_free _ _) (by rd_stack)

theorem accessControlGetRoleAdminBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x24, 0x8a, 0x9c, 0xa3]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨166⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := accessControlGetRoleAdminSelector_size hsel
  have hd := accessControlDispatch_getRoleAdmin (cd := I.calldata) (by
    simpa [selIs] using hsel)
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · have hdec := accessControlDecode_getRoleAdmin_ok (I := I) hsz36 hbig
      have hbody :
          ExecTransitionBody fork config contract
            (initState σ (Sat256.ofUInt256 g) A I)
            (getRoleAdminStore I) getRoleAdminTransition.body
            (.returned { contract := contract, locals := getRoleAdminStore I }
              (initState σ (Sat256.ofUInt256 g) A I)
              (some [(.fixedBytes bytes32Width
                (EVM.Word.toBytesBE (getRoleAdminWord σ I)))])) := by
        simpa [getRoleAdminCurrent, getRoleAdminWord, initState, Stele.EVM.storageLoad,
          State.lookupAccount] using!
          accessControlGetRoleAdminBodyReturns
            (initState σ (Sat256.ofUInt256 g) A I) I
            (by simp only [initState]; exact hwv) hsz36
      exact (accessControlGetRoleAdminX (g := Sat256.ofUInt256 g) hsz36 hsize hbig hreach)
        |>.reEquivExecution hcode hd hdec hbody
          (returnEquiv_of_encode (abit := bytes32)
            (rv := .fixedBytes bytes32Width (EVM.Word.toBytesBE (getRoleAdminWord σ I)))
            (o := UInt256.toByteArray (getRoleAdminWord σ I))
            (by simpa [bytes32, bytes32Width] using
              bytes32ReturnEncoding (getRoleAdminWord σ I)))
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := accessControlDecode_getRoleAdmin_none_huge (I := I) hbigge
      have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
        solcDecodeLenCheckHuge_4_32 hbigge hsize
      exact (accessControlGetRoleAdminX_decodeRevert (g := Sat256.ofUInt256 g) hslt hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec := accessControlDecode_getRoleAdmin_none_short (I := I) hsz4 hshort
    have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
      solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
    exact (accessControlGetRoleAdminX_decodeRevert (g := Sat256.ofUInt256 g) hslt hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.AccessControl
