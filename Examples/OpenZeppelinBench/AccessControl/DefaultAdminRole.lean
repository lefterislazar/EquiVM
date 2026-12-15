import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `DEFAULT_ADMIN_ROLE()` proof

The body is a zero-argument getter returning the constant zero `bytes32`.
-/

abbrev defaultAdminRoleWord : UInt256 :=
  ⟨0⟩

abbrev defaultAdminRoleValue : Value :=
  .fixedBytes bytes32Width (EVM.Word.toBytesBE defaultAdminRoleWord)

theorem defaultAdminRole_zeroBytes :
    (List.replicate 32 0 : List UInt8) = EVM.Word.toBytesBE defaultAdminRoleWord := by
  decide +kernel

theorem accessControlDefaultAdminRoleSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xa2, 0x17, 0xfd, 0xdf]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa2, 0x17, 0xfd, 0xdf]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_defaultAdminRole {cd : ByteArray}
    (hsel : ((⟨#[0xa2, 0x17, 0xfd, 0xdf]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some defaultAdminRoleTransition := by
  refine dispatchMsg_eq_some_of_split (pre := [])
    (post := [getRoleAdminTransition, grantRoleTransition, hasRoleTransition,
      renounceRoleTransition, revokeRoleTransition, supportsInterfaceTransition])
    rfl rfl ?_ (by rw [selectorOf, defaultAdminRoleSelectorBytes]; exact hsel)
  intro t ht
  simp at ht

theorem accessControlDecode_defaultAdminRole {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (defaultAdminRoleTransition.params.map Param.name)
      (transitionSignature defaultAdminRoleTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem accessControlDefaultAdminRoleBodyReturns (evm : EVM.State)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm ∅ defaultAdminRoleTransition.body
      (.returned { contract := contract, locals := ∅ } evm (some [defaultAdminRoleValue])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      rw [defaultAdminRoleValue, defaultAdminRole, defaultAdminRole_zeroBytes]
      simp [evalExpr?, pure])

open accessControlBenchBlocks in
/-- The getter (block 273) pushes the zero word and enters the `bytes32` return epilogue. -/
theorem accessControlX_defaultAdminRole {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨273⟩ [accessControlSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray defaultAdminRoleWord) := by
  obtain ⟨_, _, rd273⟩ := hreach
  exact acReturnWord200 (accessControlBench_block_273 (by rd_stack) rd273) acMem_free
    (by rd_stack)

theorem accessControlDefaultAdminRoleBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa2, 0x17, 0xfd, 0xdf]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨273⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := accessControlDefaultAdminRoleSelector_size hsel
  have hd := accessControlDispatch_defaultAdminRole (cd := I.calldata) (by
    simpa [selIs] using hsel)
  have hdec := accessControlDecode_defaultAdminRole (I := I) hsz
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        defaultAdminRoleTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [defaultAdminRoleValue])) := by
    exact accessControlDefaultAdminRoleBodyReturns
      (initState σ (Sat256.ofUInt256 g) A I)
      (by simp only [initState]; exact hwv)
  exact (accessControlX_defaultAdminRole (g := Sat256.ofUInt256 g) hreach)
    |>.reEquivExecution hcode hd hdec hbody
      (returnEquiv_of_encode (by
        simpa [bytes32] using! bytes32ReturnEncoding defaultAdminRoleWord))

end OpenZeppelinBench.AccessControl
