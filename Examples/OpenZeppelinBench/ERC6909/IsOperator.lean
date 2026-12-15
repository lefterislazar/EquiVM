import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Examples.OpenZeppelinBench.Pausable.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ABI decode and source-level body for `isOperator(address,address)` -/

/-- The raw ABI word for `isOperator`'s `owner` argument. -/
abbrev isOperatorOwnerWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `isOperator`'s `spender` argument. -/
abbrev isOperatorSpenderWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

abbrev isOperatorOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (isOperatorOwnerWord I).toNat)

abbrev isOperatorSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (isOperatorSpenderWord I).toNat)

abbrev isOperatorStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "owner" (isOperatorOwnerValue I)).insert "spender"
    (isOperatorSpenderValue I)

def isOperatorSlot (I : ExecutionEnv) : UInt256 :=
  operatorApprovalSlot
    (.address (AccountAddress.ofNat (isOperatorOwnerWord I).toNat))
    (.address (AccountAddress.ofNat (isOperatorSpenderWord I).toNat))

def isOperatorStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (isOperatorSlot I) ⟨0⟩)

abbrev isOperatorMaskedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (isOperatorStorageWord σ I) ⟨255⟩

abbrev isOperatorReturnWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.isZero (UInt256.isZero (isOperatorMaskedWord σ I))

theorem erc6909Decode_isOperator_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (isOperatorOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (isOperatorSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (isOperatorTransition.params.map Param.name)
      (transitionSignature isOperatorTransition).paramTypes I.calldata =
        some (isOperatorStore I) := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = _
  simpa [isOperatorStore, isOperatorOwnerValue, isOperatorSpenderValue, isOperatorOwnerWord,
    isOperatorSpenderWord, calldataWord]
    using! decodeCalldata_address_address_ok (cd := I.calldata) (x := "owner") (y := "spender")
      hsz68 hbig hcanonOwner hcanonSpender

theorem erc6909Decode_isOperator_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (isOperatorTransition.params.map Param.name)
      (transitionSignature isOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_address_none_short
    (cd := I.calldata) (x := "owner") (y := "spender") hsz4 hshort

theorem erc6909Decode_isOperator_none_noncanon_owner {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncOwner : ¬ (isOperatorOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (isOperatorTransition.params.map Param.name)
      (transitionSignature isOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr, isOperatorOwnerWord, calldataWord]
    using decodeCalldata_address_address_none_noncanon0
      (cd := I.calldata) (x := "owner") (y := "spender") hsz68 hbig hncOwner

theorem erc6909Decode_isOperator_none_noncanon_spender {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (isOperatorOwnerWord I).toNat < EVM.addressModulus)
    (hncSpender : ¬ (isOperatorSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (isOperatorTransition.params.map Param.name)
      (transitionSignature isOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr, isOperatorOwnerWord, isOperatorSpenderWord, calldataWord]
    using decodeCalldata_address_address_none_noncanon1
      (cd := I.calldata) (x := "owner") (y := "spender")
      hsz68 hbig hcanonOwner hncSpender

theorem erc6909Decode_isOperator_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (isOperatorTransition.params.map Param.name)
      (transitionSignature isOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_address_none_huge
    (cd := I.calldata) (x := "owner") (y := "spender") hbig

theorem isOperatorStore_owner (I : ExecutionEnv) :
    (isOperatorStore I).get? "owner" = some (isOperatorOwnerValue I) := by
  rw [isOperatorStore, store_get_ne _ _ (by decide), store_get_self]

theorem isOperatorStore_spender (I : ExecutionEnv) :
    (isOperatorStore I).get? "spender" = some (isOperatorSpenderValue I) := by
  rw [isOperatorStore, store_get_self]

theorem isOperatorStore_owner_getElem? (I : ExecutionEnv) :
    (isOperatorStore I)["owner"]? = some (isOperatorOwnerValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, isOperatorStore_owner]

theorem isOperatorStore_spender_getElem? (I : ExecutionEnv) :
    (isOperatorStore I)["spender"]? = some (isOperatorSpenderValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, isOperatorStore_spender]

theorem isOperatorStore_operatorApprovals (I : ExecutionEnv) :
    (isOperatorStore I).get? "_operatorApprovals" = none := by
  rw [isOperatorStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_isOperator_storage (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := isOperatorStore I } evm
      (.storage (operatorApprovalRef (.var "owner") (.var "spender"))) =
        .ok (wordToElem .bool
          (UInt256.land
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (isOperatorSlot I)) ⟨255⟩)) := by
  have hgowner := isOperatorStore_owner_getElem? I
  have hgspender := isOperatorStore_spender_getElem? I
  have her : evalStorageRef config { contract := contract, locals := isOperatorStore I }
      evm (operatorApprovalRef (.var "owner") (.var "spender")) =
      .ok { base := "_operatorApprovals",
            steps := [.mindex (.address (AccountAddress.ofNat (isOperatorOwnerWord I).toNat)),
                      .mindex (.address (AccountAddress.ofNat (isOperatorSpenderWord I).toNat))] } := by
    simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, operatorApprovalRef,
      evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure, valueToKey?,
      Std.HashMap.get?_eq_getElem?, hgowner, hgspender, isOperatorOwnerValue,
      isOperatorSpenderValue]
  have hty : storageTypeAt? contract.storage
      { base := "_operatorApprovals",
        steps := [.mindex (.address (AccountAddress.ofNat (isOperatorOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (isOperatorSpenderWord I).toNat))] } =
      some (.elem .bool) := by
    simp [storageTypeAt?, contract, storageDecls, boolSt, storageTypeStep?]
  have hloc : config.storageBackend.locate?
      { base := "_operatorApprovals",
        steps := [.mindex (.address (AccountAddress.ofNat (isOperatorOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (isOperatorSpenderWord I).toNat))] }
      = some (.leaf (boolLoc (isOperatorSlot I))) := by
    simpa [config, isOperatorSlot] using
      storageLayout_operatorApproval
        (.address (AccountAddress.ofNat (isOperatorOwnerWord I).toNat))
        (.address (AccountAddress.ofNat (isOperatorSpenderWord I).toNat))
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
    (hbase := isOperatorStore_operatorApprovals I)
    (her := her) (hty := hty) (hloc := hloc)]
  simpa [boolLoc, boolOffset0Loc] using storageLocLoad_bool_offset0 evm (isOperatorSlot I)

theorem erc6909IsOperatorBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (isOperatorStore I) isOperatorTransition.body
      (.returned { contract := contract, locals := isOperatorStore I } evm
        (some [(wordToElem .bool
          (UInt256.land
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (isOperatorSlot I)) ⟨255⟩))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      simpa [operatorApprovalRef] using evalExpr_isOperator_storage evm I)

/-! ## EVM traces over the block summaries -/

theorem isOperatorOwnerWord_eq (I : ExecutionEnv) :
    isOperatorOwnerWord I = calldataWord I.calldata 4 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32) = _
  rw [show (⟨4⟩ + ⟨0⟩ : UInt256).toNat = 4 by decide]

theorem isOperatorSpenderWord_eq (I : ExecutionEnv) :
    isOperatorSpenderWord I = calldataWord I.calldata 36 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32) = _
  rw [show (⟨4⟩ + ⟨32⟩ : UInt256).toNat = 36 by decide]

theorem isOperatorStorageWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hcanonOwner : (isOperatorOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (isOperatorSpenderWord I).toNat < EVM.addressModulus) :
    isOperatorStorageWord σ I = erc6909Store σ I.codeOwner
      (mapSlot (calldataWord I.calldata 36) (mapSlot (calldataWord I.calldata 4) ⟨1⟩)) := by
  rw [isOperatorStorageWord, isOperatorSlot, operatorApprovalSlot,
    keyValueToWord_address_of_canonical _ hcanonOwner,
    keyValueToWord_address_of_canonical _ hcanonSpender, isOperatorOwnerWord_eq,
    isOperatorSpenderWord_eq]
  rfl

open erc6909BenchBlocks in
/-- `_operatorApprovals[owner][spender]` (block 343): returns the masked flag byte to `ret`. -/
theorem erc6909OperatorRead343 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {spender owner ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 343)
      (spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcanonOwner : owner.toNat < EVM.addressModulus)
    (hcanonSpender : spender.toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 8 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0 ret
      (UInt256.land (erc6909Store σ ee.codeOwner (mapSlot spender (mapSlot owner ⟨1⟩)))
        ⟨255⟩ :: R) mem' aw' rdata σ k' C' := by
  obtain ⟨_, _, r⟩ := erc6909Bench_block_343 (by rd_stack) hret h
  refine ⟨_, _, _, _, erc6909Mem_two (erc6909Mem_two hm _ _) _ _, r.e69Cast ?_ rfl rfl⟩
  simp only [rd_block]
  rw [erc6909AddrMask_left hcanonOwner, erc6909AddrMask_left hcanonSpender, erc6909Keccak2,
    erc6909Keccak2, u256_land_comm]
  rfl

open erc6909BenchBlocks in
theorem erc6909X_isOperator {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (isOperatorOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (isOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨329⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (isOperatorReturnWord σ I)) := by
  rw [isOperatorReturnWord, isOperatorMaskedWord,
    isOperatorStorageWord_eq hcanonOwner hcanonSpender]
  rw [isOperatorOwnerWord_eq] at hcanonOwner
  rw [isOperatorSpenderWord_eq] at hcanonSpender
  obtain ⟨_, _, r329⟩ := hreach
  obtain ⟨_, _, r343⟩ := erc6909Decode1905 (erc6909Bench_block_329 (by rd_stack) r329)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hcanonOwner hcanonSpender (by jump_dest)
    (by rd_stack)
  obtain ⟨_, _, _, _, hm, r193⟩ := erc6909OperatorRead343 r343 erc6909Mem_free hcanonOwner
    hcanonSpender (by jump_dest) (by rd_stack)
  exact erc6909ReturnBool193 r193 hm (by rd_stack)

/-! ## Decode-failure traces and top-level body theorem -/

open erc6909BenchBlocks in
theorem erc6909IsOperatorX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨329⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r329⟩ := hreach
  exact erc6909Decode1905Len (erc6909Bench_block_329 (by rd_stack) r329)
    (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909IsOperatorX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨329⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r329⟩ := hreach
  exact erc6909Decode1905Len (erc6909Bench_block_329 (by rd_stack) r329)
    (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909IsOperatorX_noncanon_owner {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (isOperatorOwnerWord I)
      (UInt256.land (isOperatorOwnerWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨329⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [isOperatorOwnerWord_eq] at hnc
  obtain ⟨_, _, r329⟩ := hreach
  exact erc6909Decode1905Noncanon0 (erc6909Bench_block_329 (by rd_stack) r329)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909IsOperatorX_noncanon_spender {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (isOperatorOwnerWord I).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (isOperatorSpenderWord I)
      (UInt256.land (isOperatorSpenderWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨329⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [isOperatorOwnerWord_eq] at hcanonOwner
  rw [isOperatorSpenderWord_eq] at hnc
  obtain ⟨_, _, r329⟩ := hreach
  exact erc6909Decode1905Noncanon1 (erc6909Bench_block_329 (by rd_stack) r329)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hcanonOwner hnc (by rd_stack)

theorem erc6909IsOperatorSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xb6, 0x36, 0x3c, 0xf2]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xb6, 0x36, 0x3c, 0xf2]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_isOperator {cd : ByteArray}
    (hsel : ((⟨#[0xb6, 0x36, 0x3c, 0xf2]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some isOperatorTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xb6, 0x36, 0x3c, 0xf2]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [allowanceTransition, approveTransition, balanceOfTransition])
    (post := [setOperatorTransition, supportsInterfaceTransition, transferTransition,
      transferFromTransition])
    rfl rfl ?_ (by rw [selectorOf, erc6909IsOperatorSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909BalanceOfSelectorBytes, hcd]; decide

theorem erc6909IsOperatorBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0xb6, 0x36, 0x3c, 0xf2]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨329⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := erc6909IsOperatorSelector_size hsel
  have hd := erc6909Dispatch_isOperator (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonOwner : (isOperatorOwnerWord I).toNat < EVM.addressModulus
      · by_cases hcanonSpender : (isOperatorSpenderWord I).toNat < EVM.addressModulus
        · have hdec := erc6909Decode_isOperator_ok (I := I) hsz68 hbig
            hcanonOwner hcanonSpender
          have hword : isOperatorStorageWord σ I = isOperatorStorageWord σ I := rfl
          have hbody :
              ExecTransitionBody fork config contract
                (initState σ (Sat256.ofUInt256 g) A I)
                (isOperatorStore I)
                isOperatorTransition.body
                (.returned { contract := contract, locals := isOperatorStore I }
                  (initState σ (Sat256.ofUInt256 g) A I)
                  (some [(wordToElem .bool
                    (UInt256.land (isOperatorStorageWord σ I) ⟨255⟩))])) := by
            simpa [isOperatorStorageWord, isOperatorSlot, initState, Stele.EVM.storageLoad,
              State.lookupAccount] using! erc6909IsOperatorBodyReturns
                (initState σ (Sat256.ofUInt256 g) A I) I
                (by simp only [initState]; exact hwv)
          exact (erc6909X_isOperator (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonOwner hcanonSpender hreach)
            |>.reEquivExecutionTransport hcode hd hdec hbody rfl
              (returnEquiv_of_encode (abit := boolTy)
                (rv := wordToElem .bool (UInt256.land (isOperatorStorageWord σ I) ⟨255⟩))
                (o := UInt256.toByteArray (isOperatorReturnWord σ I))
                (by simpa [boolTy, isOperatorReturnWord] using
                  boolWordReturnEncoding (isOperatorStorageWord σ I)))
        · have hdec := erc6909Decode_isOperator_none_noncanon_spender
            (I := I) hsz68 hbig hcanonOwner hcanonSpender
          have hnc : UInt256.eq (isOperatorSpenderWord I)
              (UInt256.land (isOperatorSpenderWord I) solcAddrMask) = ⟨0⟩ :=
            uInt256_eq_zero_of_ne (fun he => hcanonSpender (solcAddrCanonical_of_clean he))
          exact (erc6909IsOperatorX_noncanon_spender (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonOwner hnc hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      · have hdec := erc6909Decode_isOperator_none_noncanon_owner (I := I)
          hsz68 hbig hcanonOwner
        have hnc : UInt256.eq (isOperatorOwnerWord I)
            (UInt256.land (isOperatorOwnerWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonOwner (solcAddrCanonical_of_clean he))
        exact (erc6909IsOperatorX_noncanon_owner (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_isOperator_none_huge (I := I) hbigge
      exact (erc6909IsOperatorX_hugearg (g := Sat256.ofUInt256 g)
          hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc6909Decode_isOperator_none_short (I := I) hsz4 hshort
    exact (erc6909IsOperatorX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
