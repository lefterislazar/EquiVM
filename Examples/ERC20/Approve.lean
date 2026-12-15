import Reasoning.Storage
import Examples.ERC20.Allowance
import Examples.ERC20.Storage

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace ERC20

/-! ## ABI decode and source-level body for `approve(address,uint256)` -/

/-- The raw ABI word for `approve`'s `spender` argument. -/
abbrev approveSpenderWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `approve`'s `value` argument. -/
abbrev approveValueWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

abbrev approveSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (approveSpenderWord I).toNat)

abbrev approveValueValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (approveValueWord I).toNat)

abbrev approveStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "spender" (approveSpenderValue I)).insert "value" (approveValueValue I)

def approveSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot (.address evm.executionEnv.source)
    (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))

def approveSlotI (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot (.address I.source)
    (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))

def approvePostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (approveSlot evm I) (approveValueWord I)

theorem erc20Decode_approve_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (approveSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = some (approveStore I) := by
  show decodeCalldata ["spender", "value"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, approveStore, approveSpenderValue, approveValueValue,
    approveSpenderWord, approveValueWord, calldataWord]
    using! decodeCalldata_addr_uint256_ok
      (cd := I.calldata) (x := "spender") (y := "value") hsz68 hbig hcanon

theorem erc20Decode_approve_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_addr_uint256_none_short
      (cd := I.calldata) (x := "spender") (y := "value") hsz4 hshort

theorem erc20Decode_approve_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (approveSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, approveSpenderWord]
    using! decodeCalldata_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "spender") (y := "value") hsz68 hbig hnc

theorem erc20Decode_approve_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldata_addr_uint256_none_huge
      (cd := I.calldata) (x := "spender") (y := "value") hbig

theorem approveStore_spender (I : ExecutionEnv) :
    (approveStore I).get? "spender" = some (approveSpenderValue I) := by
  rw [approveStore, store_get_ne _ _ (by decide), store_get_self]

theorem approveStore_value (I : ExecutionEnv) :
    (approveStore I).get? "value" = some (approveValueValue I) := by
  rw [approveStore, store_get_self]

theorem approveStore_allowance (I : ExecutionEnv) :
    (approveStore I).get? "allowance" = none := by
  rw [approveStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_approve_spender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := approveStore I } evm
      (.var "spender") = .ok (approveSpenderValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_spender]

theorem evalExpr_approve_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := approveStore I } evm
      (.var "value") = .ok (approveValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_value]

/-- The `Approval(msg.sender, spender, value)` event arguments evaluate. -/
theorem evalExprs_approve_event (evm : EVM.State) (I : ExecutionEnv) :
    evalExprs? erc20Config { contract := erc20Contract, locals := approveStore I } evm
      [sender, .var "spender", .var "value"]
      = .ok [.address evm.executionEnv.source, approveSpenderValue I, approveValueValue I] := by
  simp [evalExprs?, evalExpr_approve_spender, evalExpr_approve_value, sender, evalExpr?, envValue,
    EvalResult.bind, bind, pure]

def approveEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "allowance",
    steps := [.mindex (.address evm.executionEnv.source),
      .mindex (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))] }

theorem evalStorageRef_approve_allowance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config { contract := erc20Contract, locals := approveStore I } evm
      { base := "allowance", steps := [.mindex sender, .mindex (.var "spender")] } =
        EvalResult.ok (approveEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, sender, envValue, evalExpr_approve_spender,
    approveEvaledRef, approveSpenderValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

theorem approveAssign (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? erc20Config { contract := erc20Contract, locals := approveStore I } evm
      .storage (allowanceRef sender (.var "spender")) (approveValueValue I) =
        .ok ({ contract := erc20Contract, locals := approveStore I }, approvePostState evm I) := by
  simp only [allowanceRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := approveStore_allowance I)
      (her := evalStorageRef_approve_allowance evm I)
      (hty := by simp [storageTypeAt?, approveEvaledRef, erc20Contract, erc20StorageDecls,
                       uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_allowance (.address evm.executionEnv.source)
          (.address (AccountAddress.ofNat (approveSpenderWord I).toNat)))
  erw [storageLocStore_uint256]
  simp [approvePostState, approveSlot, approveEvaledRef]

theorem erc20ApproveBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (approveStore I) approveTransition.body
      (.returned { contract := erc20Contract, locals := approveStore I }
        (approvePostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr hperm) (evalExpr_approve_value evm I) (approveAssign evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit (by simpa [approvePostState] using hperm)
      (evalExprs_approve_event (approvePostState evm I) I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at its storage write. -/
theorem erc20ApproveBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (approveStore I) approveTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_approve_value evm I) (approveAssign evm I) hperm)

/-! ## EVM scratch memory and slot facts for `approve(address,uint256)` -/

abbrev approveOwnerWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

theorem approveOwnerWord_toNat (I : ExecutionEnv) :
    (approveOwnerWord I).toNat = I.source.val := by
  unfold approveOwnerWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem approveOwnerWord_canonical (I : ExecutionEnv) :
    (approveOwnerWord I).toNat < EVM.addressModulus := by
  rw [approveOwnerWord_toNat]
  change I.source.val < AccountAddress.size
  exact I.source.isLt

theorem approveOwner_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (approveOwnerWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [approveOwnerWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem allowanceInnerKeccakSlot_word (owner : UInt256)
    (hcanonOwner : owner.toNat < EVM.addressModulus) :
    allowanceInnerSlot owner =
      erc20AllowanceOwnerSlot (.address (AccountAddress.ofNat owner.toNat)) := by
  unfold allowanceInnerSlot
  rw [allowanceInnerHashMem_read0_64]
  unfold erc20AllowanceOwnerSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanonOwner]
  exact mappingSlot_single owner ⟨1⟩

/-- Approve stores the owner key at scratch offset `0x00` before it stores the allowance base slot. -/
def approveInnerOwnerMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32

theorem approveInnerOwnerMem_size (owner : UInt256) :
    (approveInnerOwnerMem owner).size = 96 := by
  unfold approveInnerOwnerMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem approveInnerOwnerMem_writeSlot (owner : UInt256) :
    (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (approveInnerOwnerMem owner) 32 32 =
      allowanceInnerHashMem owner := by
  unfold approveInnerOwnerMem allowanceInnerHashMem allowanceInnerBaseMem
  rw [write32_eq _ solcFreePtrMem 0 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have honeFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hownerFull, honeFull]
  have hsolc0 : solcFreePtrMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hsolc0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  have hleft0 :
      (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  rw [hleft0]
  have hleftTail :
      (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).extract 64
          (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).size =
        solcFreePtrMem.extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, solcFreePtrMem_size]
    rw [extract_extract_BA]
    rfl
  rw [hleftTail]
  have hrightZero :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨1⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hrightZero, ByteArray.empty_append]
  have hrightTail :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨1⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 32
        (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨1⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).size =
      UInt256.toByteArray (⟨1⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, solcFreePtrMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size])
  rw [hrightTail]
  exact ByteArray.append_assoc

/-- Approve stores the spender key at scratch offset `0x00` before replacing the inner base slot. -/
def approveOuterSpenderMem (owner spender : UInt256) : ByteArray :=
  (UInt256.toByteArray spender).write 0 (allowanceInnerHashMem owner) 0 32

theorem approveOuterSpenderMem_size (owner spender : UInt256) :
    (approveOuterSpenderMem owner spender).size = 96 := by
  unfold approveOuterSpenderMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [allowanceInnerHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, allowanceInnerHashMem_size, toByteArray_size]
  omega

theorem approveOuterSpenderMem_writeSlot (owner spender : UInt256) :
    (UInt256.toByteArray (allowanceInnerSlot owner)).write 0
        (approveOuterSpenderMem owner spender) 32 32 =
      allowanceOuterHashMem owner spender := by
  unfold approveOuterSpenderMem allowanceOuterHashMem allowanceOuterBaseMem
  rw [write32_eq _ (allowanceInnerHashMem owner) 0 (by rw [toByteArray_size])
      (by rw [allowanceInnerHashMem_size]; omega)]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, allowanceInnerHashMem_size, toByteArray_size]
    omega)]
  rw [write32_eq _ (allowanceInnerHashMem owner) 32 (by rw [toByteArray_size])
      (by rw [allowanceInnerHashMem_size]; omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, allowanceInnerHashMem_size, toByteArray_size]
    omega)]
  have hspenderFull : (UInt256.toByteArray spender).extract 0 32 = UInt256.toByteArray spender := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray spender).size ≤ 32
      rw [toByteArray_size])
  have hslotFull :
      (UInt256.toByteArray (allowanceInnerSlot owner)).extract 0 32 =
        UInt256.toByteArray (allowanceInnerSlot owner) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (allowanceInnerSlot owner)).size ≤ 32
      rw [toByteArray_size])
  rw [hspenderFull, hslotFull]
  have hbase0 : (allowanceInnerHashMem owner).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hbase0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, show 32 + 32 = 64 from rfl,
    allowanceInnerHashMem_size]
  have hleft0 :
      (UInt256.toByteArray spender ++ (allowanceInnerHashMem owner).extract 32 96).extract 0 32 =
        UInt256.toByteArray spender := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hspenderFull
  rw [hleft0]
  have hleftTail :
      (UInt256.toByteArray spender ++ (allowanceInnerHashMem owner).extract 32 96).extract 64
          (UInt256.toByteArray spender ++ (allowanceInnerHashMem owner).extract 32 96).size =
        (allowanceInnerHashMem owner).extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, allowanceInnerHashMem_size]
    rw [extract_extract_BA]
    rfl
  rw [hleftTail]
  have hrightZero :
      ((allowanceInnerHashMem owner).extract 0 32 ++
          UInt256.toByteArray (allowanceInnerSlot owner) ++
          (allowanceInnerHashMem owner).extract 64 96).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hrightZero, ByteArray.empty_append]
  have hrightTail :
      ((allowanceInnerHashMem owner).extract 0 32 ++
          UInt256.toByteArray (allowanceInnerSlot owner) ++
          (allowanceInnerHashMem owner).extract 64 96).extract 32
        ((allowanceInnerHashMem owner).extract 0 32 ++
          UInt256.toByteArray (allowanceInnerSlot owner) ++
          (allowanceInnerHashMem owner).extract 64 96).size =
      UInt256.toByteArray (allowanceInnerSlot owner) ++
        (allowanceInnerHashMem owner).extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, allowanceInnerHashMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, allowanceInnerHashMem_size])
  rw [hrightTail]
  exact ByteArray.append_assoc

theorem allowanceOuterKeccakSlot_word (owner spender : UInt256)
    (hcanonOwner : owner.toNat < EVM.addressModulus)
    (hcanonSpender : spender.toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((allowanceOuterHashMem owner spender).readWithPadding 0 64)))
      =
        erc20AllowanceSlot (.address (AccountAddress.ofNat owner.toNat))
          (.address (AccountAddress.ofNat spender.toNat)) := by
  rw [allowanceOuterHashMem_read0_64, allowanceInnerKeccakSlot_word owner hcanonOwner]
  unfold erc20AllowanceSlot erc20AllowanceOwnerSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanonOwner,
    keyValueToWord_address_of_canonical _ hcanonSpender]
  exact mappingSlot_single spender (erc20MappingSlot owner ⟨1⟩)

theorem approveOuterKeccakSlot (I : ExecutionEnv)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((allowanceOuterHashMem (approveOwnerWord I) (approveSpenderWord I))
          |>.readWithPadding 0 64)))
      = approveSlotI I := by
  have howner := approveOwnerWord_canonical I
  rw [allowanceOuterKeccakSlot_word (approveOwnerWord I) (approveSpenderWord I)
    howner hcanonSpender]
  unfold approveSlotI
  rw [approveOwner_ofNat]

/-! ## EVM trace for `approve(address,uint256)` -/

def approveApprovalTopic : UInt256 :=
  ⟨0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925⟩

/-- Wrapper pc 100 sets up calldata bounds for `approve(address,uint256)` and jumps to the
    `(address,uint256)` tuple decoder at pc 1945. -/
theorem erc20ApproveX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1945⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨121⟩, ⟨126⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := hreach
  have rd' := erc20Blocks.erc20_block_100 (by rd_stack) rd
  simp only [rd_block] at rd'
  rw [uadd_word_usub_ofNat_word (c := UInt256.ofNat 4)
    (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hsz4) hsize] at rd'
  exact ⟨_, _, rd'⟩

/-- The approve tuple decoder accepts two static words and jumps to the address decoder for
    the `spender` argument. -/
theorem erc20ApproveX_dec1874_spender {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨0⟩, UInt256.ofNat I.calldata.size, ⟨1980⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨121⟩, ⟨126⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  obtain ⟨k, C, rd⟩ := erc20ApproveX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) (by omega) hsize hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1967 (by rd_stack)
    (erc20Blocks.erc20_block_1945_taken (by rd_stack) (by erw [hslt]; decide) rd)⟩

/-- The `spender` address decode (success): one application of the shared `RD.erc20DecodeAddrOk`
    routine. -/
theorem erc20ApproveX_dec1980 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1980⟩
        [approveSpenderWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨121⟩, ⟨126⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20ApproveX_dec1874_spender
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrOk rd hcanonSpender (by jump_dest) (by evm_ov)

theorem erc20ApproveX_dec1925_value {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1925⟩
        [⟨4⟩ + ⟨32⟩, UInt256.ofNat I.calldata.size, ⟨1997⟩, ⟨32⟩, ⟨0⟩,
          approveSpenderWord I, ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨121⟩, ⟨126⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20ApproveX_dec1980
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonSpender hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1980 (by rd_stack) rd⟩

theorem erc20ApproveX_dec1903_value {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1903⟩
        [approveValueWord I, ⟨1939⟩, approveValueWord I, ⟨4⟩ + ⟨32⟩,
          UInt256.ofNat I.calldata.size, ⟨1997⟩, ⟨32⟩, ⟨0⟩, approveSpenderWord I,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨121⟩, ⟨126⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20ApproveX_dec1925_value
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonSpender hreach
  exact ⟨_, _, erc20Blocks.erc20_block_1925 (by rd_stack) rd⟩

open erc20Blocks in
theorem erc20ApproveX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨370⟩
        [approveValueWord I, approveSpenderWord I, ⟨126⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, r0⟩ := erc20ApproveX_dec1903_value
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonSpender hreach
  have r1 := erc20_block_1903 (by rd_stack) r0
  have r2 := erc20_block_1894 (by rd_stack) (by jump_dest) r1
  have r3 := erc20_block_1912_taken (by rd_stack)
    (by erw [uInt256_eq_self (approveValueWord I)]; decide) r2
  have r4 := erc20_block_1922 (by rd_stack) (by jump_dest) r3
  have r5 := erc20_block_1939 (by rd_stack) (by jump_dest) r4
  have r6 := erc20_block_1997 (by rd_stack) (by jump_dest) r5
  exact ⟨_, _, erc20_block_121 (by rd_stack) r6⟩

/-- The approve body (pc 370) up to its allowance `SSTORE`, which halts in static mode: the
    steps of the generated summary `erc20_block_370`, ending in `RD.sstoreStatic`. -/
theorem erc20ApproveStatic370 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256}
    {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork erc20Bytecode ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: R) mem aw rdata σ k C) :
    RDstatic fork erc20Bytecode g s0 := by
  let r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code (t := 370) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d6.head (by evm_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d8.head (by evm_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 32) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genKeccak256 r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d23.head (by evm_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d25.head (by evm_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 32) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genKeccak256 r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  exact RD.sstoreStatic r40 hperm d40.head (by evm_ov)

/-- In static mode the run halts at the allowance `SSTORE`. -/
theorem erc20ApproveX_static {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpf : I.perm = false)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20ApproveX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonSpender hreach
  exact erc20ApproveStatic370 (by rd_stack) hpf rd

open erc20Blocks in
theorem erc20X_approve {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc20Bytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ (approveSlotI I) (approveValueWord I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨k, C, r0⟩ := erc20ApproveX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonSpender hreach
  have hownerCleanL : UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
      (approveOwnerWord I) = approveOwnerWord I :=
    solcAddrMask_clean_left (approveOwnerWord_canonical I)
  have hspenderCleanL :
      UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975)
        (approveSpenderWord I) = approveSpenderWord I :=
    solcAddrMask_clean_left hcanonSpender
  have hinner : (UInt256.ofNat 1).toByteArray.write 0
      ((approveOwnerWord I).toByteArray.write 0 solcFreePtrMem 0 32) 32 32
      = allowanceInnerHashMem (approveOwnerWord I) :=
    approveInnerOwnerMem_writeSlot _
  have hinnerSlot : keccakWord ⟨0⟩ (UInt256.ofNat 64) (allowanceInnerHashMem (approveOwnerWord I))
      = allowanceInnerSlot (approveOwnerWord I) := rfl
  have houter : (allowanceInnerSlot (approveOwnerWord I)).toByteArray.write 0
      ((approveSpenderWord I).toByteArray.write 0 (allowanceInnerHashMem (approveOwnerWord I)) 0 32)
      32 32 = allowanceOuterHashMem (approveOwnerWord I) (approveSpenderWord I) :=
    approveOuterSpenderMem_writeSlot _ _
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64)
      (allowanceOuterHashMem (approveOwnerWord I) (approveSpenderWord I)) = approveSlotI I :=
    approveOuterKeccakSlot I hcanonSpender
  have hml : memLoad (UInt256.ofNat 64)
      (allowanceOuterHashMem (approveOwnerWord I) (approveSpenderWord I)) = ⟨128⟩ :=
    memLoad64_of_read (by rw [allowanceOuterHashMem_size]; decide)
      (allowanceOuterHashMem_read64 _ _)
  obtain ⟨_, _, r1⟩ := erc20_block_370 (by rd_stack) hperm r0
  have r1 := r1.erc20Cast
    (stk' := [⟨128⟩, approveValueWord I, ⟨589⟩, approveApprovalTopic, approveOwnerWord I,
      approveSpenderWord I, ⟨0⟩, approveValueWord I, approveSpenderWord I, ⟨126⟩, sel])
    (mem' := allowanceOuterHashMem (approveOwnerWord I) (approveSpenderWord I))
    (acc' := sstoreAccountMap I.codeOwner σ (approveSlotI I) (approveValueWord I))
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hownerCleanL, hspenderCleanL,
          hinner, hinnerSlot, houter, hml]; rfl)
    (by simp only [rd_block, erc20_lit0, erc20_lit32', erc20_lit64, hownerCleanL, hspenderCleanL,
          hinner, hinnerSlot, houter])
    (by simp only [erc20_lit0, erc20_lit32', erc20_lit64, hownerCleanL, hspenderCleanL,
          hinner, hinnerSlot, houter, hk])
  obtain ⟨_, _, _, r2⟩ := erc20EncodeUint256 r1 (by jump_dest) (by simp)
  have r3 := erc20_block_589 (by rd_stack) hperm (by jump_dest) r2
  have r4 := erc20_block_126 (by rd_stack) r3
  obtain ⟨_, _, _, r5⟩ := erc20EncodeBool r4 (by jump_dest) (by simp)
  have r6 := erc20_block_139 (by rd_stack) r5
  have hw2 := erc20Write128 (approveValueWord I) (⟨128⟩ + ⟨0⟩) (by decide)
    (Or.inl (allowanceOuterHashMem_size (approveOwnerWord I) (approveSpenderWord I)))
    (allowanceOuterHashMem_read64 _ _)
  rw [memLoad64_of_read (by omega) hw2.2.1] at r6
  have hw3 := erc20Write128 (UInt256.isZero (UInt256.isZero (UInt256.ofNat 1))) (⟨128⟩ + ⟨0⟩)
    (by decide) (Or.inr hw2.1) hw2.2.1
  rw [erc20ReturnData _ hw3.1 hw3.2.1 hw3.2.2,
    show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ from by decide] at r6
  exact r6

/-! ## Decode-failure traces and top-level body theorem -/

theorem erc20ApproveX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_64 hsz4 hshort hsize
  obtain ⟨k, C, rd⟩ := erc20ApproveX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_1959 (by rd_stack)
    (erc20Blocks.erc20_block_1945_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20ApproveX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_64 hbig hsize
  obtain ⟨k, C, rd⟩ := erc20ApproveX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_1959 (by rd_stack)
    (erc20Blocks.erc20_block_1945_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20ApproveX_noncanon_spender {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (approveSpenderWord I)
      (UInt256.land (approveSpenderWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20ApproveX_dec1874_spender
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20ApproveSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_approve {cd : ByteArray}
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some approveTransition := by
  have hcd := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [transferTransition])
    (post := [transferFromTransition, balanceOfTransition,
      allowanceTransition, totalSupplyTransition])
    rfl rfl ?_ (by rw [selectorOf, erc20ApproveSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  rw [selectorOf, erc20TransferSelectorBytes, hcd]; decide

theorem erc20ApproveBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc20Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork erc20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨100⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork erc20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20ApproveSelector_size hsel
  have hd := erc20Dispatch_approve (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_approve_ok (I := I) hsz68 hbig hcanonSpender
        let evmS := initState σ (Sat256.ofUInt256 g) A I
        by_cases hperm : I.perm = true
        · have hbody := erc20ApproveBodyReturns (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv) hperm
          exact (erc20X_approve (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hperm hcanonSpender hreach)
            |>.reEquivExecutionGen hcode hd hdec hbody
              (by simp [evmS, approvePostState, approveSlot, approveSlotI, initState,
                storageStore_accountMap])
              (returnEquiv_of_encode boolTrueReturnEncoding)
        · have hpf : I.perm = false := by simpa using hperm
          have hbody := erc20ApproveBodyStatic (fork := fork) evmS I (by simp only [evmS, initState]; exact hwv)
            (by simp only [evmS, initState]; exact hpf)
          exact (erc20ApproveX_static (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hpf hcanonSpender hreach)
            |>.reEquivStaticHalt hcode hd hdec hbody
      · have hdec := erc20Decode_approve_none_noncanon (I := I) hsz68 hbig hcanonSpender
        have hnc : UInt256.eq (approveSpenderWord I)
            (UInt256.land (approveSpenderWord I) erc20AddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonSpender (solcAddrCanonical_of_clean he))
        exact (erc20ApproveX_noncanon_spender (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc20Decode_approve_none_huge (I := I) hbigge
      exact (erc20ApproveX_hugearg (g := Sat256.ofUInt256 g) hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc20Decode_approve_none_short (I := I) hsz4 hshort
    exact (erc20ApproveX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end ERC20
