import Reasoning.WordArithmetic
import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Reasoning.ABIComposite
import Examples.OpenZeppelinBench.Pausable.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ABI decode and source-level body for `setOperator(address,bool)` -/

/-- The raw ABI word for `setOperator`'s `spender` argument. -/
abbrev setOperatorSpenderWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `setOperator`'s `approved` argument. -/
abbrev setOperatorApprovedWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

abbrev setOperatorSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (setOperatorSpenderWord I).toNat)

abbrev setOperatorApprovedValue (I : ExecutionEnv) : Value :=
  wordToElem .bool (setOperatorApprovedWord I)


abbrev setOperatorStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "spender" (setOperatorSpenderValue I)).insert "approved"
    (setOperatorApprovedValue I)

theorem erc6909Decode_setOperator_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩) :
    decodeCalldata (setOperatorTransition.params.map Param.name)
      (transitionSignature setOperatorTransition).paramTypes I.calldata =
        some (setOperatorStore I) := by
  show decodeCalldata ["spender", "approved"] [addr, boolTy] I.calldata =
    some (setOperatorStore I)
  simpa [addr, boolTy, setOperatorStore, setOperatorSpenderValue, setOperatorApprovedValue,
    setOperatorSpenderWord, setOperatorApprovedWord, calldataWord]
    using! decodeCalldata_addr_bool_ok
      (cd := I.calldata) (x := "spender") (y := "approved")
      hsz68 hbig (by simpa [setOperatorSpenderWord, calldataWord] using! hcanon)
      (by simpa [setOperatorApprovedWord, calldataWord] using! hbool)

theorem erc6909Decode_setOperator_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (setOperatorTransition.params.map Param.name)
      (transitionSignature setOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "approved"] [addr, boolTy] I.calldata = none
  simpa [addr, boolTy] using
    decodeCalldata_addr_bool_none_short
      (cd := I.calldata) (x := "spender") (y := "approved") hsz4 hshort

theorem erc6909Decode_setOperator_none_noncanon_spender {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (setOperatorSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (setOperatorTransition.params.map Param.name)
      (transitionSignature setOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "approved"] [addr, boolTy] I.calldata = none
  simpa [addr, boolTy, setOperatorSpenderWord, calldataWord] using
    decodeCalldata_addr_bool_none_noncanon_addr
      (cd := I.calldata) (x := "spender") (y := "approved")
      hsz68 hbig (by simpa [setOperatorSpenderWord, calldataWord] using! hnc)

theorem erc6909Decode_setOperator_none_noncanon_approved {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hnz : setOperatorApprovedWord I ≠ ⟨0⟩) (hno : setOperatorApprovedWord I ≠ ⟨1⟩) :
    decodeCalldata (setOperatorTransition.params.map Param.name)
      (transitionSignature setOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "approved"] [addr, boolTy] I.calldata = none
  simpa [addr, boolTy, setOperatorSpenderWord, setOperatorApprovedWord, calldataWord] using
    decodeCalldata_addr_bool_none_noncanon_bool
      (cd := I.calldata) (x := "spender") (y := "approved") hsz68 hbig
      (by simpa [setOperatorSpenderWord, calldataWord] using! hcanon)
      (by simpa [setOperatorApprovedWord, calldataWord] using! hnz)
      (by simpa [setOperatorApprovedWord, calldataWord] using! hno)

theorem erc6909Decode_setOperator_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (setOperatorTransition.params.map Param.name)
      (transitionSignature setOperatorTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "approved"] [addr, boolTy] I.calldata = none
  simpa [addr, boolTy] using
    decodeCalldata_addr_bool_none_huge
      (cd := I.calldata) (x := "spender") (y := "approved") hbig

abbrev setOperatorOwnerWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def setOperatorSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  operatorApprovalSlot (.address evm.executionEnv.source)
    (.address (AccountAddress.ofNat (setOperatorSpenderWord I).toNat))

def setOperatorSlotI (I : ExecutionEnv) : UInt256 :=
  operatorApprovalSlot (.address I.source)
    (.address (AccountAddress.ofNat (setOperatorSpenderWord I).toNat))

def setOperatorBoolWord (old approved : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot ⟨255⟩))
    (UInt256.isZero (UInt256.isZero approved))

def setOperatorPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (setOperatorSlot evm I)
    (setOperatorBoolWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (setOperatorSlot evm I))
      (setOperatorApprovedWord I))

theorem setOperatorOwnerWord_toNat (I : ExecutionEnv) :
    (setOperatorOwnerWord I).toNat = I.source.val := by
  unfold setOperatorOwnerWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem setOperatorOwnerWord_canonical (I : ExecutionEnv) :
    (setOperatorOwnerWord I).toNat < EVM.addressModulus := by
  rw [setOperatorOwnerWord_toNat]
  change I.source.val < AccountAddress.size
  exact I.source.isLt

theorem setOperatorOwner_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (setOperatorOwnerWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [setOperatorOwnerWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem setOperatorStore_spender (I : ExecutionEnv) :
    (setOperatorStore I).get? "spender" = some (setOperatorSpenderValue I) := by
  rw [setOperatorStore, store_get_ne _ _ (by decide), store_get_self]

theorem setOperatorStore_approved (I : ExecutionEnv) :
    (setOperatorStore I).get? "approved" = some (setOperatorApprovedValue I) := by
  rw [setOperatorStore, store_get_self]

theorem setOperatorStore_operatorApprovals (I : ExecutionEnv) :
    (setOperatorStore I).get? "_operatorApprovals" = none := by
  rw [setOperatorStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_setOperator_spender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := setOperatorStore I } evm
      (.var "spender") = .ok (setOperatorSpenderValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [setOperatorStore_spender]

theorem evalExpr_setOperator_approved (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := setOperatorStore I } evm
      (.var "approved") = .ok (setOperatorApprovedValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [setOperatorStore_approved]

theorem evalExpr_setOperator_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := setOperatorStore I } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_setOperator_zeroAddr (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := setOperatorStore I } evm zeroAddr =
      .ok (.address (AccountAddress.ofNat 0)) := by
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption, pure,
    bind]

def setOperatorEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_operatorApprovals",
    steps := [.mindex (.address evm.executionEnv.source),
      .mindex (.address (AccountAddress.ofNat (setOperatorSpenderWord I).toNat))] }

theorem evalStorageRef_setOperator_operatorApproval (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := setOperatorStore I } evm
      (operatorApprovalRef sender (.var "spender")) =
        EvalResult.ok (setOperatorEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, operatorApprovalRef, sender,
    envValue, evalExpr_setOperator_spender, setOperatorEvaledRef, setOperatorSpenderValue,
    valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalExpr?]

theorem setOperatorAssign (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := setOperatorStore I } evm
      .storage (operatorApprovalRef sender (.var "spender")) (setOperatorApprovedValue I) =
        .ok ({ contract := contract, locals := setOperatorStore I },
          setOperatorPostState evm I) := by
  apply assignStorageRef_storage_bool_word
      (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩)
      (er := setOperatorEvaledRef evm I) (ty := boolSt)
      (loc := boolLoc (setOperatorSlot evm I))
      (word := setOperatorApprovedWord I)
      (evm' := Stele.EVM.storageStore evm evm.executionEnv.codeOwner (setOperatorSlot evm I)
        (setOperatorBoolWord
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (setOperatorSlot evm I))
          (setOperatorApprovedWord I)))
      (hbase := by
        simpa [operatorApprovalRef] using setOperatorStore_operatorApprovals I)
      (her := evalStorageRef_setOperator_operatorApproval evm I)
      (hty := by
        simp [storageTypeAt?, setOperatorEvaledRef, contract, storageDecls, boolSt,
          storageTypeStep?])
      (hloc := by
        simp [config, setOperatorEvaledRef, setOperatorSlot])
      (hstore := by
        simpa [boolLoc, boolOffset0Loc, setOperatorBoolWord, setBoolOffset0Word] using
          storageLocStore_bool_word_offset0 evm (setOperatorSlot evm I)
            (setOperatorApprovedWord I))

theorem evalExpr_setOperator_sender_ne_zero_true (evm : EVM.State)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0) :
    evalExpr? config { contract := contract, locals := setOperatorStore evm.executionEnv } evm
      (.binary .ne sender zeroAddr) = .ok (.bool true) := by
  have hbeq :
      (Value.address evm.executionEnv.source == Value.address (AccountAddress.ofNat 0)) =
        false := by
    simp [BEq.beq, hsource]
  simp [evalExpr?, evalExpr_setOperator_sender, evalExpr_setOperator_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem evalExpr_setOperator_sender_ne_zero_false (evm : EVM.State)
    (hsource : evm.executionEnv.source = AccountAddress.ofNat 0) :
    evalExpr? config { contract := contract, locals := setOperatorStore evm.executionEnv } evm
      (.binary .ne sender zeroAddr) = .ok (.bool false) := by
  have hbeq :
      (Value.address evm.executionEnv.source == Value.address (AccountAddress.ofNat 0)) =
        true := by
    simp [BEq.beq, hsource]
  simp [evalExpr?, evalExpr_setOperator_sender, evalExpr_setOperator_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem evalExpr_setOperator_spender_ne_zero_true (evm : EVM.State) (I : ExecutionEnv)
    (hspender : AccountAddress.ofNat (setOperatorSpenderWord I).toNat ≠ AccountAddress.ofNat 0) :
    evalExpr? config { contract := contract, locals := setOperatorStore I } evm
      (.binary .ne (.var "spender") zeroAddr) = .ok (.bool true) := by
  have hbeq : (setOperatorSpenderValue I == Value.address (AccountAddress.ofNat 0)) = false := by
    simp [setOperatorSpenderValue, BEq.beq, hspender]
  simp [evalExpr?, evalExpr_setOperator_spender, evalExpr_setOperator_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem evalExpr_setOperator_spender_ne_zero_false (evm : EVM.State) (I : ExecutionEnv)
    (hspender : AccountAddress.ofNat (setOperatorSpenderWord I).toNat = AccountAddress.ofNat 0) :
    evalExpr? config { contract := contract, locals := setOperatorStore I } evm
      (.binary .ne (.var "spender") zeroAddr) = .ok (.bool false) := by
  have hbeq : (setOperatorSpenderValue I == Value.address (AccountAddress.ofNat 0)) = true := by
    simp [setOperatorSpenderValue, BEq.beq, hspender]
  simp [evalExpr?, evalExpr_setOperator_spender, evalExpr_setOperator_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem erc6909SetOperatorBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0)
    (hspender :
      AccountAddress.ofNat (setOperatorSpenderWord evm.executionEnv).toNat ≠
        AccountAddress.ofNat 0)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (setOperatorStore evm.executionEnv)
      setOperatorTransition.body
      (.returned { contract := contract, locals := setOperatorStore evm.executionEnv }
        (setOperatorPostState evm evm.executionEnv) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_setOperator_sender_ne_zero_true evm hsource)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_setOperator_spender_ne_zero_true evm evm.executionEnv hspender)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_setOperator_approved evm evm.executionEnv)
      (setOperatorAssign evm evm.executionEnv)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at the operator-flag write. -/
theorem erc6909SetOperatorBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0)
    (hspender :
      AccountAddress.ofNat (setOperatorSpenderWord evm.executionEnv).toNat ≠
        AccountAddress.ofNat 0)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (setOperatorStore evm.executionEnv)
      setOperatorTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_setOperator_sender_ne_zero_true evm hsource)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_setOperator_spender_ne_zero_true evm evm.executionEnv hspender)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_setOperator_approved evm evm.executionEnv)
      (setOperatorAssign evm evm.executionEnv) hperm)

theorem erc6909SetOperatorBodyReverts_sender (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source = AccountAddress.ofNat 0) :
    ExecTransitionBody fork config contract evm (setOperatorStore evm.executionEnv)
      setOperatorTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_setOperator_sender_ne_zero_false evm hsource))

theorem erc6909SetOperatorBodyReverts_spender (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0)
    (hspender :
      AccountAddress.ofNat (setOperatorSpenderWord evm.executionEnv).toNat =
        AccountAddress.ofNat 0) :
    ExecTransitionBody fork config contract evm (setOperatorStore evm.executionEnv)
      setOperatorTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_setOperator_sender_ne_zero_true evm hsource)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse
      (evalExpr_setOperator_spender_ne_zero_false evm evm.executionEnv hspender))

theorem erc6909SetOperatorSelector_size {I : ExecutionEnv}
    (hsel : selIs I (erc6909SelBytes 4)) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (erc6909SelBytes 4).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_setOperator {cd : ByteArray}
    (hsel : (erc6909SelBytes 4 == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some setOperatorTransition := by
  have hcd : cd.extract 0 4 = erc6909SelBytes 4 := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [allowanceTransition, approveTransition, balanceOfTransition, isOperatorTransition])
    (post := [supportsInterfaceTransition, transferTransition, transferFromTransition])
    rfl rfl ?_ (by
      rw [selectorOf, erc6909SetOperatorSelectorBytes]
      simpa [erc6909SelBytes] using hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]
    decide
  · rw [selectorOf, erc6909ApproveSelectorBytes, hcd]
    decide
  · rw [selectorOf, erc6909BalanceOfSelectorBytes, hcd]
    decide
  · rw [selectorOf, erc6909IsOperatorSelectorBytes, hcd]
    decide

def setOperatorStorageWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD (setOperatorSlotI I) ⟨0⟩)

def setOperatorStoredWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  setOperatorBoolWord (setOperatorStorageWord σ I) (setOperatorApprovedWord I)


theorem setOperatorSource_zero_iff (I : ExecutionEnv) :
    I.source = AccountAddress.ofNat 0 ↔ setOperatorOwnerWord I = ⟨0⟩ := by
  constructor
  · intro h
    apply u256_inj
    rw [setOperatorOwnerWord_toNat, h]
    rfl
  · intro h
    rw [← setOperatorOwner_ofNat I, h]
    rfl

/-! ## EVM traces over the block summaries -/

theorem setOperatorSpenderWord_eq (I : ExecutionEnv) :
    setOperatorSpenderWord I = calldataWord I.calldata 4 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32) = _
  rw [show (⟨4⟩ + ⟨0⟩ : UInt256).toNat = 4 by decide]

theorem setOperatorApprovedWord_eq (I : ExecutionEnv) :
    setOperatorApprovedWord I = calldataWord I.calldata 36 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32) = _
  rw [show (⟨4⟩ + ⟨32⟩ : UInt256).toNat = 36 by decide]

/-- The operator slot as nested `mapSlot`s of the caller and the decoded spender. -/
theorem setOperatorSlotI_eq (I : ExecutionEnv)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus) :
    setOperatorSlotI I = mapSlot (calldataWord I.calldata 4)
      (mapSlot (setOperatorOwnerWord I) (UInt256.ofNat 1)) := by
  have hownerKey : keyValueToWord (.address I.source) = setOperatorOwnerWord I := by
    rw [← setOperatorOwner_ofNat I]
    exact keyValueToWord_address_of_canonical _ (setOperatorOwnerWord_canonical I)
  rw [setOperatorSlotI, operatorApprovalSlot, hownerKey,
    keyValueToWord_address_of_canonical _ hcanonSpender, setOperatorSpenderWord_eq]
  rfl

/-- The stored operator word, in the operand order of the generated summary. -/
theorem setOperatorStoredWord_eq (σ : AccountMap) (I : ExecutionEnv)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus) :
    setOperatorStoredWord σ I =
      UInt256.lor (UInt256.isZero (UInt256.isZero (calldataWord I.calldata 36)))
        (UInt256.land (UInt256.lnot (UInt256.ofNat 255))
          (erc6909Store σ I.codeOwner (mapSlot (calldataWord I.calldata 4)
            (mapSlot (setOperatorOwnerWord I) (UInt256.ofNat 1))))) := by
  rw [setOperatorStoredWord, setOperatorBoolWord, setOperatorStorageWord,
    setOperatorSlotI_eq I hcanonSpender, setOperatorApprovedWord_eq,
    u256_lor_comm (UInt256.land _ _), u256_land_comm _ (UInt256.lnot _)]
  rfl

/-- `_setOperator` halts at its `SSTORE` in static mode: the steps of the generated summary
    `erc6909Bench_block_1039` up to `RD.sstoreStatic`. -/
theorem erc6909SetOperatorStatic1039 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 1039) (x0 :: x1 :: x2 :: R)
      mem aw rdata σ k C) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.ERC6909.Bytecode.decodes_code (t := 1039) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push0 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 32) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup4 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genKeccak256 r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap5 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup8 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup5 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap5 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMstore r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup3 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := RD.genKeccak256 r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  obtain ⟨_, _, r37⟩ := RD.sload r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 255) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.not d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.and d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup7 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.iszero d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.iszero d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.swap1 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup2 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.or d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.swap2 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  exact RD.sstoreStatic r48 hperm d48.head (by evm_ov)

open erc6909BenchBlocks in
/-- The dispatch arm and decoder (blocks 247, 1790, 261, 535) enter
    `_setOperator(caller, spender, approved)` at pc 957. -/
theorem erc6909SetOperatorX_toHelper {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 957)
      [calldataWord I.calldata 36, calldataWord I.calldata 4, setOperatorOwnerWord I,
        UInt256.ofNat 547, ⟨0⟩, calldataWord I.calldata 36, calldataWord I.calldata 4,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  rw [setOperatorSpenderWord_eq] at hcanonSpender
  rw [setOperatorApprovedWord_eq] at hbool
  obtain ⟨_, _, r247⟩ := hreach
  obtain ⟨_, _, r261⟩ := erc6909Decode1790 (erc6909Bench_block_247 (by rd_stack) r247)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hcanonSpender hbool (by jump_dest)
    (by rd_stack)
  exact ⟨_, _, erc6909Bench_block_535 (by rd_stack) (erc6909Bench_block_261 (by rd_stack) r261)⟩

open erc6909BenchBlocks in
theorem erc6909SetOperatorX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r247⟩ := hreach
  exact erc6909Decode1790Len (erc6909Bench_block_247 (by rd_stack) r247)
    (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909SetOperatorX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r247⟩ := hreach
  exact erc6909Decode1790Len (erc6909Bench_block_247 (by rd_stack) r247)
    (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909SetOperatorX_noncanon_spender {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (setOperatorSpenderWord I)
      (UInt256.land (setOperatorSpenderWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [setOperatorSpenderWord_eq] at hnc
  obtain ⟨_, _, r247⟩ := hreach
  exact erc6909Decode1790Noncanon (erc6909Bench_block_247 (by rd_stack) r247)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909SetOperatorX_noncanon_approved {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hnz : setOperatorApprovedWord I ≠ ⟨0⟩) (hno : setOperatorApprovedWord I ≠ ⟨1⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [setOperatorSpenderWord_eq] at hcanonSpender
  rw [setOperatorApprovedWord_eq] at hnz hno
  obtain ⟨_, _, r247⟩ := hreach
  exact erc6909Decode1790Dirty (erc6909Bench_block_247 (by rd_stack) r247)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hcanonSpender hnz hno (by rd_stack)

open erc6909BenchBlocks in
/-- `_setOperator` reverts with `ERC6909InvalidApprover(0)` (blocks 957, 972, 698). -/
theorem erc6909SetOperatorX_revert_owner {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hsource : I.source = AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r957⟩ :=
    erc6909SetOperatorX_toHelper hsz68 hsize hszhi hcanonSpender hbool hreach
  have h0 : setOperatorOwnerWord I = ⟨0⟩ := (setOperatorSource_zero_iff I).mp hsource
  exact erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_972 (by rd_stack)
    (erc6909Bench_block_957_fallthrough (by rd_stack) (by rw [h0]; decide) r957))

open erc6909BenchBlocks in
/-- The owner check of `_setOperator` passes (block 957). -/
theorem erc6909SetOperatorX_ownerOk {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 998)
      [calldataWord I.calldata 36, calldataWord I.calldata 4, setOperatorOwnerWord I,
        UInt256.ofNat 547, ⟨0⟩, calldataWord I.calldata 36, calldataWord I.calldata 4,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r957⟩ :=
    erc6909SetOperatorX_toHelper hsz68 hsize hszhi hcanonSpender hbool hreach
  have hnz : setOperatorOwnerWord I ≠ ⟨0⟩ := fun h0 =>
    hsource ((setOperatorSource_zero_iff I).mpr h0)
  exact ⟨_, _, erc6909Bench_block_957_taken (by rd_stack)
    (by rw [erc6909AddrMask_right (setOperatorOwnerWord_canonical I)]; exact hnz) r957⟩

open erc6909BenchBlocks in
/-- `_setOperator` reverts with `ERC6909InvalidSpender(0)` (blocks 998, 1013, 698). -/
theorem erc6909SetOperatorX_revert_spender {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (setOperatorSpenderWord I).toNat = AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r998⟩ :=
    erc6909SetOperatorX_ownerOk hsz68 hsize hszhi hcanonSpender hbool hsource hreach
  have h0 : calldataWord I.calldata 4 = ⟨0⟩ := by
    rw [← setOperatorSpenderWord_eq]
    exact (accountAddress_ofNat_zero_iff hcanonSpender).mp hspender
  exact erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_1013 (by rd_stack)
    (erc6909Bench_block_998_fallthrough (by rd_stack) (by rw [h0]; decide) r998))

open erc6909BenchBlocks in
/-- The spender check of `_setOperator` passes (block 998). -/
theorem erc6909SetOperatorX_checked {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (setOperatorSpenderWord I).toNat ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 1039)
      [calldataWord I.calldata 36, calldataWord I.calldata 4, setOperatorOwnerWord I,
        UInt256.ofNat 547, ⟨0⟩, calldataWord I.calldata 36, calldataWord I.calldata 4,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r998⟩ :=
    erc6909SetOperatorX_ownerOk hsz68 hsize hszhi hcanonSpender hbool hsource hreach
  have hnz : calldataWord I.calldata 4 ≠ ⟨0⟩ := by
    rw [← setOperatorSpenderWord_eq]
    exact fun h0 => hspender ((accountAddress_ofNat_zero_iff hcanonSpender).mpr h0)
  rw [setOperatorSpenderWord_eq] at hcanonSpender
  exact ⟨_, _, erc6909Bench_block_998_taken (by rd_stack)
    (by rw [erc6909AddrMask_right hcanonSpender]; exact hnz) r998⟩

/-- `_setOperator` in static mode halts at its `SSTORE`. -/
theorem erc6909SetOperatorX_static {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpf : I.perm = false)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (setOperatorSpenderWord I).toNat ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r1039⟩ := erc6909SetOperatorX_checked hsz68 hsize hszhi hcanonSpender hbool
    hsource hspender hreach
  exact erc6909SetOperatorStatic1039 (by rd_stack) hpf r1039

open erc6909BenchBlocks in
/-- `setOperator` updates the operator flag, emits `OperatorSet` (blocks 1039, 1143, 547) and
    returns `true` (blocks 193, 165). -/
theorem erc6909X_setOperator {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus)
    (hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (setOperatorSpenderWord I).toNat ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨247⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ (setOperatorSlotI I) (setOperatorStoredWord σ I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨_, _, r1039⟩ := erc6909SetOperatorX_checked hsz68 hsize hszhi hcanonSpender hbool
    hsource hspender hreach
  have hcanon4 : (calldataWord I.calldata 4).toNat < EVM.addressModulus := by
    rw [← setOperatorSpenderWord_eq]; exact hcanonSpender
  obtain ⟨_, _, r1143⟩ := erc6909Bench_block_1039 (by rd_stack) hperm r1039
  have r547 := erc6909Bench_block_1143 (by rd_stack) (by jump_dest) r1143
  have r193 := (erc6909Bench_block_547 (by rd_stack) (by jump_dest) r547).e69Cast
    (acc' := sstoreAccountMap I.codeOwner σ (setOperatorSlotI I) (setOperatorStoredWord σ I))
    rfl rfl
    (by
      rw [erc6909AddrMask_left (setOperatorOwnerWord_canonical I),
        erc6909AddrMask_right hcanon4, erc6909Keccak2, erc6909Keccak2,
        setOperatorSlotI_eq I hcanonSpender, setOperatorStoredWord_eq σ I hcanonSpender]
      rfl)
  have r := erc6909ReturnBool193_160 r193
    (by
      simp only [rd_block]
      exact erc6909Mem160_event (erc6909Mem_two (erc6909Mem_two erc6909Mem_free _ _) _ _) _)
    (by rd_stack)
  rwa [show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ by decide] at r

theorem erc6909SetOperatorBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (erc6909SelBytes 4))
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨247⟩
      [erc6909SelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := erc6909SetOperatorSelector_size hsel
  have hd := erc6909Dispatch_setOperator (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonSpender : (setOperatorSpenderWord I).toNat < EVM.addressModulus
      · by_cases hbool : setOperatorApprovedWord I = ⟨0⟩ ∨ setOperatorApprovedWord I = ⟨1⟩
        · have hdec := erc6909Decode_setOperator_ok (I := I) hsz68 hbig hcanonSpender hbool
          let evmE := initState σ (Sat256.ofUInt256 g) A I
          let evmS := initState σ (Sat256.ofUInt256 g) A I
          by_cases hsource : I.source = AccountAddress.ofNat 0
          · have hbody :
                ExecTransitionBody fork config contract evmS (setOperatorStore I)
                  setOperatorTransition.body .reverted := by
              simpa [evmS, initState] using erc6909SetOperatorBodyReverts_sender evmS
                (by simp only [evmS, initState]; exact hwv)
                (by simpa [evmS, initState] using hsource)
            exact (erc6909SetOperatorX_revert_owner (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hcanonSpender hbool hsource hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
          · by_cases hspender :
              AccountAddress.ofNat (setOperatorSpenderWord I).toNat = AccountAddress.ofNat 0
            · have hbody :
                  ExecTransitionBody fork config contract evmS (setOperatorStore I)
                    setOperatorTransition.body .reverted := by
                simpa [evmS, initState] using erc6909SetOperatorBodyReverts_spender evmS
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS, initState] using hsource)
                  (by simpa [evmS, initState] using hspender)
              exact (erc6909SetOperatorX_revert_spender (g := Sat256.ofUInt256 g)
                  hsz68 hsize hbig hcanonSpender hbool hsource hspender hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
            · by_cases hperm : I.perm = true
              · have hbody :
                    ExecTransitionBody fork config contract evmS (setOperatorStore I)
                      setOperatorTransition.body
                      (.returned { contract := contract, locals := setOperatorStore I }
                        (setOperatorPostState evmS I) (some [(.bool true)])) := by
                  simpa [evmS, initState] using erc6909SetOperatorBodyReturns (hperm := by assumption) evmS
                    (by simp only [evmS, initState]; exact hwv)
                    (by simpa [evmS, initState] using hsource)
                    (by simpa [evmS, initState] using hspender)
                exact (erc6909X_setOperator (g := Sat256.ofUInt256 g)
                    hsz68 hsize hbig hperm hcanonSpender hbool hsource hspender hreach)
                  |>.reEquivExecutionGen hcode hd hdec hbody
                    (by simp [evmS, setOperatorPostState, setOperatorSlot, setOperatorSlotI,
                      setOperatorStoredWord, setOperatorStorageWord, initState,
                      Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
                      storageStore_accountMap])
                    (returnEquiv_of_encode (by simpa [boolTy] using boolTrueReturnEncoding))
              · have hpf : I.perm = false := by simpa using hperm
                have hbody :
                    ExecTransitionBody fork config contract evmS (setOperatorStore I)
                      setOperatorTransition.body .staticViolation := by
                  simpa [evmS, initState] using erc6909SetOperatorBodyStatic evmS
                    (by simp only [evmS, initState]; exact hwv)
                    (by simpa [evmS, initState] using hsource)
                    (by simpa [evmS, initState] using hspender)
                    (by simp only [evmS, initState]; exact hpf)
                exact (erc6909SetOperatorX_static (g := Sat256.ofUInt256 g)
                    hsz68 hsize hbig hpf hcanonSpender hbool hsource hspender hreach)
                  |>.reEquivStaticHalt hcode hd hdec hbody
        · have hnz : setOperatorApprovedWord I ≠ ⟨0⟩ := by
            intro hzero
            exact hbool (Or.inl hzero)
          have hno : setOperatorApprovedWord I ≠ ⟨1⟩ := by
            intro hone
            exact hbool (Or.inr hone)
          have hdec := erc6909Decode_setOperator_none_noncanon_approved
            (I := I) hsz68 hbig hcanonSpender hnz hno
          exact (erc6909SetOperatorX_noncanon_approved (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonSpender hnz hno hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      · have hdec := erc6909Decode_setOperator_none_noncanon_spender
          (I := I) hsz68 hbig hcanonSpender
        have hnc : UInt256.eq (setOperatorSpenderWord I)
            (UInt256.land (setOperatorSpenderWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonSpender (solcAddrCanonical_of_clean he))
        exact (erc6909SetOperatorX_noncanon_spender (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_setOperator_none_huge (I := I) hbigge
      exact (erc6909SetOperatorX_hugearg (g := Sat256.ofUInt256 g)
          hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc6909Decode_setOperator_none_short (I := I) hsz4 hshort
    exact (erc6909SetOperatorX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
