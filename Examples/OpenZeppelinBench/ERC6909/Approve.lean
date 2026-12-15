import Reasoning.WordArithmetic
import Reasoning.Memory
import Reasoning.ABIComposite
import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ABI decode and source-level body for `approve(address,uint256,uint256)` -/

/-- The raw ABI word for `approve`'s `spender` argument. -/
abbrev approveSpenderWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

/-- The raw ABI word for `approve`'s `id` argument. -/
abbrev approveIdWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

/-- The raw ABI word for `approve`'s `amount` argument. -/
abbrev approveAmountWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 68

abbrev approveSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (approveSpenderWord I).toNat)

abbrev approveIdValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (approveIdWord I).toNat)

abbrev approveAmountValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (approveAmountWord I).toNat)

abbrev approveStore (I : ExecutionEnv) : Store :=
  (((∅ : Store).insert "spender" (approveSpenderValue I)).insert "id"
    (approveIdValue I)).insert "amount" (approveAmountValue I)

abbrev approveOwnerWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def approveSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  allowanceSlot (.address evm.executionEnv.source)
    (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))
    (.int (Int.ofNat (approveIdWord I).toNat))

def approveSlotI (I : ExecutionEnv) : UInt256 :=
  allowanceSlot (.address I.source)
    (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))
    (.int (Int.ofNat (approveIdWord I).toNat))

def approvePostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (approveSlot evm I)
    (approveAmountWord I)


theorem erc6909Decode_approve_ok {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (approveSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = some (approveStore I) := by
  show decodeCalldata ["spender", "id", "amount"] [addr, uint256, uint256] I.calldata =
    some (approveStore I)
  simpa [addr, uint256, abiUInt256, approveStore, approveSpenderValue, approveIdValue,
    approveAmountValue, approveSpenderWord, approveIdWord, approveAmountWord]
    using! decodeCalldata_addr_uint256_uint256_ok
      (cd := I.calldata) (x := "spender") (y := "id") (z := "amount")
      hsz100 hbig hcanon

theorem erc6909Decode_approve_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 100) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "id", "amount"] [addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256] using!
    decodeCalldata_addr_uint256_uint256_none_short
      (cd := I.calldata) (x := "spender") (y := "id") (z := "amount") hsz4 hshort

theorem erc6909Decode_approve_none_noncanon {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (approveSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "id", "amount"] [addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, approveSpenderWord] using!
    decodeCalldata_addr_uint256_uint256_none_noncanon
      (cd := I.calldata) (x := "spender") (y := "id") (z := "amount") hsz100 hbig hnc

theorem erc6909Decode_approve_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["spender", "id", "amount"] [addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256] using!
    decodeCalldata_addr_uint256_uint256_none_huge
      (cd := I.calldata) (x := "spender") (y := "id") (z := "amount") hbig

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

theorem approveStore_spender (I : ExecutionEnv) :
    (approveStore I).get? "spender" = some (approveSpenderValue I) := by
  rw [approveStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

theorem approveStore_id (I : ExecutionEnv) :
    (approveStore I).get? "id" = some (approveIdValue I) := by
  rw [approveStore, store_get_ne _ _ (by decide), store_get_self]

theorem approveStore_amount (I : ExecutionEnv) :
    (approveStore I).get? "amount" = some (approveAmountValue I) := by
  rw [approveStore, store_get_self]

theorem approveStore_allowances (I : ExecutionEnv) :
    (approveStore I).get? "_allowances" = none := by
  rw [approveStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_approve_spender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := approveStore I } evm
      (.var "spender") = .ok (approveSpenderValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_spender]

theorem evalExpr_approve_id (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := approveStore I } evm
      (.var "id") = .ok (approveIdValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_id]

theorem evalExpr_approve_amount (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := approveStore I } evm
      (.var "amount") = .ok (approveAmountValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_amount]

theorem evalExpr_approve_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := approveStore I } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_approve_zeroAddr (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := approveStore I } evm zeroAddr =
      .ok (.address (AccountAddress.ofNat 0)) := by
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption, pure,
    bind]

def approveEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_allowances",
    steps := [.mindex (.address evm.executionEnv.source),
      .mindex (.address (AccountAddress.ofNat (approveSpenderWord I).toNat)),
      .mindex (.int (Int.ofNat (approveIdWord I).toNat))] }

theorem evalStorageRef_approve_allowance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := approveStore I } evm
      (allowanceRef sender (.var "spender") (.var "id")) =
        EvalResult.ok (approveEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, sender, envValue, evalExpr_approve_spender,
    evalExpr_approve_id, approveEvaledRef, approveSpenderValue, approveIdValue,
    valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalExpr?, evalStorageRefSteps, allowanceRef]

theorem approveAssign (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := approveStore I } evm
      .storage (allowanceRef sender (.var "spender") (.var "id")) (approveAmountValue I) =
        .ok ({ contract := contract, locals := approveStore I }, approvePostState evm I) := by
  simp only [allowanceRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256St) (loc := wordLoc (approveSlot evm I))
      (hbase := approveStore_allowances I)
      (her := evalStorageRef_approve_allowance evm I)
      (hty := by
        simp [storageTypeAt?, approveEvaledRef, contract, storageDecls, uint256St,
          storageTypeStep?])
      (hloc := by
        simpa [config, approveEvaledRef, approveSlot] using
          storageLayout_allowance
            (.address evm.executionEnv.source)
            (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))
            (.int (Int.ofNat (approveIdWord I).toNat)))
  erw [storageLocStore_uint256]
  simp [approvePostState, approveSlot, approveEvaledRef]

theorem evalExpr_approve_sender_ne_zero_true (evm : EVM.State) (hsource : evm.executionEnv.source ≠
    AccountAddress.ofNat 0) :
  evalExpr? config { contract := contract, locals := approveStore evm.executionEnv } evm
      (.binary .ne sender zeroAddr) = .ok (.bool true) := by
  have hbeq :
      (Value.address evm.executionEnv.source == Value.address (AccountAddress.ofNat 0)) =
        false := by
    simp [BEq.beq, hsource]
  simp [evalExpr?, evalExpr_approve_sender, evalExpr_approve_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem evalExpr_approve_sender_ne_zero_false (evm : EVM.State) (hsource :
    evm.executionEnv.source = AccountAddress.ofNat 0) :
  evalExpr? config { contract := contract, locals := approveStore evm.executionEnv } evm
      (.binary .ne sender zeroAddr) = .ok (.bool false) := by
  have hbeq :
      (Value.address evm.executionEnv.source == Value.address (AccountAddress.ofNat 0)) =
        true := by
    simp [BEq.beq, hsource]
  simp [evalExpr?, evalExpr_approve_sender, evalExpr_approve_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem evalExpr_approve_spender_ne_zero_true (evm : EVM.State) (I : ExecutionEnv)
    (hspender : AccountAddress.ofNat (approveSpenderWord I).toNat ≠ AccountAddress.ofNat 0) :
  evalExpr? config { contract := contract, locals := approveStore I } evm
      (.binary .ne (.var "spender") zeroAddr) = .ok (.bool true) := by
  have hbeq : (approveSpenderValue I == Value.address (AccountAddress.ofNat 0)) = false := by
    simp [approveSpenderValue, BEq.beq, hspender]
  simp [evalExpr?, evalExpr_approve_spender, evalExpr_approve_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem evalExpr_approve_spender_ne_zero_false (evm : EVM.State) (I : ExecutionEnv)
    (hspender : AccountAddress.ofNat (approveSpenderWord I).toNat = AccountAddress.ofNat 0) :
  evalExpr? config { contract := contract, locals := approveStore I } evm
      (.binary .ne (.var "spender") zeroAddr) = .ok (.bool false) := by
  have hbeq : (approveSpenderValue I == Value.address (AccountAddress.ofNat 0)) = true := by
    simp [approveSpenderValue, BEq.beq, hspender]
  simp [evalExpr?, evalExpr_approve_spender, evalExpr_approve_zeroAddr, evalBinaryOp?,
    EvalResult.bind, bind, pure, hbeq]

theorem erc6909ApproveBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0)
    (hspender :
      AccountAddress.ofNat (approveSpenderWord evm.executionEnv).toNat ≠ AccountAddress.ofNat 0)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (approveStore evm.executionEnv) approveTransition.body
      (.returned { contract := contract, locals := approveStore evm.executionEnv }
        (approvePostState evm evm.executionEnv) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_approve_sender_ne_zero_true evm hsource)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_approve_spender_ne_zero_true evm evm.executionEnv hspender)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
      (evalExpr_approve_amount evm evm.executionEnv)
      (approveAssign evm evm.executionEnv)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at the allowance write. -/
theorem erc6909ApproveBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0)
    (hspender :
      AccountAddress.ofNat (approveSpenderWord evm.executionEnv).toNat ≠ AccountAddress.ofNat 0)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (approveStore evm.executionEnv) approveTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_approve_sender_ne_zero_true evm hsource)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_approve_spender_ne_zero_true evm evm.executionEnv hspender)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_approve_amount evm evm.executionEnv)
      (approveAssign evm evm.executionEnv) hperm)

theorem erc6909ApproveBodyReverts_sender (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source = AccountAddress.ofNat 0) :
    ExecTransitionBody fork config contract evm (approveStore evm.executionEnv) approveTransition.body
      .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_approve_sender_ne_zero_false evm hsource))

theorem erc6909ApproveBodyReverts_spender (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm.executionEnv.source ≠ AccountAddress.ofNat 0)
    (hspender :
      AccountAddress.ofNat (approveSpenderWord evm.executionEnv).toNat = AccountAddress.ofNat 0) :
    ExecTransitionBody fork config contract evm (approveStore evm.executionEnv) approveTransition.body
      .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_approve_sender_ne_zero_true evm hsource)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse
      (evalExpr_approve_spender_ne_zero_false evm evm.executionEnv hspender))

theorem erc6909ApproveSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x42, 0x6a, 0x84, 0x93]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x42, 0x6a, 0x84, 0x93]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_approve {cd : ByteArray}
    (hsel : ((⟨#[0x42, 0x6a, 0x84, 0x93]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some approveTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x42, 0x6a, 0x84, 0x93]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (pre := [allowanceTransition])
    (post := [balanceOfTransition, isOperatorTransition, setOperatorTransition,
      supportsInterfaceTransition, transferTransition, transferFromTransition])
    rfl rfl ?_ (by rw [selectorOf, erc6909ApproveSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]
  decide

theorem approveSource_zero_iff (I : ExecutionEnv) :
    I.source = AccountAddress.ofNat 0 ↔ approveOwnerWord I = ⟨0⟩ := by
  constructor
  · intro h
    apply u256_inj
    rw [approveOwnerWord_toNat, h]
    rfl
  · intro h
    rw [← approveOwner_ofNat I, h]
    rfl

/-! ## EVM traces over the block summaries -/

/-- The approval slot as nested `mapSlot`s of the decoded words. -/
theorem approveSlotI_eq (I : ExecutionEnv)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus) :
    approveSlotI I = mapSlot (approveIdWord I)
      (mapSlot (approveSpenderWord I) (mapSlot (approveOwnerWord I) ⟨2⟩)) := by
  have hownerKey : keyValueToWord (.address I.source) = approveOwnerWord I := by
    rw [← approveOwner_ofNat I]
    exact keyValueToWord_address_of_canonical _ (approveOwnerWord_canonical I)
  rw [approveSlotI, allowanceSlot, hownerKey,
    keyValueToWord_address_of_canonical _ hcanonSpender, keyValueToWord_uint256]

/-- `_approve` halts at its `SSTORE` in static mode: the steps of the generated summary
    `erc6909Bench_block_848` up to `RD.sstoreStatic`. -/
theorem erc6909ApproveStatic848 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 848) (x0 :: x1 :: x2 :: x3 :: R)
      mem aw rdata σ k C) :
    RDstatic fork erc6909BenchBytecode g s0 := by
  let r0 := h
  have d0 := Examples.OpenZeppelinBench.ERC6909.Bytecode.decodes_code (t := 848) rfl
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
  have r7 := r6.dup5 d6.head (by evm_ov)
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
  have r14 := r13.push1 (UInt256.ofNat 2) d13.head (by evm_ov)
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
  have r24 := r23.dup9 d23.head (by evm_ov)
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
  have r32 := r31.dup1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup4 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genKeccak256 r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup8 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup5 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genMstore r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup3 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.swap1 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genKeccak256 r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup6 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  exact RD.sstoreStatic r45 hperm d45.head (by evm_ov)

open erc6909BenchBlocks in
/-- The dispatch arm and decoder (blocks 228, 1742, 242, 522) enter
    `_approve(caller, spender, id, amount)` at pc 766. -/
theorem erc6909ApproveX_toHelper {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 766)
      [approveAmountWord I, approveIdWord I, approveSpenderWord I, approveOwnerWord I,
        UInt256.ofNat 512, ⟨0⟩, approveAmountWord I, approveIdWord I, approveSpenderWord I,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r228⟩ := hreach
  obtain ⟨_, _, r242⟩ := erc6909Decode1742 (erc6909Bench_block_228 (by rd_stack) r228)
    (solcCalldataStaticLenCheckOk (words := 3) (by simpa using hsz100) hszhi hsize)
    hcanonSpender (by jump_dest) (by rd_stack)
  exact ⟨_, _, erc6909Bench_block_522 (by rd_stack) (erc6909Bench_block_242 (by rd_stack) r242)⟩

open erc6909BenchBlocks in
theorem erc6909ApproveX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 100)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r228⟩ := hreach
  exact erc6909Decode1742Len (erc6909Bench_block_228 (by rd_stack) r228)
    (solcCalldataStaticLenCheckShort (words := 3) hsz4 (by simpa using hshort) hsize
      (by norm_num)) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909ApproveX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r228⟩ := hreach
  exact erc6909Decode1742Len (erc6909Bench_block_228 (by rd_stack) r228)
    (solcCalldataStaticLenCheckHuge (words := 3) hbig hsize (by norm_num)) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909ApproveX_noncanon_spender {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (approveSpenderWord I)
      (UInt256.land (approveSpenderWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r228⟩ := hreach
  exact erc6909Decode1742Noncanon (erc6909Bench_block_228 (by rd_stack) r228)
    (solcCalldataStaticLenCheckOk (words := 3) (by simpa using hsz100) hszhi hsize) hnc
    (by rd_stack)

open erc6909BenchBlocks in
/-- `_approve` reverts with `ERC6909InvalidApprover(0)` (blocks 766, 781, 698). -/
theorem erc6909ApproveX_revert_owner {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hsource : I.source = AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r766⟩ := erc6909ApproveX_toHelper hsz100 hsize hszhi hcanonSpender hreach
  have h0 : approveOwnerWord I = ⟨0⟩ := (approveSource_zero_iff I).mp hsource
  exact erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_781 (by rd_stack)
    (erc6909Bench_block_766_fallthrough (by rd_stack) (by rw [h0]; decide) r766))

open erc6909BenchBlocks in
/-- The owner check of `_approve` passes (block 766). -/
theorem erc6909ApproveX_ownerOk {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 807)
      [approveAmountWord I, approveIdWord I, approveSpenderWord I, approveOwnerWord I,
        UInt256.ofNat 512, ⟨0⟩, approveAmountWord I, approveIdWord I, approveSpenderWord I,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r766⟩ := erc6909ApproveX_toHelper hsz100 hsize hszhi hcanonSpender hreach
  have hnz : approveOwnerWord I ≠ ⟨0⟩ := fun h0 => hsource ((approveSource_zero_iff I).mpr h0)
  exact ⟨_, _, erc6909Bench_block_766_taken (by rd_stack)
    (by rw [erc6909AddrMask_right (approveOwnerWord_canonical I)]; exact hnz) r766⟩

open erc6909BenchBlocks in
/-- `_approve` reverts with `ERC6909InvalidSpender(0)` (blocks 807, 822, 698). -/
theorem erc6909ApproveX_revert_spender {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (approveSpenderWord I).toNat = AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r807⟩ :=
    erc6909ApproveX_ownerOk hsz100 hsize hszhi hcanonSpender hsource hreach
  have h0 : approveSpenderWord I = ⟨0⟩ :=
    (accountAddress_ofNat_zero_iff hcanonSpender).mp hspender
  exact erc6909Bench_block_698 (by rd_stack) (erc6909Bench_block_822 (by rd_stack)
    (erc6909Bench_block_807_fallthrough (by rd_stack) (by rw [h0]; decide) r807))

open erc6909BenchBlocks in
/-- The spender check of `_approve` passes (block 807). -/
theorem erc6909ApproveX_checked {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (approveSpenderWord I).toNat ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 848)
      [approveAmountWord I, approveIdWord I, approveSpenderWord I, approveOwnerWord I,
        UInt256.ofNat 512, ⟨0⟩, approveAmountWord I, approveIdWord I, approveSpenderWord I,
        UInt256.ofNat 193, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r807⟩ :=
    erc6909ApproveX_ownerOk hsz100 hsize hszhi hcanonSpender hsource hreach
  have hnz : approveSpenderWord I ≠ ⟨0⟩ := fun h0 =>
    hspender ((accountAddress_ofNat_zero_iff hcanonSpender).mpr h0)
  exact ⟨_, _, erc6909Bench_block_807_taken (by rd_stack)
    (by rw [erc6909AddrMask_right hcanonSpender]; exact hnz) r807⟩

/-- `_approve` in static mode halts at its `SSTORE`. -/
theorem erc6909ApproveX_static {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpf : I.perm = false)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (approveSpenderWord I).toNat ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r848⟩ :=
    erc6909ApproveX_checked hsz100 hsize hszhi hcanonSpender hsource hspender hreach
  exact erc6909ApproveStatic848 (by rd_stack) hpf r848

open erc6909BenchBlocks in
/-- `approve` stores the allowance, emits `Approval` (blocks 848, 951, 512) and returns `true`
    (blocks 193, 165). -/
theorem erc6909X_approve {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hsource : I.source ≠ AccountAddress.ofNat 0)
    (hspender : AccountAddress.ofNat (approveSpenderWord I).toNat ≠ AccountAddress.ofNat 0)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨228⟩
      [sel] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ (approveSlotI I) (approveAmountWord I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨_, _, r848⟩ :=
    erc6909ApproveX_checked hsz100 hsize hszhi hcanonSpender hsource hspender hreach
  obtain ⟨_, _, r951⟩ := erc6909Bench_block_848 (by rd_stack) hperm r848
  have r512 := erc6909Bench_block_951 (by rd_stack) hperm (by jump_dest) r951
  have r193 := (erc6909Bench_block_512 (by rd_stack) (by jump_dest) r512).e69Cast
    (acc' := sstoreAccountMap I.codeOwner σ (approveSlotI I) (approveAmountWord I)) rfl rfl
    (by
      rw [erc6909AddrMask_left (approveOwnerWord_canonical I),
        erc6909AddrMask_right hcanonSpender, erc6909Keccak2, erc6909Keccak2, erc6909Keccak2,
        approveSlotI_eq I hcanonSpender]
      rfl)
  have r := erc6909ReturnBool193_160 r193
    (by
      simp only [rd_block]
      exact erc6909Mem160_event
        (erc6909Mem_two (erc6909Mem_two (erc6909Mem_two erc6909Mem_free _ _) _ _) _ _) _)
    (by rd_stack)
  rwa [show UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)) = ⟨1⟩ by decide] at r

theorem erc6909ApproveBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (erc6909SelBytes 3))
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨228⟩
      [erc6909SelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hselApprove : selIs I ⟨#[0x42, 0x6a, 0x84, 0x93]⟩ := by
    simpa [erc6909SelBytes] using hsel
  have hsz4 := erc6909ApproveSelector_size hselApprove
  have hd := erc6909Dispatch_approve (cd := I.calldata) hselApprove
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus
      · have hdec := erc6909Decode_approve_ok (I := I) hsz100 hbig hcanonSpender
        let evmE := initState σ (Sat256.ofUInt256 g) A I
        let evmS := initState σ (Sat256.ofUInt256 g) A I
        by_cases hsource : I.source = AccountAddress.ofNat 0
        · have hbody :
              ExecTransitionBody fork config contract evmS (approveStore I)
                approveTransition.body .reverted := by
            simpa [evmS, initState] using erc6909ApproveBodyReverts_sender evmS
              (by simp only [evmS, initState]; exact hwv)
              (by simpa [evmS, initState] using hsource)
          exact (erc6909ApproveX_revert_owner (g := Sat256.ofUInt256 g)
              hsz100 hsize hbig hcanonSpender hsource hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · by_cases hspender :
            AccountAddress.ofNat (approveSpenderWord I).toNat = AccountAddress.ofNat 0
          · have hbody :
                ExecTransitionBody fork config contract evmS (approveStore I)
                  approveTransition.body .reverted := by
              simpa [evmS, initState] using erc6909ApproveBodyReverts_spender evmS
                (by simp only [evmS, initState]; exact hwv)
                (by simpa [evmS, initState] using hsource)
                (by simpa [evmS, initState] using hspender)
            exact (erc6909ApproveX_revert_spender (g := Sat256.ofUInt256 g)
                hsz100 hsize hbig hcanonSpender hsource hspender hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
          · by_cases hperm : I.perm = true
            · have hbody :
                  ExecTransitionBody fork config contract evmS (approveStore I)
                    approveTransition.body
                    (.returned { contract := contract, locals := approveStore I }
                      (approvePostState evmS I) (some [(.bool true)])) := by
                simpa [evmS, initState] using erc6909ApproveBodyReturns (hperm := by assumption) evmS
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS, initState] using hsource)
                  (by simpa [evmS, initState] using hspender)
              exact (erc6909X_approve (g := Sat256.ofUInt256 g)
                  hsz100 hsize hbig hperm hcanonSpender hsource hspender hreach)
                |>.reEquivExecutionGen hcode hd hdec hbody
                  (by simp [evmS, approvePostState, approveSlot, approveSlotI, initState,
                    storageStore_accountMap])
                  (returnEquiv_of_encode (by simpa [boolTy] using boolTrueReturnEncoding))
            · have hpf : I.perm = false := by simpa using hperm
              have hbody :
                  ExecTransitionBody fork config contract evmS (approveStore I)
                    approveTransition.body .staticViolation := by
                simpa [evmS, initState] using erc6909ApproveBodyStatic evmS
                  (by simp only [evmS, initState]; exact hwv)
                  (by simpa [evmS, initState] using hsource)
                  (by simpa [evmS, initState] using hspender)
                  (by simp only [evmS, initState]; exact hpf)
              exact (erc6909ApproveX_static (g := Sat256.ofUInt256 g)
                  hsz100 hsize hbig hpf hcanonSpender hsource hspender hreach)
                |>.reEquivStaticHalt hcode hd hdec hbody
      · have hdec := erc6909Decode_approve_none_noncanon (I := I)
          hsz100 hbig hcanonSpender
        have hnc : UInt256.eq (approveSpenderWord I)
            (UInt256.land (approveSpenderWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonSpender (solcAddrCanonical_of_clean he))
        exact (erc6909ApproveX_noncanon_spender (g := Sat256.ofUInt256 g)
            hsz100 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_approve_none_huge (I := I) hbigge
      exact (erc6909ApproveX_hugearg (g := Sat256.ofUInt256 g)
          hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 100 := by omega
    have hdec := erc6909Decode_approve_none_short (I := I) hsz4 hshort
    exact (erc6909ApproveX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
