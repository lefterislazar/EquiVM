import Examples.VyperERC20.Allowance
import Examples.ERC20.Approve

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

abbrev approveSpenderWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev approveValueWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev approveSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (approveSpenderWord I).toNat)

abbrev approveValueValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (approveValueWord I).toNat)

abbrev approveStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "spender" (approveSpenderValue I)).insert "value" (approveValueValue I)

abbrev approveOwnerWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def approveSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot (.address evm.executionEnv.source)
    (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))

def approveSlotI (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot (.address I.source)
    (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))

def approvePostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (approveSlot evm I) (approveValueWord I)

def approveSelectorWord : UInt256 :=
  ⟨0x095ea7b3⟩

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
  rw [approveStore, store_get_ne _ _ (by decide), store_get_self]

theorem approveStore_value (I : ExecutionEnv) :
    (approveStore I).get? "value" = some (approveValueValue I) := by
  rw [approveStore, store_get_self]

theorem approveStore_allowance (I : ExecutionEnv) :
    (approveStore I).get? "allowance" = none := by
  rw [approveStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_approve_spender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := approveStore I } evm
      (.var "spender") = .ok (approveSpenderValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_spender]

theorem evalExpr_approve_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := approveStore I } evm
      (.var "value") = .ok (approveValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [approveStore_value]

/-- The `Approval(msg.sender, spender, value)` event arguments of the shared ERC20 spec. -/
theorem evalExprs_approve_event (evm : EVM.State) (I : ExecutionEnv) :
    evalExprs? vyperERC20Config { contract := erc20Contract, locals := approveStore I } evm
      [ERC20.sender, .var "spender", .var "value"]
      = .ok [.address evm.executionEnv.source, approveSpenderValue I, approveValueValue I] := by
  simp [evalExprs?, evalExpr_approve_spender, evalExpr_approve_value, ERC20.sender, evalExpr?,
    envValue, EvalResult.bind, bind, pure]

def approveEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "allowance",
    steps := [.mindex (.address evm.executionEnv.source),
      .mindex (.address (AccountAddress.ofNat (approveSpenderWord I).toNat))] }

theorem evalStorageRef_approve_allowance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config { contract := erc20Contract, locals := approveStore I } evm
      { base := "allowance", steps := [.mindex sender, .mindex (.var "spender")] } =
        EvalResult.ok (approveEvaledRef evm I) := by
  simp [evalStorageRef, evalStorageRefStep, sender, envValue, evalExpr_approve_spender,
    ERC20.sender, approveEvaledRef, approveSpenderValue, valueToKey?, EvalResult.seqList,
    EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?]

theorem approveAssign (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? vyperERC20Config { contract := erc20Contract, locals := approveStore I } evm
      .storage (allowanceRef sender (.var "spender")) (approveValueValue I) =
        .ok ({ contract := erc20Contract, locals := approveStore I }, approvePostState evm I) := by
  simp only [allowanceRef]
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := approveStore_allowance I)
      (her := evalStorageRef_approve_allowance evm I)
      (hty := by simp [storageTypeAt?, approveEvaledRef, erc20Contract,
                       ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage,
                       storageTypeStep?])
      (hloc := vyperERC20Config_storage_allowance (.address evm.executionEnv.source)
          (.address (AccountAddress.ofNat (approveSpenderWord I).toNat)))
  erw [storageLocStore_uint256]
  simp [approvePostState, approveSlot, approveEvaledRef]

theorem erc20Decode_approve_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (approveSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.approveTransition.params.map Param.name)
      (transitionSignature ERC20.approveTransition).paramTypes I.calldata = some (approveStore I) := by
  show decodeCalldataWithMode DecodeMode.vyper ["spender", "value"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, approveStore, approveSpenderValue, approveValueValue,
    approveSpenderWord, approveValueWord, calldataWord]
    using! decodeCalldataWithMode_vyper_addr_uint256_ok
      (cd := I.calldata) (x := "spender") (y := "value") hsz68 hcanon

theorem erc20Decode_approve_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.approveTransition.params.map Param.name)
      (transitionSignature ERC20.approveTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["spender", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using! decodeCalldataWithMode_vyper_addr_uint256_none_short
      (cd := I.calldata) (x := "spender") (y := "value") hsz4 hshort

theorem erc20Decode_approve_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hnc : ¬ (approveSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.approveTransition.params.map Param.name)
      (transitionSignature ERC20.approveTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["spender", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, approveSpenderWord]
    using! decodeCalldataWithMode_vyper_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "spender") (y := "value") hsz68 hnc

theorem erc20ApproveBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (approveStore I) ERC20.approveTransition.body
      (.returned { contract := erc20Contract, locals := approveStore I }
        (approvePostState evm I) (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) ?_
  refine ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr hperm)
    (evalExpr_approve_value evm I) (approveAssign evm I)) ?_
  refine ExecBlock.consNormal (ExecStmt.emit
    (hperm := by simpa [approvePostState] using hperm)
    (evalExprs_approve_event (approvePostState evm I) I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at the allowance write. -/
theorem erc20ApproveBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (approveStore I)
      ERC20.approveTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_approve_value evm I) (approveAssign evm I) hperm)

/-- Memory after the dispatcher's lookup of bucket 1 (`approve(address,uint256)`). -/
def approveDispatchMem : ByteArray :=
  vyperERC20DispatchMem 1

theorem approveDispatchMem_size : approveDispatchMem.size = 32 := by
  decide +kernel

/-- The approve body block (pc 239) up to its `SSTORE`, which halts in static mode: the first
    steps of the generated summary `vyperERC20_block_239`. -/
theorem approveStatic239 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256}
    {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = false)
    (h : RD fork vyperERC20Bytecode ee g s0 (UInt256.ofNat 239) (x0 :: R) mem aw rdata σ k C) :
    RDstatic fork vyperERC20Bytecode g s0 := by
  let r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code (t := 206) rfl).drop 20 239 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 36) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.caller d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 64) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := RD.genMload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 64) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genKeccak256 r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  exact RD.sstoreStatic r25 hperm d25.head (by evm_ov)

open vyperERC20Blocks in
theorem erc20X_approveFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨206⟩
      [approveSelectorWord] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork vyperERC20Bytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ (approveSlotI I) (approveValueWord I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)))
    ∨ (I.perm = false ∧ RDstatic fork vyperERC20Bytecode g (initState σ g A I)) := by
  obtain ⟨k, C, r0⟩ := hreach
  have hS : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonSpender
  have hO := addrWord_canonical I.source
  have r1 := vyperERC20_block_206_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_218_fallthrough (by rd_stack) (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20_block_228_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hS) r2
  cases hperm : I.perm
  · exact Or.inr ⟨rfl, approveStatic239 (by rd_stack) hperm r3⟩
  · refine Or.inl ⟨rfl, ?_⟩
    have r4 := vyperERC20_block_239 (by rd_stack) hperm r3
    mem_simp [approveDispatchMem_size] at r4
    exact r4

theorem erc20ApproveX_shortarg {σ A I} {g : Sat256}
    (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨206⟩
      [approveSelectorWord] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_206_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_218_taken (by rd_stack)
    (guard_short hsize (by decide) hshort) r1
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2

theorem erc20ApproveX_noncanon_spender {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hnc : ¬ (approveSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨206⟩
      [approveSelectorWord] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_206_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_218_fallthrough (by rd_stack)
    (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_228_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r2
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r3

theorem erc20ApproveSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size :=
  calldata_size_ge_of_selIs I _ rfl hsel

theorem erc20X_approveReach {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨206⟩
      [approveSelectorWord] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hword : solcSelectorWord I = approveSelectorWord := selectorWord_of_sel (by decide) hsel
  rw [← hword]
  exact vyperERC20Bucket 1 _ hcode (by rw [hword]; decide) (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20Dispatch_approve {cd : ByteArray}
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.approveTransition :=
  dispatchMsg_eq_some_of_split (contract := erc20Contract)
    (pre := []) (post := [ERC20.totalSupplyTransition, transferFromTransition,
      ERC20.balanceOfTransition, transferTransition, ERC20.allowanceTransition])
    rfl rfl (by simp) (by rw [selectorOf, vyperERC20ApproveSelectorBytes]; exact hsel)

theorem erc20ApproveBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨206⟩
      [approveSelectorWord] approveDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  have hd := erc20Dispatch_approve (cd := I.calldata) hsel
  let evm := initState σ (Sat256.ofUInt256 g) A I
  have hsz4 := erc20ApproveSelector_size hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hcanonSpender : (approveSpenderWord I).toNat < EVM.addressModulus
    · have hdec0 := erc20Decode_approve_ok (I := I) hsz68 hcanonSpender
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (ERC20.approveTransition.params.map Param.name)
            (transitionSignature ERC20.approveTransition).paramTypes I.calldata =
              some (approveStore I) := by
        simpa [vyperERC20Config] using! hdec0
      by_cases hperm : I.perm = true
      · have hbody := erc20ApproveBodyReturns (fork := fork) evm I
          (by simp only [evm, initState]; exact hwv) hperm
        exact (permSplit_true hperm (erc20X_approveFromEntry (g := Sat256.ofUInt256 g)
            hwv hsz68 hsize hcanonSpender hreach))
          |>.reEquivExecutionGen hcode hd hdec hbody
            (by simp [evm, approvePostState, approveSlot, approveSlotI, initState,
              storageStore_accountMap])
            (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
      · have hpf : I.perm = false := by simpa using hperm
        exact (permSplit_false hpf (erc20X_approveFromEntry (g := Sat256.ofUInt256 g)
            hwv hsz68 hsize hcanonSpender hreach))
          |>.reEquivStaticHalt hcode hd hdec
            (erc20ApproveBodyStatic evm I (by simp only [evm, initState]; exact hwv)
              (by simp only [evm, initState]; exact hpf))
    · have hdec0 := erc20Decode_approve_none_noncanon (I := I) hsz68 hcanonSpender
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (ERC20.approveTransition.params.map Param.name)
            (transitionSignature ERC20.approveTransition).paramTypes I.calldata = none := by
        simpa [vyperERC20Config] using! hdec0
      exact (erc20ApproveX_noncanon_spender (g := Sat256.ofUInt256 g)
          hwv hsz68 hsize hcanonSpender hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec0 := erc20Decode_approve_none_short (I := I) hsz4 hshort
    have hdec :
        vyperERC20Config.externalABI.decodeCalldata?
          (ERC20.approveTransition.params.map Param.name)
          (transitionSignature ERC20.approveTransition).paramTypes I.calldata = none := by
      simpa [vyperERC20Config] using! hdec0
    exact (erc20ApproveX_shortarg (g := Sat256.ofUInt256 g) hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

theorem erc20ApproveRuntimeSuccess
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  exact erc20ApproveBodyCore hcode hwv hsize hsel
    (erc20X_approveReach (fork := fork) (σ := σ)
      (A := A) (g := Sat256.ofUInt256 g) hcode hsel)

end VyperERC20
