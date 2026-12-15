import Examples.OpenZeppelinBench.Pausable.Common

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Pausable

open pausableBenchBlocks

/-! ## `unpause()` -/

theorem pausableUnpauseSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x3f, 0x4b, 0xa8, 0x3a]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x3f, 0x4b, 0xa8, 0x3a]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem pausableDispatch_unpause {cd : ByteArray}
    (hsel : ((⟨#[0x3f, 0x4b, 0xa8, 0x3a]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some unpauseTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x3f, 0x4b, 0xa8, 0x3a]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [guardedWhenNotPausedTransition, guardedWhenPausedTransition, pauseTransition,
      pausedTransition])
    (post := []) rfl rfl ?_ (by rw [selectorOf, unpauseSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, guardedWhenNotPausedSelectorBytes, hcd]; decide
  · rw [selectorOf, guardedWhenPausedSelectorBytes, hcd]; decide
  · rw [selectorOf, pauseSelectorBytes, hcd]; decide
  · rw [selectorOf, pausedSelectorBytes, hcd]; decide

theorem pausableDecode_unpause {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (unpauseTransition.params.map Param.name)
      (transitionSignature unpauseTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem evalExpr_unpause_false (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm (.boolLit false) =
      .ok (.bool false) := by
  simp [evalExpr?, pure]

theorem unpauseAssign (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ } evm .storage pausedRef
        (.bool false) =
      .ok ({ contract := contract, locals := ∅ }, unpausePostState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pausedRef = .ok { base := "_paused", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pausedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_paused", steps := [] } : EvaledStorageRef) = some boolSt := by
    decide
  have hstore :
      storageLocStore evm (boolLoc ⟨0⟩) (.bool false) = some (unpausePostState evm) := by
    simpa [unpausePostState] using! storageLocStore_bool_false_offset0 evm ⟨0⟩
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config)
    (stele := { contract := contract, locals := ∅ }) (evm := evm) (evm' := unpausePostState evm)
    (slot := pausedRef) (er := { base := "_paused", steps := [] }) (ty := boolSt)
    (loc := boolLoc ⟨0⟩) (value := .bool false)
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem pausableUnpauseBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hnz :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ ≠
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm ∅ unpauseTransition.body
      (.returned { contract := contract, locals := ∅ } (unpausePostState evm) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hnzPaused : pausedWord evm.accountMap evm.executionEnv ≠ ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hnz
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (pausableEvalPausedTrue evm ∅ hnzPaused (by simp))) ?_
  exact ExecBlock.consNormal (ExecStmt.assign
    (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
    (evalExpr_unpause_false evm) (unpauseAssign evm))
    ExecBlock.nil

/-- Static mode: the body halts at the `_paused` write. -/
theorem pausableUnpauseBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hnz :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ ≠
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm ∅ unpauseTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hnzPaused : pausedWord evm.accountMap evm.executionEnv ≠ ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hnz
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (pausableEvalPausedTrue evm ∅ hnzPaused (by simp))) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_unpause_false evm) (unpauseAssign evm) hperm)

theorem pausableUnpauseBodyReverts_notPaused (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hzero :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ =
        ⟨0⟩) :
    ExecTransitionBody fork config contract evm ∅ unpauseTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hzeroPaused : pausedWord evm.accountMap evm.executionEnv = ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hzero
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (pausableEvalPausedFalse evm ∅ hzeroPaused (by simp)))

/-- Static mode: block 199 runs up to its `SSTORE` and halts there. -/
theorem pausableUnpauseStatic {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 199) R mem aw rdata σ k C)
    (hperm : ee.perm = false) (hov : R.length + 3 ≤ 1024) :
    RDstatic fork pausableBenchBytecode g s0 := by
  have d0 := Examples.OpenZeppelinBench.Pausable.Bytecode.decodes_code (t := 199) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 255) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.sstoreStatic r8 hperm d8.head (by evm_ov)

/-- The `unpause` success path: with write permission the run returns; in static mode it halts
    at the `_paused` `SSTORE`. -/
theorem pausableX_unpause_success {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork pausableBenchBytecode I g
      (initState σ g A I) ⟨89⟩ [pausableSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hnz : pausedWord σ I ≠ ⟨0⟩) :
    (I.perm = true ∧ RDret fork pausableBenchBytecode g (initState σ g A I)
      (unpausePostMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork pausableBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd89⟩ := hreach
  have rd149 := pausableBench_block_89 (by rd_stack) rd89
  have rd191 := pausableBench_block_149 (by rd_stack) rd149
  have rd367 := pausableBench_block_191 (by rd_stack) rd191
  obtain ⟨_, _, rd199⟩ := pausableWhenPausedPass rd367 hnz (by jump_dest) (by rd_stack)
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, pausableUnpauseStatic rd199 hpf (by rd_stack)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd243⟩ := pausableBench_block_199 (by rd_stack) hp rd199
  have rd157 := pausableBench_block_243 (by rd_stack) hp (by jump_dest) rd243
  have rd97 := pausableBench_block_157 (by rd_stack) (by jump_dest) rd157
  have r := pausableBench_block_97 (by rd_stack) rd97
  have hset : UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (pausedRawWord σ I) =
      pausedSetFalseWord (pausedRawWord σ I) := by
    rw [pausedSetFalseWord, Reasoning.Theory.u256_land_comm]
    rfl
  change RDret fork _ g _ (sstoreAccountMap I.codeOwner σ ⟨0⟩
    (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (pausedRawWord σ I))) _ at r
  rw [hset] at r
  exact r

theorem pausableX_unpause_revert {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork pausableBenchBytecode I g
      (initState σ g A I) ⟨89⟩ [pausableSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hzero : pausedWord σ I = ⟨0⟩) :
    RDrev fork pausableBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd89⟩ := hreach
  have rd149 := pausableBench_block_89 (by rd_stack) rd89
  have rd191 := pausableBench_block_149 (by rd_stack) rd149
  have rd367 := pausableBench_block_191 (by rd_stack) rd191
  exact pausableWhenPausedRevert rd367 hzero (by rd_stack)

theorem pausableUnpauseBody {σ A I}
    {g : UInt256}
    (hcode : I.code = pausableBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x3f, 0x4b, 0xa8, 0x3a]⟩)
    (hreach : ∃ k C, RD fork pausableBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨89⟩
      [pausableSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := pausableUnpauseSelector_size hsel
  have hd := pausableDispatch_unpause (cd := I.calldata) hsel
  have hdec := pausableDecode_unpause (I := I) hsz
  by_cases hzero : pausedWord σ I = ⟨0⟩
  · have hbody := pausableUnpauseBodyReverts_notPaused (fork := fork)
      (initState σ (Sat256.ofUInt256 g) A I)
      (by simp only [initState]; exact hwv)
      (by
        simpa [pausedWord, pausedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
          using! hzero)
    exact (pausableX_unpause_revert (g := Sat256.ofUInt256 g) hreach hzero)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hnzS : UInt256.land (Stele.EVM.storageLoad (initState σ (Sat256.ofUInt256 g) A I)
        (initState σ (Sat256.ofUInt256 g) A I).executionEnv.codeOwner ⟨0⟩) ⟨255⟩ ≠ ⟨0⟩ := by
      simpa [pausedWord, pausedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
        using! hzero
    by_cases hperm : I.perm = true
    · have hbody := pausableUnpauseBodyReturns (fork := fork) (hperm := hperm)
        (initState σ (Sat256.ofUInt256 g) A I)
        (by simp only [initState]; exact hwv) hnzS
      exact (permSplit_true hperm
          (pausableX_unpause_success (g := Sat256.ofUInt256 g) hreach hzero))
        |>.reEquivExecutionGen hcode hd hdec hbody
          (by
            rw [unpausePostState_accountMap]
            simp [unpausePostMap, initState, pausedRawWord, Stele.EVM.storageLoad,
              State.lookupAccount, Account.lookupStorage])
          (returnEquiv.fallthrough rfl rfl (by
            simp [unpauseTransition, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
              abiTupleHeadSize?]; rfl))
    · have hpf : I.perm = false := by simpa using hperm
      have hbody := pausableUnpauseBodyStatic (fork := fork)
        (initState σ (Sat256.ofUInt256 g) A I)
        (by simp only [initState]; exact hwv) hnzS (by simp only [initState]; exact hpf)
      exact (permSplit_false hpf
          (pausableX_unpause_success (g := Sat256.ofUInt256 g) hreach hzero))
        |>.reEquivStaticHalt hcode hd hdec hbody

end OpenZeppelinBench.Pausable
