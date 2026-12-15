import Examples.OpenZeppelinBench.Pausable.Common

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Pausable

open pausableBenchBlocks

/-! ## `pause()` -/

theorem pausablePauseSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x84, 0x56, 0xcb, 0x59]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x84, 0x56, 0xcb, 0x59]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem pausableDispatch_pause {cd : ByteArray}
    (hsel : ((⟨#[0x84, 0x56, 0xcb, 0x59]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some pauseTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x84, 0x56, 0xcb, 0x59]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [guardedWhenNotPausedTransition, guardedWhenPausedTransition])
    (post := [pausedTransition, unpauseTransition]) rfl rfl ?_
    (by rw [selectorOf, pauseSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, guardedWhenNotPausedSelectorBytes, hcd]; decide
  · rw [selectorOf, guardedWhenPausedSelectorBytes, hcd]; decide

theorem pausableDecode_pause {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (pauseTransition.params.map Param.name)
      (transitionSignature pauseTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem evalExpr_pause_true (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm (.boolLit true) =
      .ok (.bool true) := by
  simp [evalExpr?, pure]

theorem pauseAssign (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ } evm .storage pausedRef
        (.bool true) =
      .ok ({ contract := contract, locals := ∅ }, pausePostState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pausedRef = .ok { base := "_paused", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pausedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_paused", steps := [] } : EvaledStorageRef) = some boolSt := by
    decide
  have hstore :
      storageLocStore evm (boolLoc ⟨0⟩) (.bool true) = some (pausePostState evm) := by
    simpa [pausePostState] using! storageLocStore_bool_true_offset0 evm ⟨0⟩
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config)
    (stele := { contract := contract, locals := ∅ }) (evm := evm) (evm' := pausePostState evm)
    (slot := pausedRef) (er := { base := "_paused", steps := [] }) (ty := boolSt)
    (loc := boolLoc ⟨0⟩) (value := .bool true)
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem pausablePauseBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hzero :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ =
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm ∅ pauseTransition.body
      (.returned { contract := contract, locals := ∅ } (pausePostState evm) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hzeroPaused : pausedWord evm.accountMap evm.executionEnv = ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hzero
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (pausableEvalWhenNotPausedTrue evm ∅ hzeroPaused (by simp))) ?_
  exact ExecBlock.consNormal (ExecStmt.assign
    (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
    (evalExpr_pause_true evm) (pauseAssign evm))
    ExecBlock.nil

/-- Static mode: the body halts at the `_paused` write. -/
theorem pausablePauseBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hzero :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ =
        ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm ∅ pauseTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hzeroPaused : pausedWord evm.accountMap evm.executionEnv = ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hzero
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (pausableEvalWhenNotPausedTrue evm ∅ hzeroPaused (by simp))) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_pause_true evm) (pauseAssign evm) hperm)

theorem pausablePauseBodyReverts_paused (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hnz :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ ≠
        ⟨0⟩) :
    ExecTransitionBody fork config contract evm ∅ pauseTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hnzPaused : pausedWord evm.accountMap evm.executionEnv ≠ ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hnz
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (pausableEvalWhenNotPausedFalse evm ∅ hnzPaused (by simp)))

/-- Static mode: block 280 runs up to its `SSTORE` and halts there. -/
theorem pausablePauseStatic {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 280) R mem aw rdata σ k C)
    (hperm : ee.perm = false) (hov : R.length + 3 ≤ 1024) :
    RDstatic fork pausableBenchBytecode g s0 := by
  have d0 := Examples.OpenZeppelinBench.Pausable.Bytecode.decodes_code (t := 280) rfl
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
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  exact RD.sstoreStatic r10 hperm d10.head (by evm_ov)

/-- The `pause` success path: with write permission the run returns; in static mode it halts at
    the `_paused` `SSTORE`. -/
theorem pausableX_pause_success {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork pausableBenchBytecode I g
      (initState σ g A I) ⟨125⟩ [pausableSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hzero : pausedWord σ I = ⟨0⟩) :
    (I.perm = true ∧ RDret fork pausableBenchBytecode g (initState σ g A I)
      (pausePostMap σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork pausableBenchBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd125⟩ := hreach
  have rd159 := pausableBench_block_125 (by rd_stack) rd125
  have rd272 := pausableBench_block_159 (by rd_stack) rd159
  have rd332 := pausableBench_block_272 (by rd_stack) rd272
  obtain ⟨_, _, rd280⟩ := pausableWhenNotPausedPass rd332 hzero (by jump_dest) (by rd_stack)
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, pausablePauseStatic rd280 hpf (by rd_stack)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd243⟩ := pausableBench_block_280 (by rd_stack) hp rd280
  have rd157 := pausableBench_block_243 (by rd_stack) hp (by jump_dest) rd243
  have rd97 := pausableBench_block_157 (by rd_stack) (by jump_dest) rd157
  have r := pausableBench_block_97 (by rd_stack) rd97
  have hset : UInt256.lor (UInt256.ofNat 1)
      (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (pausedRawWord σ I)) =
      pausedSetTrueWord (pausedRawWord σ I) := by
    rw [pausedSetTrueWord, u256_lor_comm, Reasoning.Theory.u256_land_comm]
    rfl
  change RDret fork _ g _ (sstoreAccountMap I.codeOwner σ ⟨0⟩ (UInt256.lor (UInt256.ofNat 1)
    (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (pausedRawWord σ I)))) _ at r
  rw [hset] at r
  exact r

theorem pausableX_pause_revert {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork pausableBenchBytecode I g
      (initState σ g A I) ⟨125⟩ [pausableSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hnz : pausedWord σ I ≠ ⟨0⟩) :
    RDrev fork pausableBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd125⟩ := hreach
  have rd159 := pausableBench_block_125 (by rd_stack) rd125
  have rd272 := pausableBench_block_159 (by rd_stack) rd159
  have rd332 := pausableBench_block_272 (by rd_stack) rd272
  exact pausableWhenNotPausedRevert rd332 hnz (by rd_stack)

theorem pausablePauseBody {σ A I}
    {g : UInt256}
    (hcode : I.code = pausableBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x84, 0x56, 0xcb, 0x59]⟩)
    (hreach : ∃ k C, RD fork pausableBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨125⟩
      [pausableSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := pausablePauseSelector_size hsel
  have hd := pausableDispatch_pause (cd := I.calldata) hsel
  have hdec := pausableDecode_pause (I := I) hsz
  by_cases hzero : pausedWord σ I = ⟨0⟩
  · have hzeroS : UInt256.land (Stele.EVM.storageLoad (initState σ (Sat256.ofUInt256 g) A I)
        (initState σ (Sat256.ofUInt256 g) A I).executionEnv.codeOwner ⟨0⟩) ⟨255⟩ = ⟨0⟩ := by
      simpa [pausedWord, pausedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
        using! hzero
    by_cases hperm : I.perm = true
    · have hbody := pausablePauseBodyReturns (fork := fork) (hperm := hperm)
        (initState σ (Sat256.ofUInt256 g) A I)
        (by simp only [initState]; exact hwv) hzeroS
      exact (permSplit_true hperm (pausableX_pause_success (g := Sat256.ofUInt256 g) hreach hzero))
        |>.reEquivExecutionGen hcode hd hdec hbody
          (by
            rw [pausePostState_accountMap]
            simp [pausePostMap, initState, pausedRawWord, Stele.EVM.storageLoad,
              State.lookupAccount, Account.lookupStorage])
          (returnEquiv.fallthrough rfl rfl (by
            simp [pauseTransition, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
              abiTupleHeadSize?]; rfl))
    · have hpf : I.perm = false := by simpa using hperm
      have hbody := pausablePauseBodyStatic (fork := fork)
        (initState σ (Sat256.ofUInt256 g) A I)
        (by simp only [initState]; exact hwv) hzeroS (by simp only [initState]; exact hpf)
      exact (permSplit_false hpf (pausableX_pause_success (g := Sat256.ofUInt256 g) hreach hzero))
        |>.reEquivStaticHalt hcode hd hdec hbody
  · have hbody := pausablePauseBodyReverts_paused (fork := fork)
      (initState σ (Sat256.ofUInt256 g) A I)
      (by simp only [initState]; exact hwv)
      (by
        simpa [pausedWord, pausedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
          using! hzero)
    exact (pausableX_pause_revert (g := Sat256.ofUInt256 g) hreach hzero)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end OpenZeppelinBench.Pausable
