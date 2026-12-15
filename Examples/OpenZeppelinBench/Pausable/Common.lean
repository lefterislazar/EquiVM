import Examples.OpenZeppelinBench.Pausable.Selectors
import Examples.OpenZeppelinBench.Pausable.Storage
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Solc
import Reasoning.SteleBody
import Mathlib.Tactic.IntervalCases
import Examples.OpenZeppelinBench.Pausable.RuntimeBlocks_001

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Pausable

/-! ## PausableBench-wide dispatch, ABI, and return helpers -/

/-- The 4-byte function selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev pausableSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- The 4-byte selector of `I`'s calldata equals `sel`. -/
abbrev selIs (I : ExecutionEnv) (sel : ByteArray) : Prop := (sel == I.calldata.extract 0 4) = true

/-- PausableBench function selectors, indexed in bytecode dispatch-arm order. -/
def pausableSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x3f, 0x4b, 0xa8, 0x3a]⟩  -- unpause()
  | 1 => ⟨#[0x5c, 0x97, 0x5a, 0xbb]⟩  -- paused()
  | 2 => ⟨#[0x84, 0x56, 0xcb, 0x59]⟩  -- pause()
  | 3 => ⟨#[0x9b, 0xb8, 0xbc, 0xec]⟩  -- guardedWhenNotPaused()
  | _ => ⟨#[0xdd, 0xf7, 0x03, 0x09]⟩  -- guardedWhenPaused()

/-- The selector word of each dispatch arm, in bytecode order. -/
def pausableSelNat : ℕ → ℕ
  | 0 => 1061922874
  | 1 => 1553423035
  | 2 => 2220280665
  | 3 => 2612575468
  | _ => 3723952905

/-- The body entry pc of each dispatch arm. -/
def pausableBodyPc : ℕ → ℕ
  | 0 => 89
  | 1 => 99
  | 2 => 125
  | 3 => 133
  | _ => 141

/-! ### Shared source-level storage and ABI helpers -/

theorem pausableEvalPausedFalse (evm : EVM.State) (locals : Store)
    (hzero : pausedWord evm.accountMap evm.executionEnv = ⟨0⟩)
    (hlocals : locals.get? "_paused" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage pausedRef) =
      .ok (.bool false) := by
  have hstorageZero :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ =
        ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hzero
  have her : evalStorageRef config { contract := contract, locals := locals } evm pausedRef =
      .ok { base := "_paused", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pausedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_paused", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := hlocals) (her := her) (hty := hty)
    (hloc := by rfl), storageLocLoad_bool_offset0_false evm ⟨0⟩ hstorageZero]

theorem pausableEvalPausedTrue (evm : EVM.State) (locals : Store)
    (hnz : pausedWord evm.accountMap evm.executionEnv ≠ ⟨0⟩)
    (hlocals : locals.get? "_paused" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage pausedRef) =
      .ok (.bool true) := by
  have hstorageNz :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) ⟨255⟩ ≠
        ⟨0⟩ := by
    simpa [pausedWord, pausedRawWord, Stele.EVM.storageLoad] using! hnz
  have her : evalStorageRef config { contract := contract, locals := locals } evm pausedRef =
      .ok { base := "_paused", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pausedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_paused", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := hlocals) (her := her) (hty := hty)
    (hloc := by rfl), storageLocLoad_bool_offset0_true evm ⟨0⟩ hstorageNz]

theorem pausableEvalWhenNotPausedTrue (evm : EVM.State) (locals : Store)
    (hzero : pausedWord evm.accountMap evm.executionEnv = ⟨0⟩)
    (hlocals : locals.get? "_paused" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.unary .not (.storage pausedRef)) = .ok (.bool true) := by
  simp [evalExpr?, EvalResult.bind, bind, pausableEvalPausedFalse evm locals hzero hlocals,
    evalUnaryOp?]
  rfl

theorem pausableEvalWhenNotPausedFalse (evm : EVM.State) (locals : Store)
    (hnz : pausedWord evm.accountMap evm.executionEnv ≠ ⟨0⟩)
    (hlocals : locals.get? "_paused" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.unary .not (.storage pausedRef)) = .ok (.bool false) := by
  simp [evalExpr?, EvalResult.bind, bind, pausableEvalPausedTrue evm locals hnz hlocals,
    evalUnaryOp?]
  rfl

/-- Arm `j`'s selector equality agrees with the calldata byte comparison. -/
theorem pausableArmEq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (j : ℕ) (hj : j < 5) :
    UInt256.eq (UInt256.ofNat (pausableSelNat j)) (pausableSelWord I)
      = if (pausableSelBytes j == I.calldata.extract 0 4) then ⟨1⟩ else ⟨0⟩ := by
  interval_cases j <;> exact evmSelectorDecode hsz _ _ _ _ _ (by decide)

/-- Selector identification for the linear dispatcher. -/
theorem pausableMatches {I : ExecutionEnv} (i : ℕ) (hi : i < 5)
    (hsz : 4 ≤ I.calldata.size)
    (hsel : (pausableSelBytes i == I.calldata.extract 0 4) = true) :
    (∀ j, j < i →
      UInt256.eq (UInt256.ofNat (pausableSelNat j)) (pausableSelWord I) = ⟨0⟩)
    ∧ UInt256.eq (UInt256.ofNat (pausableSelNat i)) (pausableSelWord I) ≠ ⟨0⟩ := by
  have hci : I.calldata.extract 0 4 = pausableSelBytes i :=
    (byteArray_eq_of_beq hsel).symm
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [pausableArmEq I hsz j (by omega), hci]
    interval_cases i <;> interval_cases j <;> decide
  · rw [pausableArmEq I hsz i hi, hci]
    interval_cases i <;> decide

open pausableBenchBlocks in
/-- The solc prologue (blocks 0 and 15): free pointer, callvalue and calldata-size guards. -/
theorem pausableReachSelector {σ A I} {g : Sat256}
    (hcode : I.code = pausableBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ k C, RD fork pausableBenchBytecode I g (initState σ g A I) (UInt256.ofNat 25) []
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have r0 : RD fork pausableBenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := pausableBench_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact ⟨_, _, pausableBench_block_15_fallthrough (by rd_stack)
    (lt_four_eq_zero_of_ge hsz hsize) r1⟩

open pausableBenchBlocks in
/-- The prologue, then the linear dispatcher (blocks 25, 41, 52, 63, 74) to arm `i`'s body. -/
theorem pausableReachBody {σ A I} {g : Sat256}
    (i : ℕ) (hi4 : i ≤ 4)
    (hcode : I.code = pausableBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (heq0 : ∀ j, j < i →
      UInt256.eq (UInt256.ofNat (pausableSelNat j)) (pausableSelWord I) = ⟨0⟩)
    (htake : UInt256.eq (UInt256.ofNat (pausableSelNat i)) (pausableSelWord I) ≠ ⟨0⟩) :
    ∃ k C, RD fork pausableBenchBytecode I g (initState σ g A I)
        (UInt256.ofNat (pausableBodyPc i))
        [pausableSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r25⟩ := pausableReachSelector (fork := fork) (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  interval_cases i
  · exact ⟨_, _, pausableBench_block_25_taken (by rd_stack) htake r25⟩
  · have r41 := pausableBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    exact ⟨_, _, pausableBench_block_41_taken (by rd_stack) htake r41⟩
  · have r41 := pausableBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    have r52 := pausableBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
    exact ⟨_, _, pausableBench_block_52_taken (by rd_stack) htake r52⟩
  · have r41 := pausableBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    have r52 := pausableBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
    have r63 := pausableBench_block_52_fallthrough (by rd_stack) (heq0 2 (by omega)) r52
    exact ⟨_, _, pausableBench_block_63_taken (by rd_stack) htake r63⟩
  · have r41 := pausableBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    have r52 := pausableBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
    have r63 := pausableBench_block_52_fallthrough (by rd_stack) (heq0 2 (by omega)) r52
    have r74 := pausableBench_block_63_fallthrough (by rd_stack) (heq0 3 (by omega)) r63
    exact ⟨_, _, pausableBench_block_74_taken (by rd_stack) htake r74⟩

/-! ## Shared dispatch and revert traces -/

theorem pausableDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg contract cd = none := by
  rw [dispatchMsg_eq_dispatchList contract cd (by rfl)]
  change dispatchList
    [guardedWhenNotPausedTransition, guardedWhenPausedTransition, pauseTransition,
      pausedTransition, unpauseTransition] cd = none
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rw [selectorOf, guardedWhenNotPausedSelectorBytes]; rfl
    · rw [selectorOf, guardedWhenPausedSelectorBytes]; rfl
    · rw [selectorOf, pauseSelectorBytes]; rfl
    · rw [selectorOf, pausedSelectorBytes]; rfl
    · rw [selectorOf, unpauseSelectorBytes]; rfl) h

theorem pausableDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 5 → (pausableSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg contract cd = none := by
  apply dispatchMsg_none_of_all_ne (hfallback := by rfl)
  intro t ht
  simp [contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, guardedWhenNotPausedSelectorBytes]
    simpa [pausableSelBytes] using hnm 3 (by omega)
  · rw [selectorOf, guardedWhenPausedSelectorBytes]
    simpa [pausableSelBytes] using hnm 4 (by omega)
  · rw [selectorOf, pauseSelectorBytes]; simpa [pausableSelBytes] using hnm 2 (by omega)
  · rw [selectorOf, pausedSelectorBytes]; simpa [pausableSelBytes] using hnm 1 (by omega)
  · rw [selectorOf, unpauseSelectorBytes]; simpa [pausableSelBytes] using hnm 0 (by omega)

theorem pausableBodyReverts_nonPayable
    (t : TransitionDecl) (ht : t ∈ contract.transitions)
    (evm : EVM.State) (locals : Store) (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals t.body .reverted := by
  simp [contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    exact bodyReverts_nonPayable h

open pausableBenchBlocks in
theorem pausableX_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = pausableBenchBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork pausableBenchBytecode g (initState σ g A I) := by
  have r0 : RD fork pausableBenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := pausableBench_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0
  exact pausableBench_block_12 (by rd_stack) r1

open pausableBenchBlocks in
theorem pausableX_short {σ A I} {g : Sat256}
    (hcode : I.code = pausableBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : I.calldata.size < 4) :
    RDrev fork pausableBenchBytecode g (initState σ g A I) := by
  have r0 : RD fork pausableBenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := pausableBench_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := pausableBench_block_15_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1
  exact pausableBench_block_85 (by rd_stack) r2

open pausableBenchBlocks in
theorem pausableX_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = pausableBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 5 → (pausableSelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork pausableBenchBytecode g (initState σ g A I) := by
  have heq0 : ∀ j, j < 5 →
      UInt256.eq (UInt256.ofNat (pausableSelNat j)) (pausableSelWord I) = ⟨0⟩ := by
    intro j hj
    rw [pausableArmEq I hsz j hj, hnm j hj]
    rfl
  obtain ⟨_, _, r25⟩ := pausableReachSelector (fork := fork) (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  have r41 := pausableBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
  have r52 := pausableBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
  have r63 := pausableBench_block_52_fallthrough (by rd_stack) (heq0 2 (by omega)) r52
  have r74 := pausableBench_block_63_fallthrough (by rd_stack) (heq0 3 (by omega)) r63
  have r85 := pausableBench_block_74_fallthrough (by rd_stack) (heq0 4 (by omega)) r74
  exact pausableBench_block_85 (by rd_stack) r85

theorem pausableNonPayable {σ A I} {g : UInt256}
    (hcode : I.code = pausableBenchBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    runtimeRefinementFor fork config contract σ g A I := by
  exact (pausableX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivElim hcode
    fun _ _ hrev => by
      by_cases hdisp : dispatchMsg contract I.calldata = none
      · exact reEquiv_noDispatch hdisp hrev
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
        have htmem : t ∈ contract.transitions := by
          rw [dispatchMsg_eq_dispatchList contract I.calldata (by rfl)] at ht
          exact dispatchList_some_mem ht
        by_cases hdec : decodeCalldata (t.params.map Param.name)
            (transitionSignature t).paramTypes I.calldata = none
        · exact reEquiv_decodingFailed ht hdec hrev
        · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
          exact reEquiv_execution ht hca
            (pausableBodyReverts_nonPayable t htmem
              (initState σ (Sat256.ofUInt256 g) A I)
              callargs (by simp only [initState]; exact hwv))
            (by rw [hrev]; exact execResultsEquiv.revert rfl rfl)

theorem pausableShortRevert {σ A I} {g : UInt256}
    (hcode : I.code = pausableBenchBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    runtimeRefinementFor fork config contract σ g A I := by
  exact (pausableX_short (g := Sat256.ofUInt256 g) hcode hwv hsz).reEquivNoDispatch hcode
    (pausableDispatch_none_short hsz)

theorem pausableNoDispatch {σ A I} {g : UInt256}
    (hcode : I.code = pausableBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hnm : ∀ i, i < 5 → (pausableSelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork config contract σ g A I := by
  by_cases hsz : 4 ≤ I.calldata.size
  · exact (pausableX_noMatch (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hnm)
      |>.reEquivNoDispatch hcode (pausableDispatch_none_nomatch hnm)
  · have hshort : I.calldata.size < 4 := by omega
    exact (pausableX_short (g := Sat256.ofUInt256 g) hcode hwv hshort)
      |>.reEquivNoDispatch hcode (pausableDispatch_none_short hshort)

end OpenZeppelinBench.Pausable

namespace OpenZeppelinBench.Pausable

open pausableBenchBlocks

/-! ## PausableBench shared routines -/

/-- The masked `_paused` byte as the generated summaries compute it. -/
theorem pausableMask (σ : AccountMap) (I : ExecutionEnv) :
    UInt256.land (UInt256.ofNat 255) (pausedRawWord σ I) = pausedWord σ I := by
  rw [Reasoning.Theory.u256_land_comm]
  rfl

/-- The solc bool return epilogue (block 105) over the free-pointer memory returns the word
    `isZero (isZero x)`. -/
theorem pausableReturnBool105 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {x : UInt256} {R : List UInt256} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 105) (x :: R) solcFreePtrMem
        aw rdata σ k C)
    (hov : R.length + 3 ≤ 1024) :
    RDret fork pausableBenchBytecode g s0 σ
      (UInt256.toByteArray (UInt256.isZero (UInt256.isZero x))) := by
  have r := pausableBench_block_105 hov h
  have h64 : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ := solcFreePtrMem_mload64
  have hw : (UInt256.isZero (UInt256.isZero x)).toByteArray.write 0 solcFreePtrMem
      (memLoad (UInt256.ofNat 64) solcFreePtrMem).toNat 32 =
      solcReturnMem (UInt256.isZero (UInt256.isZero x)) := by
    rw [h64]; rfl
  rw [hw, h64, show memLoad (UInt256.ofNat 64) (solcReturnMem (UInt256.isZero (UInt256.isZero x)))
      = ⟨128⟩ from solcReturnMem_mload64 _,
    show (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat = 32 by decide,
    show (⟨128⟩ : UInt256).toNat = 128 from rfl, solcReturnMem_read128] at r
  exact r

/-- The `whenNotPaused` modifier (block 332) with `_paused` clear jumps (block 157) to its
    return address. -/
theorem pausableWhenNotPausedPass {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 332) (ret :: R) mem aw rdata σ k C)
    (hzero : pausedWord σ ee = ⟨0⟩)
    (hret : (D_J pausableBenchBytecode 0).contains ret = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ k' C', RD fork pausableBenchBytecode ee g s0 ret R mem aw rdata σ k' C' := by
  obtain ⟨_, _, r157⟩ := pausableBench_block_332_taken (by rd_stack)
    (by
      show UInt256.isZero (UInt256.land (UInt256.ofNat 255) (pausedRawWord σ ee)) ≠ _
      rw [pausableMask, hzero]; decide) h
  exact ⟨_, _, pausableBench_block_157 (by rd_stack) hret r157⟩

/-- The `whenPaused` modifier (block 367) with `_paused` set jumps (block 157) to its return
    address. -/
theorem pausableWhenPausedPass {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 367) (ret :: R) mem aw rdata σ k C)
    (hnz : pausedWord σ ee ≠ ⟨0⟩)
    (hret : (D_J pausableBenchBytecode 0).contains ret = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ k' C', RD fork pausableBenchBytecode ee g s0 ret R mem aw rdata σ k' C' := by
  obtain ⟨_, _, r157⟩ := pausableBench_block_367_taken (by rd_stack)
    (by
      show UInt256.land (UInt256.ofNat 255) (pausedRawWord σ ee) ≠ _
      rw [pausableMask]; exact hnz) h
  exact ⟨_, _, pausableBench_block_157 (by rd_stack) hret r157⟩

/-- The `whenNotPaused` modifier with `_paused` set reverts (blocks 332, 343). -/
theorem pausableWhenNotPausedRevert {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {R : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 332) R mem aw rdata σ k C)
    (hnz : pausedWord σ ee ≠ ⟨0⟩)
    (hov : R.length + 3 ≤ 1024) :
    RDrev fork pausableBenchBytecode g s0 := by
  obtain ⟨_, _, r343⟩ := pausableBench_block_332_fallthrough (by rd_stack)
    (by
      show UInt256.isZero (UInt256.land (UInt256.ofNat 255) (pausedRawWord σ ee)) = _
      rw [pausableMask]; exact isZero_eq_zero_of_ne hnz) h
  exact pausableBench_block_343 hov r343

/-- The `whenPaused` modifier with `_paused` clear reverts (blocks 367, 377). -/
theorem pausableWhenPausedRevert {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {R : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork pausableBenchBytecode ee g s0 (UInt256.ofNat 367) R mem aw rdata σ k C)
    (hzero : pausedWord σ ee = ⟨0⟩)
    (hov : R.length + 3 ≤ 1024) :
    RDrev fork pausableBenchBytecode g s0 := by
  obtain ⟨_, _, r377⟩ := pausableBench_block_367_fallthrough (by rd_stack)
    (by
      show UInt256.land (UInt256.ofNat 255) (pausedRawWord σ ee) = _
      rw [pausableMask]; exact hzero) h
  exact pausableBench_block_377 hov r377

end OpenZeppelinBench.Pausable
