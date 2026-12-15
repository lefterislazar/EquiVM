import Examples.OpenZeppelinBench.Ownable2Step.Selectors
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.SteleBody
import Mathlib.Tactic.IntervalCases
import Examples.OpenZeppelinBench.Ownable2Step.RuntimeBlocks_001

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

/-! ## Ownable2StepBench-wide dispatch, ABI, and return helpers -/

/-- The 4-byte function selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev ownable2StepSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- The 4-byte selector of `I`'s calldata equals `sel`. -/
abbrev selIs (I : ExecutionEnv) (sel : ByteArray) : Prop := (sel == I.calldata.extract 0 4) = true

/-- Ownable2StepBench function selectors, indexed in bytecode dispatch-arm order. -/
def ownable2StepSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x71, 0x50, 0x18, 0xa6]⟩  -- renounceOwnership()
  | 1 => ⟨#[0x79, 0xba, 0x50, 0x97]⟩  -- acceptOwnership()
  | 2 => ⟨#[0x8d, 0xa5, 0xcb, 0x5b]⟩  -- owner()
  | 3 => ⟨#[0xe3, 0x0c, 0x39, 0x78]⟩  -- pendingOwner()
  | _ => ⟨#[0xf2, 0xfd, 0xe3, 0x8b]⟩  -- transferOwnership(address)

/-- The selector word of each dispatch arm, in bytecode order. -/
def ownable2StepSelNat : ℕ → ℕ
  | 0 => 1901074598
  | 1 => 2042253463
  | 2 => 2376452955
  | 3 => 3809229176
  | _ => 4076725131

/-- The body entry pc of each dispatch arm. -/
def ownable2StepBodyPc : ℕ → ℕ
  | 0 => 89
  | 1 => 99
  | 2 => 107
  | 3 => 147
  | _ => 164

/-- Arm `j`'s selector equality agrees with the calldata byte comparison. -/
theorem ownable2StepArmEq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (j : ℕ) (hj : j < 5) :
    UInt256.eq (UInt256.ofNat (ownable2StepSelNat j)) (ownable2StepSelWord I)
      = if (ownable2StepSelBytes j == I.calldata.extract 0 4) then ⟨1⟩ else ⟨0⟩ := by
  interval_cases j <;> exact evmSelectorDecode hsz _ _ _ _ _ (by decide)

/-- Selector identification for the linear dispatcher. -/
theorem ownable2StepMatches {I : ExecutionEnv} (i : ℕ) (hi : i < 5)
    (hsz : 4 ≤ I.calldata.size)
    (hsel : (ownable2StepSelBytes i == I.calldata.extract 0 4) = true) :
    (∀ j, j < i →
      UInt256.eq (UInt256.ofNat (ownable2StepSelNat j)) (ownable2StepSelWord I) = ⟨0⟩)
    ∧ UInt256.eq (UInt256.ofNat (ownable2StepSelNat i)) (ownable2StepSelWord I) ≠ ⟨0⟩ := by
  have hci : I.calldata.extract 0 4 = ownable2StepSelBytes i :=
    (byteArray_eq_of_beq hsel).symm
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [ownable2StepArmEq I hsz j (by omega), hci]
    interval_cases i <;> interval_cases j <;> decide
  · rw [ownable2StepArmEq I hsz i hi, hci]
    interval_cases i <;> decide

open ownable2StepBenchBlocks in
/-- The solc prologue (blocks 0 and 15): free pointer, callvalue and calldata-size guards. -/
theorem ownable2StepReachSelector {σ A I} {g : Sat256}
    (hcode : I.code = ownable2StepBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ k C, RD fork ownable2StepBenchBytecode I g (initState σ g A I) (UInt256.ofNat 25) []
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have r0 : RD fork ownable2StepBenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := ownable2StepBench_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact ⟨_, _, ownable2StepBench_block_15_fallthrough (by rd_stack)
    (lt_four_eq_zero_of_ge hsz hsize) r1⟩

open ownable2StepBenchBlocks in
/-- The prologue, then the linear dispatcher (blocks 25, 41, 52, 63, 74) to arm `i`'s body. -/
theorem ownable2StepReachBody {σ A I} {g : Sat256}
    (i : ℕ) (hi4 : i ≤ 4)
    (hcode : I.code = ownable2StepBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (heq0 : ∀ j, j < i →
      UInt256.eq (UInt256.ofNat (ownable2StepSelNat j)) (ownable2StepSelWord I) = ⟨0⟩)
    (htake : UInt256.eq (UInt256.ofNat (ownable2StepSelNat i)) (ownable2StepSelWord I) ≠ ⟨0⟩) :
    ∃ k C, RD fork ownable2StepBenchBytecode I g (initState σ g A I)
        (UInt256.ofNat (ownable2StepBodyPc i))
        [ownable2StepSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r25⟩ := ownable2StepReachSelector (fork := fork) (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  interval_cases i
  · exact ⟨_, _, ownable2StepBench_block_25_taken (by rd_stack) htake r25⟩
  · have r41 := ownable2StepBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    exact ⟨_, _, ownable2StepBench_block_41_taken (by rd_stack) htake r41⟩
  · have r41 := ownable2StepBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    have r52 := ownable2StepBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
    exact ⟨_, _, ownable2StepBench_block_52_taken (by rd_stack) htake r52⟩
  · have r41 := ownable2StepBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    have r52 := ownable2StepBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
    have r63 := ownable2StepBench_block_52_fallthrough (by rd_stack) (heq0 2 (by omega)) r52
    exact ⟨_, _, ownable2StepBench_block_63_taken (by rd_stack) htake r63⟩
  · have r41 := ownable2StepBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
    have r52 := ownable2StepBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
    have r63 := ownable2StepBench_block_52_fallthrough (by rd_stack) (heq0 2 (by omega)) r52
    have r74 := ownable2StepBench_block_63_fallthrough (by rd_stack) (heq0 3 (by omega)) r63
    exact ⟨_, _, ownable2StepBench_block_74_taken (by rd_stack) htake r74⟩

/-! ## Shared dispatch and revert traces -/

theorem ownable2StepDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg contract cd = none := by
  rw [dispatchMsg_eq_dispatchList contract cd (by rfl)]
  change dispatchList
    [acceptOwnershipTransition, ownerTransition, pendingOwnerTransition, renounceOwnershipTransition,
      transferOwnershipTransition] cd = none
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rw [selectorOf, acceptOwnershipSelectorBytes]; rfl
    · rw [selectorOf, ownerSelectorBytes]; rfl
    · rw [selectorOf, pendingOwnerSelectorBytes]; rfl
    · rw [selectorOf, renounceOwnershipSelectorBytes]; rfl
    · rw [selectorOf, transferOwnershipSelectorBytes]; rfl) h

theorem ownable2StepDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 5 → (ownable2StepSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg contract cd = none := by
  apply dispatchMsg_none_of_all_ne (hfallback := by rfl)
  intro t ht
  simp [contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, acceptOwnershipSelectorBytes]; simpa [ownable2StepSelBytes] using hnm 1 (by omega)
  · rw [selectorOf, ownerSelectorBytes]; simpa [ownable2StepSelBytes] using hnm 2 (by omega)
  · rw [selectorOf, pendingOwnerSelectorBytes]; simpa [ownable2StepSelBytes] using hnm 3 (by omega)
  · rw [selectorOf, renounceOwnershipSelectorBytes]; simpa [ownable2StepSelBytes] using hnm 0 (by omega)
  · rw [selectorOf, transferOwnershipSelectorBytes]; simpa [ownable2StepSelBytes] using hnm 4 (by omega)

theorem ownable2StepBodyReverts_nonPayable
    (t : TransitionDecl) (ht : t ∈ contract.transitions)
    (evm : EVM.State) (locals : Store) (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals t.body .reverted := by
  simp [contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    exact bodyReverts_nonPayable h

open ownable2StepBenchBlocks in
theorem ownable2StepX_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = ownable2StepBenchBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  have r0 : RD fork ownable2StepBenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := ownable2StepBench_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0
  exact ownable2StepBench_block_12 (by rd_stack) r1

open ownable2StepBenchBlocks in
theorem ownable2StepX_short {σ A I} {g : Sat256}
    (hcode : I.code = ownable2StepBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : I.calldata.size < 4) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  have r0 : RD fork ownable2StepBenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := ownable2StepBench_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := ownable2StepBench_block_15_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1
  exact ownable2StepBench_block_85 (by rd_stack) r2

open ownable2StepBenchBlocks in
theorem ownable2StepX_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = ownable2StepBenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 5 → (ownable2StepSelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork ownable2StepBenchBytecode g (initState σ g A I) := by
  have heq0 : ∀ j, j < 5 →
      UInt256.eq (UInt256.ofNat (ownable2StepSelNat j)) (ownable2StepSelWord I) = ⟨0⟩ := by
    intro j hj
    rw [ownable2StepArmEq I hsz j hj, hnm j hj]
    rfl
  obtain ⟨_, _, r25⟩ := ownable2StepReachSelector (fork := fork) (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  have r41 := ownable2StepBench_block_25_fallthrough (by rd_stack) (heq0 0 (by omega)) r25
  have r52 := ownable2StepBench_block_41_fallthrough (by rd_stack) (heq0 1 (by omega)) r41
  have r63 := ownable2StepBench_block_52_fallthrough (by rd_stack) (heq0 2 (by omega)) r52
  have r74 := ownable2StepBench_block_63_fallthrough (by rd_stack) (heq0 3 (by omega)) r63
  have r85 := ownable2StepBench_block_74_fallthrough (by rd_stack) (heq0 4 (by omega)) r74
  exact ownable2StepBench_block_85 (by rd_stack) r85

theorem ownable2StepNonPayable {σ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  exact (ownable2StepX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivElim hcode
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
            (ownable2StepBodyReverts_nonPayable t htmem
              (initState σ (Sat256.ofUInt256 g) A I)
              callargs (by simp only [initState]; exact hwv))
            (by rw [hrev]; exact execResultsEquiv.revert rfl rfl)

theorem ownable2StepShortRevert {σ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  exact (ownable2StepX_short (g := Sat256.ofUInt256 g) hcode hwv hsz).reEquivNoDispatch hcode
    (ownable2StepDispatch_none_short hsz)

theorem ownable2StepNoDispatch {σ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hnm : ∀ i, i < 5 → (ownable2StepSelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  by_cases hsz : 4 ≤ I.calldata.size
  · exact (ownable2StepX_noMatch (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hnm)
      |>.reEquivNoDispatch hcode (ownable2StepDispatch_none_nomatch hnm)
  · have hshort : I.calldata.size < 4 := by omega
    exact (ownable2StepX_short (g := Sat256.ofUInt256 g) hcode hwv hshort)
      |>.reEquivNoDispatch hcode (ownable2StepDispatch_none_short hshort)

/-! ## Address return helpers -/

def ownable2StepSetAddressWord (old addr : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot solcAddrMask)) (UInt256.land addr solcAddrMask)

def ownable2StepSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

theorem ownable2StepSourceWord_toNat (I : ExecutionEnv) :
    (ownable2StepSourceWord I).toNat = I.source.val := by
  unfold ownable2StepSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem ownable2StepSourceWord_canonical (I : ExecutionEnv) :
    (ownable2StepSourceWord I).toNat < EVM.addressModulus := by
  rw [ownable2StepSourceWord_toNat]
  exact I.source.isLt

theorem ownable2StepSource_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (ownable2StepSourceWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [ownable2StepSourceWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem ownable2StepMaskedAddress_eq_source_of_word_eq {w : UInt256} {I : ExecutionEnv}
    (h : UInt256.land w solcAddrMask = ownable2StepSourceWord I) :
    AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source := by
  rw [h, ownable2StepSource_ofNat]

theorem ownable2StepWord_eq_of_maskedAddress_eq_source {w : UInt256} {I : ExecutionEnv}
    (h : AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source) :
    UInt256.land w solcAddrMask = ownable2StepSourceWord I := by
  apply u256_inj
  have hcanon := solcAddrMask_result_canonical w
  have hval := congrArg Fin.val h
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat] at hval
  rw [ownable2StepSourceWord_toNat]
  rw [Nat.mod_eq_of_lt (by
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  exact hval

open ownable2StepBenchBlocks

/-! ## Ownable2StepBench shared routines -/

/-- The owner word (slot 0). -/
def ownable2StepOnlyOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

theorem ownable2StepMask_eq :
    UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1) =
      solcAddrMask := by
  decide

/-- Block form of clearing an address slot (offset 0). -/
theorem ownable2StepClearMask_eq (w : UInt256) :
    UInt256.land (UInt256.lnot solcAddrMask) w = ownable2StepSetAddressWord w ⟨0⟩ := by
  rw [ownable2StepSetAddressWord,
    show UInt256.land (⟨0⟩ : UInt256) solcAddrMask = ⟨0⟩ by decide, u256_lor_zero,
    Reasoning.Theory.u256_land_comm]

/-- Block form of writing an address into a slot (offset 0). -/
theorem ownable2StepSetMask_eq (w x : UInt256) :
    UInt256.lor (UInt256.land solcAddrMask x) (UInt256.land w (UInt256.lnot solcAddrMask)) =
      ownable2StepSetAddressWord w x := by
  rw [ownable2StepSetAddressWord, u256_lor_comm, Reasoning.Theory.u256_land_comm solcAddrMask x]

/-- The solc address return epilogue (block 119) over the free-pointer memory returns the
    address word `x & mask`. -/
theorem ownable2StepReturnAddress119 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {x : UInt256} {R : List UInt256} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork ownable2StepBenchBytecode ee g s0 (UInt256.ofNat 119) (x :: R) solcFreePtrMem
        aw rdata σ k C)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork ownable2StepBenchBytecode g s0 σ
      (UInt256.toByteArray (UInt256.land x solcAddrMask)) := by
  have r := ownable2StepBench_block_119 hov h
  have h64 : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ := solcFreePtrMem_mload64
  rw [ownable2StepMask_eq] at r
  have hw : (UInt256.land x solcAddrMask).toByteArray.write 0 solcFreePtrMem
      (memLoad (UInt256.ofNat 64) solcFreePtrMem).toNat 32 =
      solcReturnMem (UInt256.land x solcAddrMask) := by
    rw [h64]; rfl
  rw [hw, h64, show memLoad (UInt256.ofNat 64) (solcReturnMem (UInt256.land x solcAddrMask))
      = ⟨128⟩ from solcReturnMem_mload64 _,
    show (UInt256.sub (UInt256.ofNat 32 + ⟨128⟩) ⟨128⟩).toNat = 32 by decide,
    show (⟨128⟩ : UInt256).toNat = 128 from rfl, solcReturnMem_read128] at r
  exact r

/-- `onlyOwner` (block 387) with the caller the owner jumps (block 200) to its return address. -/
theorem ownable2StepOnlyOwnerPass {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    (h : RD fork ownable2StepBenchBytecode ee g s0 (UInt256.ofNat 387) (ret :: R) mem aw rdata
        σ k C)
    (howner : UInt256.land (ownable2StepOnlyOwnerWord σ ee) solcAddrMask =
        ownable2StepSourceWord ee)
    (hret : (D_J ownable2StepBenchBytecode 0).contains ret = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ k' C', RD fork ownable2StepBenchBytecode ee g s0 ret R mem aw rdata σ k' C' := by
  obtain ⟨_, _, r200⟩ := ownable2StepBench_block_387_taken (by rd_stack)
    (by
      show UInt256.eq (ownable2StepSourceWord ee)
        (UInt256.land _ (ownable2StepOnlyOwnerWord σ ee)) ≠ _
      rw [ownable2StepMask_eq, Reasoning.Theory.u256_land_comm, howner, u256_eq_refl]
      decide) h
  exact ⟨_, _, ownable2StepBench_block_200 (by rd_stack) hret r200⟩

/-- `onlyOwner` with the caller not the owner reverts with `OwnableUnauthorizedAccount`
    (blocks 387, 405, 254). -/
theorem ownable2StepOnlyOwnerRevert {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {R : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork ownable2StepBenchBytecode ee g s0 (UInt256.ofNat 387) R mem aw rdata σ k C)
    (howner : UInt256.land (ownable2StepOnlyOwnerWord σ ee) solcAddrMask ≠
        ownable2StepSourceWord ee)
    (hov : R.length + 4 ≤ 1024) :
    RDrev fork ownable2StepBenchBytecode g s0 := by
  obtain ⟨_, _, r405⟩ := ownable2StepBench_block_387_fallthrough (by rd_stack)
    (by
      show UInt256.eq (ownable2StepSourceWord ee)
        (UInt256.land _ (ownable2StepOnlyOwnerWord σ ee)) = _
      rw [ownable2StepMask_eq, Reasoning.Theory.u256_land_comm]
      exact u256_eq_of_ne (fun e => howner e.symm)) h
  exact ownable2StepBench_block_254 (by rd_stack) (ownable2StepBench_block_405 (by rd_stack) r405)

/-- Static mode: `_transferOwnership` (block 431) runs up to its first `SSTORE` and halts there. -/
theorem ownable2StepTransferStatic431 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork ownable2StepBenchBytecode ee g s0 (UInt256.ofNat 431) R mem aw rdata σ k C)
    (hperm : ee.perm = false) (hov : R.length + 9 ≤ 1024) :
    RDstatic fork ownable2StepBenchBytecode g s0 := by
  have d0 := Examples.OpenZeppelinBench.Ownable2Step.Bytecode.decodes_code (t := 431) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.not d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  exact RD.sstoreStatic r12 hperm d12.head (by evm_ov)

end OpenZeppelinBench.Ownable2Step
