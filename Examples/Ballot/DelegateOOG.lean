import Reasoning.Reach
import Examples.Ballot.DelegateChain

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

namespace Ballot

/-! ## Nonterminal delegate-chain out-of-gas branch -/

open ballotBlocks in
theorem ballotDelegateX_loopContinueFrom972CurrentCost {σ A I}
    {g : Sat256} {sel old w : UInt256} {k C : ℕ}
    (hcanon : w.toNat < EVM.addressModulus)
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hnotSender : delegateVoterDelegateWord σ I w ≠ delegateSourceWord I)
    (hreach : RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I old) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C',
      C + 1 ≤ C' ∧
        RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
          [delegateSenderSlot I, delegateVoterDelegateWord σ I w, ⟨156⟩, sel]
          (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  unfold delegateCurrentLoopMem at hreach ⊢
  have haw : M (M (M (UInt256.ofNat 3) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32)
      (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64) = UInt256.ofNat 3 := by decide
  have hpc : ∀ p : ℕ, p < 10000 → UInt256.ofNat (p + 1) = UInt256.ofNat p + ⟨1⟩ := fun p hp => by
    apply u256_inj
    rw [uadd_toNat, ulit_toNat' _ (by unfold UInt256.size; omega),
      ulit_toNat' _ (by unfold UInt256.size; omega)]
    exact (Nat.mod_eq_of_lt (by unfold UInt256.size; omega)).symm
  -- `voters[w]` hashing and the `SLOAD` of its packed slot (pc 972 → 1002)
  have r1 := ballot_seg_972_1001 (by rd_stack) hreach
  simp only [rd_block, delegateLoopHashMem_evm_fromOld _ _ _ hcanon,
    delegateLoopKeccak_evm _ _ hcanon, haw] at r1
  obtain ⟨_, C2, hC2, r2⟩ := r1.sloadMono
    ((Examples.Ballot.Bytecode.decodes_code (t := 972) rfl).drop 23 1001 rfl).head (by rd_stack)
  rw [← hpc 1001 (by omega)] at r2
  -- the delegate is nonzero: fall through to the cycle check (pc 1002 → 1013)
  have r3 := ballot_seg_1002_1013_fallthrough (by rd_stack)
    (by rw [delegateVoterDelegate_evm]; exact isZero_eq_zero_of_ne hnext) r2
  -- re-hash `voters[w]` and `SLOAD` its packed slot again (pc 1013 → 1042)
  have r4 := ballot_seg_1013_1041 (by rd_stack) r3
  simp only [rd_block, delegateLoopHashMem_evm_againL _ _ hcanon,
    delegateLoopKeccak_evm _ _ hcanon, haw] at r4
  obtain ⟨_, C5, hC5, r5⟩ := r4.sloadMono
    ((Examples.Ballot.Bytecode.decodes_code (t := 972) rfl).drop 53 1041 rfl).head (by rd_stack)
  rw [← hpc 1041 (by omega)] at r5
  -- the delegate is not the sender: back to the loop head (pc 1042 → 1129 → 972)
  have r6 := ballot_seg_1042_1058_taken (by rd_stack)
    (by
      rw [delegateVoterDelegate_evmL]
      exact u256_sub_ne_zero_of_ne hnotSender) r5
  simp only [rd_block, delegateVoterDelegate_evmL] at r6
  exact ⟨_, _, by omega, ballot_block_1129 (by rd_stack) r6⟩

theorem ballotDelegateChainReachHeaderStepsFromFirstCost {σ A I}
    {g : Sat256} {sel : UInt256} {k C : ℕ} (n : Nat)
    (hcontinue : ∀ i, 1 ≤ i → i < 1 + n → delegateChainContinuesAt σ I i)
    (hreach : RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      (delegateChainStack σ I sel 1) (delegateChainHeaderMem σ I 1)
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C',
      C + n ≤ C' ∧
        RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
          (delegateChainStack σ I sel (1 + n)) (delegateChainHeaderMem σ I (1 + n))
          (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  induction n generalizing k C with
  | zero =>
    exact ⟨k, C, by omega, by simpa using hreach⟩
  | succ n ih =>
    have hcontinuePrev : ∀ i, 1 ≤ i → i < 1 + n → delegateChainContinuesAt σ I i := by
      intro i hi hlt
      exact hcontinue i hi (by omega)
    obtain ⟨kn, Cn, hCn, hrdn⟩ := ih hcontinuePrev hreach
    have hstepContinue : delegateChainContinuesAt σ I (1 + n) :=
      hcontinue (1 + n) (by omega) (by omega)
    obtain ⟨hnext, hnotSender⟩ := hstepContinue
    obtain ⟨k', C', hC', hrd'⟩ :=
      ballotDelegateX_loopContinueFrom972CurrentCost
        (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
        (old := delegateChainPrev σ I (1 + n)) (w := delegateChainWord σ I (1 + n))
        (delegateChainWord_canonical_of_pos σ I (by omega))
        (by simpa [delegateChainContinuesAt] using hnext)
        (by simpa [delegateChainContinuesAt] using hnotSender)
        (by
          simpa [delegateChainStack, delegateChainHeaderMem] using hrdn)
    refine ⟨k', C', ?_, ?_⟩
    · omega
    · simpa [delegateChainStack, delegateChainHeaderMem, delegateChainPrev_succ,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrd'

theorem ballotDelegateChainOOGFrom972First {σ A I}
    {g : Sat256} {sel : UInt256}
    (hcontinue : ∀ i, 1 ≤ i → i ≤ g.toNat + 1 → delegateChainContinuesAt σ I i)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      (delegateChainStack σ I sel 1) (delegateChainHeaderMem σ I 1)
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    X fork (g.toNat + 1) (D_J ballotBytecode 0) (initState σ g A I) =
      .error .OutOfGass := by
  obtain ⟨k0, C0, hrd0⟩ := hreach
  obtain ⟨k', C', hC', hrd'⟩ :=
    ballotDelegateChainReachHeaderStepsFromFirstCost
      (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
      (k := k0) (C := C0) (g.toNat + 1)
      (by
        intro i hi hlt
        exact hcontinue i hi (by omega))
      hrd0
  exact RD.oog_of_cost_gt hrd' (by omega)

theorem ballotDelegateChainOOGFrom245 {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hnext0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hcycle0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ delegateSourceWord I)
    (hcontinue : ∀ i, 1 ≤ i → i ≤ g.toNat + 1 → delegateChainContinuesAt σ I i)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    X fork (g.toNat + 1) (D_J ballotBytecode 0) (initState σ g A I) =
      .error .OutOfGass := by
  have hfirst := ballotDelegateChainReachFirstFrom245
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hbig hcanon hweight hvoted hnotself hnext0 hcycle0 hreach
  exact ballotDelegateChainOOGFrom972First
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hcontinue hfirst

end Ballot
