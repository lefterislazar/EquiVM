import Examples.UniswapV2Pair.CommonCore
import Examples.UniswapV2Pair.RuntimeBlocks_006

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Reasoning.Reach

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

/-! ## Shared getter routines -/

/-- Bytecode shape for an external getter thunk that jumps to an internal getter routine. -/
@[reducible] def uniswapGetterEntryWf (pc returnPc routine : UInt256) : Prop :=
  solcGetterEntryWf UniswapV2Pair.uniswapV2PairBytecode pc returnPc routine

/-- Discharge a Uniswap getter external-thunk bytecode-shape proof. -/
macro "uniswap_getter_entry_wf" : term =>
  `(by
    unfold Reasoning.Reach.uniswapGetterEntryWf
    repeat' first | apply And.intro | native_decide)

theorem RD.uniswapGetterThunk {σ A I} {g : Sat256} {sel : UInt256}
    {entry returnPc routine : UInt256}
    (hreach : ∃ k C, RD fork UniswapV2Pair.uniswapV2PairBytecode I g
      (Reasoning.Theory.initState σ g A I) entry [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hentry : uniswapGetterEntryWf entry returnPc routine)
    (hroutine : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains routine = true) :
    ∃ k C, RD fork UniswapV2Pair.uniswapV2PairBytecode I g
      (Reasoning.Theory.initState σ g A I) routine (returnPc :: [sel])
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  exact RD.solcGetterThunk hreach hentry hroutine

/-! ## Shared lock-entry prefix -/

/-- Bytecode shape for Uniswap's optimizer-emitted reentrancy-lock success prefix.

The prefix checks storage slot 12 for `1`, jumps over the revert block, then stores `0` in slot 12.
It appears at the front of `skim`, `sync`, and the larger liquidity/swap routines.
-/
@[reducible] def uniswapLockEnterOkWf (pc okPc : UInt256) : Prop :=
  solcLockEnterOkWf UniswapV2Pair.uniswapV2PairBytecode pc okPc ⟨12⟩ ⟨1⟩ ⟨0⟩

/-- Discharge a Uniswap lock-entry success bytecode-shape proof. -/
macro "uniswap_lock_enter_ok_wf" : term =>
  `(by
    unfold Reasoning.Reach.uniswapLockEnterOkWf Reasoning.Reach.solcLockEnterOkWf
    repeat' first | apply And.intro | native_decide)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapLockEnterOk {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {pc okPc : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R mem aw rdata σ k C)
    (hwf : uniswapLockEnterOkWf pc okPc)
    (hperm : ee.perm = true)
    (hunlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hok : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains okPc = true)
    (hov : R.length + 2 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (okPc + UInt256.ofNat 6) R
      mem aw rdata (sstoreAccountMap ee.codeOwner σ ⟨12⟩ ⟨0⟩) k' C' := by
  exact RD.solcLockEnterOk h hwf hperm (by simpa [solcSlotWord] using hunlocked) hok hov

/-- Static-call twin of `RD.uniswapLockEnterOk`: halts at the lock-entry `SSTORE`. -/
theorem RD.uniswapLockEnterOkStatic {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {pc okPc : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R mem aw rdata σ k C)
    (hwf : uniswapLockEnterOkWf pc okPc)
    (hperm : ee.perm = false)
    (hunlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hok : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains okPc = true)
    (hov : R.length + 2 ≤ 1024) :
    RDstatic fork UniswapV2Pair.uniswapV2PairBytecode g s0 :=
  permSplit_false hperm
    (RD.solcLockEnterOkSplit h hwf (by simpa [solcSlotWord] using hunlocked) hok hov)

macro "uniswap_lock_enter_guard_wf" : term =>
  `(by
    unfold solcLockEnterGuardWf
    repeat' first | apply And.intro | native_decide)

macro "uniswap_lock_revert_tail_wf" : term =>
  `(by
    unfold solcErrorStringRevertTailWf solcLockEnterRevertPc
    repeat' first | apply And.intro | native_decide)

/-- Bytecode shape for the lock guard after a routine-specific prelude.

`mint` and `burn` enter at a `JUMPDEST` followed by a small stack setup before the standard
storage-slot-12 lock check.  This predicate starts at the `PUSH1 12` guard instruction.
-/
@[reducible] def uniswapLockEnterBodyGuardWf (pc okPc : UInt256) : Prop :=
  let p2 := pc + UInt256.ofNat 2
  let p3 := p2 + ⟨1⟩
  let p5 := p3 + UInt256.ofNat 2
  let p6 := p5 + ⟨1⟩
  let p9 := p6 + UInt256.ofNat 3
  decode UniswapV2Pair.uniswapV2PairBytecode pc =
      some (.Push .PUSH1, some (⟨12⟩, 1))
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode p2 = some (.SLOAD, .none)
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode p3 =
      some (.Push .PUSH1, some (⟨1⟩, 1))
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode p5 = some (.EQ, .none)
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode p6 =
      some (.Push .PUSH2, some (okPc, 2))
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode p9 = some (.JUMPI, .none)

@[reducible] def uniswapLockEnterBodyRevertPc (pc : UInt256) : UInt256 :=
  let p2 := pc + UInt256.ofNat 2
  let p3 := p2 + ⟨1⟩
  let p5 := p3 + UInt256.ofNat 2
  let p6 := p5 + ⟨1⟩
  let p9 := p6 + UInt256.ofNat 3
  p9 + ⟨1⟩

macro "uniswap_lock_enter_body_guard_wf" : term =>
  `(by
    unfold uniswapLockEnterBodyGuardWf
    repeat' first | apply And.intro | native_decide)

macro "uniswap_lock_body_revert_tail_wf" : term =>
  `(by
    unfold solcErrorStringRevertTailWf uniswapLockEnterBodyRevertPc
    repeat' first | apply And.intro | native_decide)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapLockEnterBodyLocked {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {pc okPc : UInt256} {R : List UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hguard : uniswapLockEnterBodyGuardWf pc okPc)
    (htail :
      solcErrorStringRevertTailWf UniswapV2Pair.uniswapV2PairBytecode
        (uniswapLockEnterBodyRevertPc pc) ⟨17⟩
        (⟨7267690950230416977285330377544234619217⟩ : UInt256) ⟨122⟩
        .PUSH17 17)
    (hlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) ≠
      ⟨1⟩)
    (hov : R.length + 5 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  rcases hguard with ⟨hd0, hd2, hd3, hd5, hd6, hd9⟩
  set lockedWord := solcSlotWord σ ee ⟨12⟩ with hlockedWord
  have hlockedWord_ne : lockedWord ≠ ⟨1⟩ := by
    simpa [solcSlotWord, hlockedWord] using hlocked
  have heqZero : UInt256.eq ⟨1⟩ lockedWord = ⟨0⟩ := by
    exact u256_eq_of_ne (by intro hbad; exact hlockedWord_ne hbad.symm)
  have rd2 := h.push1 ⟨12⟩ hd0 (by omega)
  obtain ⟨_, _, rd3₀⟩ := rd2.sload hd2 (by omega)
  have rd3 := rd3₀
  have hraw :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        lockedWord := by
    simpa [solcSlotWord] using hlockedWord.symm
  rw [hraw] at rd3
  have rd5 := rd3.push1 ⟨1⟩ hd3 (by simp only [List.length_cons]; omega)
  have rd6₀ := rd5.eq hd5 (by omega)
  have rd6 := rd6₀
  rw [heqZero] at rd6
  have rd9 := rd6.push2 okPc hd6 (by simp only [List.length_cons]; omega)
  have rdRevert₀ := rd9.jumpiNT hd9 (by decide : (⟨0⟩ : UInt256) = ⟨0⟩)
    (by omega)
  have rdRevert := by
    simpa [uniswapLockEnterBodyRevertPc] using rdRevert₀
  exact RD.solcErrorStringRevertTail rdRevert htail (by decide) (by rfl)
    solcFreePtrMem_size solcFreePtrMem_read64 (by omega)

/-- Bytecode shape for a lock guard body plus the success-side `SSTORE`. -/
@[reducible] def uniswapLockEnterBodyOkWf (pc okPc : UInt256) : Prop :=
  let pOk1 := okPc + ⟨1⟩
  let pOk3 := pOk1 + UInt256.ofNat 2
  let pOk5 := pOk3 + UInt256.ofNat 2
  let pOk6 := pOk5 + ⟨1⟩
  let pOk7 := pOk6 + ⟨1⟩
  uniswapLockEnterBodyGuardWf pc okPc
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode okPc = some (.JUMPDEST, .none)
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode pOk1 =
      some (.Push .PUSH1, some (⟨0⟩, 1))
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode pOk3 =
      some (.Push .PUSH1, some (⟨12⟩, 1))
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode pOk5 = some (.DUP2, .none)
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode pOk6 = some (.SWAP1, .none)
  ∧ decode UniswapV2Pair.uniswapV2PairBytecode pOk7 = some (.SSTORE, .none)

macro "uniswap_lock_enter_body_ok_wf" : term =>
  `(by
    unfold uniswapLockEnterBodyOkWf uniswapLockEnterBodyGuardWf
    repeat' first | apply And.intro | native_decide)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapLockEnterBodyOkSplit {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {pc okPc : UInt256} {R : List UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hwf : uniswapLockEnterBodyOkWf pc okPc)
    (hunlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hok : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains okPc = true)
    (hov : R.length + 3 ≤ 1024) :
    (ee.perm = true ∧
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (okPc + UInt256.ofNat 8)
      (⟨0⟩ :: R) solcFreePtrMem (UInt256.ofNat 3) rdata
      (sstoreAccountMap ee.codeOwner σ ⟨12⟩ ⟨0⟩) k' C') ∨
      (ee.perm = false ∧ RDstatic fork UniswapV2Pair.uniswapV2PairBytecode g s0) := by
  rcases hwf with ⟨hguard, hdOk, hdOk1, hdOk3, hdOk5, hdOk6, hdOk7⟩
  rcases hguard with ⟨hd0, hd2, hd3, hd5, hd6, hd9⟩
  have rd2 := h.push1 ⟨12⟩ hd0 (by omega)
  obtain ⟨_, _, rd3₀⟩ := rd2.sload hd2 (by omega)
  have rd3 := rd3₀
  rw [hunlocked] at rd3
  have rd5 := rd3.push1 ⟨1⟩ hd3 (by simp only [List.length_cons]; omega)
  have rd6₀ := rd5.eq hd5 (by omega)
  have rd6 := rd6₀
  rw [uInt256_eq_self] at rd6
  have rd9 := rd6.push2 okPc hd6 (by simp only [List.length_cons]; omega)
  have rdOk := rd9.jumpiT hd9 one_ne_zero_uint hok (by omega)
  have rdOk1 := rdOk.jumpdest hdOk (by omega)
  have rdOk3 := rdOk1.push1 ⟨0⟩ hdOk1 (by omega)
  have rdOk5 := rdOk3.push1 ⟨12⟩ hdOk3 (by simp only [List.length_cons]; omega)
  have rdOk6 := rdOk5.dup2 hdOk5 (by omega)
  have rdOk7 := rdOk6.swap1 hdOk6 (by simp only [List.length_cons]; omega)
  by_cases hperm : ee.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rdOk7.sstoreStatic (by simpa using hperm) hdOk7 (by simp only [List.length_cons]; omega)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdAfter⟩ := rdOk7.sstore hperm hdOk7
    (by simp only [List.length_cons]; omega)
  have hpcOut :
      okPc + ⟨1⟩ + UInt256.ofNat 2 + UInt256.ofNat 2 + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ =
        okPc + UInt256.ofNat 8 := by
    rw [u256_add_assoc okPc ⟨1⟩ (UInt256.ofNat 2)]
    rw [u256_add_assoc okPc (⟨1⟩ + UInt256.ofNat 2) (UInt256.ofNat 2)]
    rw [u256_add_assoc okPc (⟨1⟩ + UInt256.ofNat 2 + UInt256.ofNat 2) ⟨1⟩]
    rw [u256_add_assoc okPc (⟨1⟩ + UInt256.ofNat 2 + UInt256.ofNat 2 + ⟨1⟩) ⟨1⟩]
    rw [u256_add_assoc okPc
      (⟨1⟩ + UInt256.ofNat 2 + UInt256.ofNat 2 + ⟨1⟩ + ⟨1⟩) ⟨1⟩]
    congr 1
  exact ⟨_, _, by simpa [hpcOut] using rdAfter⟩

theorem RD.uniswapLockEnterBodyOk {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {pc okPc : UInt256} {R : List UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hwf : uniswapLockEnterBodyOkWf pc okPc)
    (hperm : ee.perm = true)
    (hunlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hok : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains okPc = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (okPc + UInt256.ofNat 8)
      (⟨0⟩ :: R) solcFreePtrMem (UInt256.ofNat 3) rdata
      (sstoreAccountMap ee.codeOwner σ ⟨12⟩ ⟨0⟩) k' C' :=
  permSplit_true hperm (RD.uniswapLockEnterBodyOkSplit h hwf hunlocked hok hov)

/-- Static-call twin of `RD.uniswapLockEnterBodyOk`: halts at the lock-entry `SSTORE`. -/
theorem RD.uniswapLockEnterBodyOkStatic {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {pc okPc : UInt256} {R : List UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hwf : uniswapLockEnterBodyOkWf pc okPc)
    (hperm : ee.perm = false)
    (hunlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hok : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains okPc = true)
    (hov : R.length + 3 ≤ 1024) :
    RDstatic fork UniswapV2Pair.uniswapV2PairBytecode g s0 :=
  permSplit_false hperm (RD.uniswapLockEnterBodyOkSplit h hwf hunlocked hok hov)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapLockEnterLocked {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {pc okPc : UInt256} {R : List UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 pc R
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hguard :
      solcLockEnterGuardWf UniswapV2Pair.uniswapV2PairBytecode pc okPc ⟨12⟩ ⟨1⟩)
    (htail :
      solcErrorStringRevertTailWf UniswapV2Pair.uniswapV2PairBytecode
        (solcLockEnterRevertPc pc) ⟨17⟩
        (⟨7267690950230416977285330377544234619217⟩ : UInt256) ⟨122⟩
        .PUSH17 17)
    (hlocked :
      (σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) ≠
      ⟨1⟩)
    (hov : R.length + 6 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact RD.solcLockEnterLockedStringRevert
    (code := UniswapV2Pair.uniswapV2PairBytecode) (pc := pc) (okPc := okPc)
    (slot := ⟨12⟩) (unlocked := ⟨1⟩) (len := ⟨17⟩)
    (rawWord := (⟨7267690950230416977285330377544234619217⟩ : UInt256))
    (shift := ⟨122⟩) (word := UniswapV2Pair.uniswapLockRevertStringWord)
    (op := .PUSH17) (width := 17) (R := R) h
    hguard htail
    (by decide)
    (by simpa [solcSlotWord] using hlocked)
    (by rfl)
    hov

/-! ## Return wrappers

The external getter thunks jump to an internal routine and then to a shared ABI return wrapper
(pc 825 for addresses, 861 for words, 949 for `uint8`).  The wrappers are the generated block
summaries `uniswapV2Pair_block_825/861/949`; the lemmas below normalise their return data. -/

/-- Return data of solc's one-word return epilogue: `v` stored at the free pointer read from
`mem`, returned from the free pointer of the new memory. -/
theorem uniswapRetBytesOf {mem memout : ByteArray} {v : UInt256}
    (h64 : memLoad (UInt256.ofNat 64) mem = ⟨128⟩)
    (hout : v.toByteArray.write 0 mem 128 32 = memout)
    (h64' : memLoad (UInt256.ofNat 64) memout = ⟨128⟩)
    (hread : memout.readWithPadding 128 32 = v.toByteArray) :
    (v.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32).readWithPadding
        (memLoad (UInt256.ofNat 64)
          (v.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)).toNat
        (UInt256.ofNat 32 + UInt256.sub (memLoad (UInt256.ofNat 64) mem)
          (memLoad (UInt256.ofNat 64)
            (v.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))).toNat =
      v.toByteArray := by
  rw [h64, show (⟨128⟩ : UInt256).toNat = 128 from rfl, hout, h64',
    show (UInt256.ofNat 32 + UInt256.sub ⟨128⟩ ⟨128⟩).toNat = 32 by decide,
    show (⟨128⟩ : UInt256).toNat = 128 from rfl, hread]

/-- `uniswapRetBytesOf` over the initial free-pointer memory. -/
theorem uniswapRetBytes (v : UInt256) :
    (v.toByteArray.write 0 solcFreePtrMem (memLoad (UInt256.ofNat 64) solcFreePtrMem).toNat
        32).readWithPadding
        (memLoad (UInt256.ofNat 64)
          (v.toByteArray.write 0 solcFreePtrMem
            (memLoad (UInt256.ofNat 64) solcFreePtrMem).toNat 32)).toNat
        (UInt256.ofNat 32 + UInt256.sub (memLoad (UInt256.ofNat 64) solcFreePtrMem)
          (memLoad (UInt256.ofNat 64)
            (v.toByteArray.write 0 solcFreePtrMem
              (memLoad (UInt256.ofNat 64) solcFreePtrMem).toNat 32))).toNat =
      v.toByteArray :=
  uniswapRetBytesOf solcFreePtrMem_mload64 rfl (solcReturnMem_mload64 v)
    (solcReturnMem_read128 v)

theorem uniswapAddrMask_eq :
    UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1) =
      solcAddrMask := by
  decide

/-- Masking twice with the same mask. -/
theorem uniswapLand_land_self (m w : UInt256) :
    UInt256.land (UInt256.land m w) m = UInt256.land w m := by
  apply u256_inj
  rw [uland_toNat, uland_toNat, uland_toNat, Nat.land_comm m.toNat w.toNat, Nat.land_assoc,
    Nat.and_self]

/-- Uniswap's address-return wrapper at pc 825. -/
theorem RD.uniswapReturnAddress825 {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val ret : UInt256} {R : List UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨825⟩ (val :: ret :: R)
        solcFreePtrMem (UInt256.ofNat 3) rdata acc k C)
    (hov : R.length + 9 ≤ 1024) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0 acc
      (UInt256.toByteArray (UInt256.land val solcAddrMask)) := by
  have r := uniswapV2PairBlocks.uniswapV2Pair_block_825 (by simp only [List.length_cons]; omega) h
  rwa [uniswapAddrMask_eq, uniswapRetBytes] at r

/-- Uniswap's uint256-return wrapper at pc 861. -/
theorem RD.uniswapReturnWord861 {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val ret : UInt256} {R : List UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨861⟩ (val :: ret :: R)
        solcFreePtrMem (UInt256.ofNat 3) rdata acc k C)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0 acc (UInt256.toByteArray val) := by
  have r := uniswapV2PairBlocks.uniswapV2Pair_block_861 (by simp only [List.length_cons]; omega) h
  rwa [uniswapRetBytes] at r

theorem RD.uniswapReturnWord861FromMem {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val ret : UInt256} {R : List UInt256} {mem memout rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨861⟩ (val :: ret :: R)
        mem (UInt256.ofNat 3) rdata acc k C)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32)))
        = ⟨128⟩)
    (hmemout : (UInt256.toByteArray val).write 0 mem 128 32 = memout)
    (hmemoutLoad64 :
      (if (⟨64⟩ : UInt256).toNat ≥ memout.size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian (memout.readWithPadding (⟨64⟩ : UInt256).toNat 32)))
        = ⟨128⟩)
    (hread128 : memout.readWithPadding 128 32 = UInt256.toByteArray val)
    (hov : R.length + 5 ≤ 1024) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0 acc (UInt256.toByteArray val) := by
  have r := uniswapV2PairBlocks.uniswapV2Pair_block_861 (by simp only [List.length_cons]; omega) h
  rwa [uniswapRetBytesOf hmload64 hmemout hmemoutLoad64 hread128] at r

/-- Uniswap's uint8-return wrapper for `decimals()` at pc 949. -/
theorem RD.uniswapReturnUint8_949 {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val ret : UInt256} {R : List UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨949⟩ (val :: ret :: R)
        solcFreePtrMem (UInt256.ofNat 3) rdata acc k C)
    (hov : R.length + 9 ≤ 1024) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0 acc
      (UInt256.toByteArray (UInt256.land val ⟨255⟩)) := by
  have r := uniswapV2PairBlocks.uniswapV2Pair_block_949 (by simp only [List.length_cons]; omega) h
  rwa [uniswapRetBytes] at r

/-- The value an address-slot getter routine leaves on the stack, after the 825 wrapper's mask. -/
theorem uniswapAddressSlotWord_eq (slot : UInt256) (σ : AccountMap) (I : ExecutionEnv) :
    UInt256.land (UInt256.land
        (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))
        (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
          (fun ac => ac.storage.getD slot (⟨0⟩ : UInt256)))) solcAddrMask =
      solcAddressSlotWord slot σ I := by
  rw [uniswapAddrMask_eq, uniswapLand_land_self]
  rfl

end Reasoning.Reach

namespace UniswapV2Pair

theorem uniswapAddressGetterBodyCore
    {σ A I} {g : UInt256}
    {transition : TransitionDecl} {slot : UInt256}
    (hcode : I.code = uniswapV2PairBytecode)
    (hdispatch : dispatchMsg contract I.calldata = some transition)
    (hdecode :
      config.externalABI.decodeCalldata? (transition.params.map Param.name)
        (transitionSignature transition).paramTypes I.calldata = some ∅)
    (hx : RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) σ
      (UInt256.toByteArray (solcAddressSlotWord slot σ I)))
    (hreturn : transition.returnType = [addr])
    (hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ transition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.address (AccountAddress.ofNat
            (solcAddressSlotWord slot σ I).toNat))]))) :
    runtimeRefinementFor fork config contract σ g A I := by
  have henc :
      returnEquiv (UInt256.toByteArray (solcAddressSlotWord slot σ I))
        (some [(.address (AccountAddress.ofNat (solcAddressSlotWord slot σ I).toNat))])
        transition.returnType := by
    rw [hreturn]
    simpa [solcAddressSlotWord] using
      (returnEquiv_of_encode
        (solcAddressReturnEncoding (addrTy := addr) rfl (solcSlotWordAt slot σ I)))
  exact hx.reEquivExecution hcode hdispatch hdecode hbody henc

theorem uniswapUint256GetterBodyCore
    {σ A I} {g : UInt256}
    {transition : TransitionDecl} {w : UInt256}
    (hcode : I.code = uniswapV2PairBytecode)
    (hdispatch : dispatchMsg contract I.calldata = some transition)
    (hdecode :
      config.externalABI.decodeCalldata? (transition.params.map Param.name)
        (transitionSignature transition).paramTypes I.calldata = some ∅)
    (hx : RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) σ (UInt256.toByteArray w))
    (hreturn : transition.returnType = [uint256])
    (hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ transition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat w.toNat))]))) :
    runtimeRefinementFor fork config contract σ g A I := by
  have henc :
      returnEquiv (UInt256.toByteArray w) (some [(.int (Int.ofNat w.toNat))])
        transition.returnType := by
    rw [hreturn]
    exact returnEquiv_of_encode (by simpa [uint256] using! uint256ReturnEncoding w)
  exact hx.reEquivExecution hcode hdispatch hdecode hbody henc

theorem uniswapBytes32GetterBodyCore
    {σ A I} {g : UInt256}
    {transition : TransitionDecl} {w : UInt256}
    (hcode : I.code = uniswapV2PairBytecode)
    (hdispatch : dispatchMsg contract I.calldata = some transition)
    (hdecode :
      config.externalABI.decodeCalldata? (transition.params.map Param.name)
        (transitionSignature transition).paramTypes I.calldata = some ∅)
    (hx : RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) σ (UInt256.toByteArray w))
    (hreturn : transition.returnType = [bytes32])
    (hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ transition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE w))]))) :
    runtimeRefinementFor fork config contract σ g A I := by
  have henc :
      returnEquiv (UInt256.toByteArray w)
        (some [(.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE w))])
        transition.returnType := by
    rw [hreturn]
    exact returnEquiv_of_encode (by simpa [bytes32] using! bytes32ReturnEncoding w)
  exact hx.reEquivExecution hcode hdispatch hdecode hbody henc

end UniswapV2Pair
