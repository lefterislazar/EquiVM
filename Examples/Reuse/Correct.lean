import Reasoning.Storage
import Reasoning.WordArithmetic
import Examples.Reuse.Bytecode
import Examples.Reuse.RuntimeBlocks_001
import Examples.Reuse.RuntimeBlocks_002
import Examples.Reuse.CreationBlocks_001
import Examples.Reuse.Selectors
import Examples.Reuse.Initcode
import Examples.Reuse.Spec
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.EVMWord
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.SteleBody
import Reasoning.Stepping
import Reasoning.Reach
import Reasoning.Constructor
import Stele.Refine
import Mathlib.Tactic.IntervalCases

variable {fork : Ethereum.Fork}

/-!
# Reuse — correctness

The deployed (optimizer-on) runtime bytecode of `C` refines its Stele spec (`Reuse.cContract`) under
`cConfig`.

The point of this example is the **internal-call reuse** scenario: `f` is a public function (its own
external ABI entry) that `g` calls internally.  solc emits `f`'s body once as a shared routine, so
the proof should introduce a single `RD`-routine lemma for that body and apply it at *both* the
external-entry refinement (`f`) and the internal-call refinement (inside `g`) — without re-unfolding
`f`'s body.  See `C.sol` for the compiled-shape evidence.

The EVM traces chain the block summaries generated from the bytecode (`RuntimeBlocks_00*.lean`);
the shared body is the routine lemma `RD.cFRoutine`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

/-- The 4-byte selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev cSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- The single `uint256` ABI argument decoded from calldata offset 4. -/
abbrev cArgWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ : UInt256).toNat 32)

/-- The Stele value corresponding to `C`'s single `uint256` ABI argument. -/
abbrev cArgValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (cArgWord I).toNat)

/-- The decoded calldata store for `f(uint256)` and `g(uint256)`. -/
abbrev cArgStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "v" (cArgValue I)

/-- `C`'s selectors in bytecode dispatch order. -/
def cSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0xb3, 0xde, 0x64, 0x8b]⟩
  | _ => ⟨#[0xe4, 0x20, 0x26, 0x4a]⟩

/-- The word returned by the shared `f` routine on the EVM happy path. -/
abbrev cFResultWord (I : ExecutionEnv) : UInt256 :=
  UInt256.mul (cArgWord I) ⟨2⟩ + ⟨1⟩

/-- The Stele value returned by `f` on the happy path. -/
abbrev cFResultValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (cFResultWord I).toNat)

/-- EVM selector coupling for `f(uint256)`. -/
theorem cFEvmSelector {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    UInt256.eq ⟨3017696395⟩
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 0 32)) ⟨224⟩)
      = if ((⟨#[0xb3, 0xde, 0x64, 0x8b]⟩ : ByteArray) == cd.extract 0 4) then ⟨1⟩ else ⟨0⟩ :=
  evmSelectorDecode hsz 0xb3 0xde 0x64 0x8b ⟨3017696395⟩ (by decide)

/-- EVM selector coupling for `g(uint256)`. -/
theorem cGEvmSelector {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    UInt256.eq ⟨3827312202⟩
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 0 32)) ⟨224⟩)
      = if ((⟨#[0xe4, 0x20, 0x26, 0x4a]⟩ : ByteArray) == cd.extract 0 4) then ⟨1⟩ else ⟨0⟩ :=
  evmSelectorDecode hsz 0xe4 0x20 0x26 0x4a ⟨3827312202⟩ (by decide)

theorem cDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg Reuse.cContract cd = none := by
  rw [dispatchMsg_eq_dispatchList Reuse.cContract cd (by rfl)]
  change dispatchList [Reuse.fTransition, Reuse.gTransition] cd = none
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · rw [selectorOf, cFSelectorBytes]; rfl
    · rw [selectorOf, cGSelectorBytes]; rfl) h

theorem cDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 2 → (cSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg Reuse.cContract cd = none := by
  apply dispatchMsg_none_of_all_ne (hfallback := by rfl)
  intro t ht
  simp [Reuse.cContract] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, cFSelectorBytes]; simpa [cSelBytes] using hnm 0 (by omega)
  · rw [selectorOf, cGSelectorBytes]; simpa [cSelBytes] using hnm 1 (by omega)

theorem cDispatch_f {cd : ByteArray}
    (hsel : ((⟨#[0xb3, 0xde, 0x64, 0x8b]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg Reuse.cContract cd = some Reuse.fTransition := by
  apply dispatchMsg_eq_some_of_split (pre := []) (post := [Reuse.gTransition])
  · rfl
  · intro t ht; cases ht
  · rw [selectorOf, cFSelectorBytes]; exact hsel

theorem cDispatch_g {cd : ByteArray}
    (hf : ((⟨#[0xb3, 0xde, 0x64, 0x8b]⟩ : ByteArray) == cd.extract 0 4) = false)
    (hg : ((⟨#[0xe4, 0x20, 0x26, 0x4a]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg Reuse.cContract cd = some Reuse.gTransition := by
  apply dispatchMsg_eq_some_of_split (pre := [Reuse.fTransition]) (post := [])
  · rfl
  · intro t ht
    simp at ht
    rcases ht with rfl
    rw [selectorOf, cFSelectorBytes]; exact hf
  · rw [selectorOf, cGSelectorBytes]; exact hg

theorem cBodyReverts_nonPayable (t : TransitionDecl) (ht : t ∈ Reuse.cContract.transitions)
    (evm : EVM.State) (locals : Store) (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork cConfig Reuse.cContract evm locals t.body .reverted := by
  simp [Reuse.cContract] at ht
  rcases ht with rfl | rfl <;> exact bodyReverts_nonPayable h

/-- Calldata decode for `f(uint256)` succeeds when the one word argument is present. -/
theorem cDecode_f_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4) :
    decodeCalldata (Reuse.fTransition.params.map Param.name)
        (transitionSignature Reuse.fTransition).paramTypes I.calldata = some (cArgStore I) := by
  show decodeCalldata ["v"] [Reuse.uint256] I.calldata = _
  simpa [Reuse.uint256, abiUInt256, cArgStore, cArgValue, cArgWord, calldataWord]
    using! decodeCalldata_uint256_ok (cd := I.calldata) (x := "v") hsz36 hbig

/-- Calldata decode for `g(uint256)` succeeds when the one word argument is present. -/
theorem cDecode_g_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4) :
    decodeCalldata (Reuse.gTransition.params.map Param.name)
        (transitionSignature Reuse.gTransition).paramTypes I.calldata = some (cArgStore I) := by
  show decodeCalldata ["v"] [Reuse.uint256] I.calldata = _
  simpa [Reuse.uint256, abiUInt256, cArgStore, cArgValue, cArgWord, calldataWord]
    using! decodeCalldata_uint256_ok (cd := I.calldata) (x := "v") hsz36 hbig

/-- `f(uint256)` calldata decode fails when the argument word is incomplete. -/
theorem cDecode_f_none_short {I : ExecutionEnv} (hshort : I.calldata.size < 36) :
    decodeCalldata (Reuse.fTransition.params.map Param.name)
        (transitionSignature Reuse.fTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["v"] [Reuse.uint256] I.calldata = none
  simpa [Reuse.uint256, abiUInt256]
    using! decodeCalldata_uint256_none_short (cd := I.calldata) (x := "v") hshort

/-- `g(uint256)` calldata decode fails when the argument word is incomplete. -/
theorem cDecode_g_none_short {I : ExecutionEnv} (hshort : I.calldata.size < 36) :
    decodeCalldata (Reuse.gTransition.params.map Param.name)
        (transitionSignature Reuse.gTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["v"] [Reuse.uint256] I.calldata = none
  simpa [Reuse.uint256, abiUInt256]
    using! decodeCalldata_uint256_none_short (cd := I.calldata) (x := "v") hshort

/-- `f(uint256)` calldata decode fails on the huge-size branch matching solc's signed check. -/
theorem cDecode_f_none_huge {I : ExecutionEnv} (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (Reuse.fTransition.params.map Param.name)
        (transitionSignature Reuse.fTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["v"] [Reuse.uint256] I.calldata = none
  simpa [Reuse.uint256, abiUInt256]
    using! decodeCalldata_uint256_none_huge (cd := I.calldata) (x := "v") hbig

/-- `g(uint256)` calldata decode fails on the huge-size branch matching solc's signed check. -/
theorem cDecode_g_none_huge {I : ExecutionEnv} (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (Reuse.gTransition.params.map Param.name)
        (transitionSignature Reuse.gTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["v"] [Reuse.uint256] I.calldata = none
  simpa [Reuse.uint256, abiUInt256]
    using! decodeCalldata_uint256_none_huge (cd := I.calldata) (x := "v") hbig

/-! ## The Ξ traces

Each trace chains the block summaries generated from the runtime bytecode
(`RuntimeBlocks_00*.lean`, `scripts/scaffold.py blocks`); their instruction decodes come from the
kernel-checked disassembly in `Bytecode.lean`. -/

open cBlocks

/-- The dispatcher prefix for `callvalue = 0` and `calldatasize ≥ 4`: the guard and the size test
    pass, reaching the first selector compare at pc 23. -/
theorem cX_toSelector {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ aw k C, RD fork cBytecode I g (initState σ g A I) ⟨23⟩ [] solcFreePtrMem aw
        ByteArray.empty σ k C := by
  have r0 : RD fork cBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := c_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact ⟨_, _, _, c_block_14_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1⟩

theorem cX_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork cBytecode g (initState σ g A I) := by
  have r0 : RD fork cBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact c_block_11 (by rd_stack) (c_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

theorem cX_short {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    RDrev fork cBytecode g (initState σ g A I) := by
  have r0 : RD fork cBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := c_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact c_block_48 (by rd_stack) (c_block_14_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1)

/-- With calldata long enough for a selector but no selector match, the dispatcher reverts. -/
theorem cX_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 2 → (cSelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r2⟩ := cX_toSelector (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize
  have hf : ((⟨#[0xb3, 0xde, 0x64, 0x8b]⟩ : ByteArray) == I.calldata.extract 0 4) = false :=
    hnm 0 (by omega)
  have hg : ((⟨#[0xe4, 0x20, 0x26, 0x4a]⟩ : ByteArray) == I.calldata.extract 0 4) = false :=
    hnm 1 (by omega)
  have r3 := c_block_23_fallthrough (by rd_stack)
    (by erw [cFEvmSelector hsz]; simp [hf]; rfl) r2
  have r4 := c_block_38_fallthrough (by rd_stack)
    (by erw [cGEvmSelector hsz]; simp [hg]; rfl) r3
  exact c_block_48 (by rd_stack) r4

/-- `f(uint256)` dispatch: the first selector arm is taken to `f`'s wrapper at pc 52. -/
theorem cX_f_to52 {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : (cSelBytes 0 == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork cBytecode I g (initState σ g A I) ⟨52⟩ [cSelWord I] solcFreePtrMem aw
        ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r2⟩ := cX_toSelector (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize
  exact ⟨_, _, _, c_block_23_taken (by rd_stack)
    (by erw [cFEvmSelector hsz4, ite_eq_left hmatch]; decide) r2⟩

/-- `g(uint256)` dispatch: the first arm falls through, the second is taken to `g`'s wrapper at
    pc 85. -/
theorem cX_g_to85 {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hfmiss : (cSelBytes 0 == I.calldata.extract 0 4) = false)
    (hgmatch : (cSelBytes 1 == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork cBytecode I g (initState σ g A I) ⟨85⟩ [cSelWord I] solcFreePtrMem aw
        ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r2⟩ := cX_toSelector (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize
  have hf : ((⟨#[0xb3, 0xde, 0x64, 0x8b]⟩ : ByteArray) == I.calldata.extract 0 4) = false :=
    hfmiss
  have r3 := c_block_23_fallthrough (by rd_stack)
    (by erw [cFEvmSelector hsz4]; simp [hf]; rfl) r2
  exact ⟨_, _, _, c_block_38_taken (by rd_stack)
    (by erw [cGEvmSelector hsz4, ite_eq_left hgmatch]; decide) r3⟩

namespace Reasoning.Reach

/-- Reuse's shared one-`uint256` ABI decoder at pc 139: the bounds check passes, the argument
    word is loaded and returned to `ret`. -/
theorem RD.cDecodeUint256 {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork cBytecode ee g s0 ⟨139⟩ (⟨4⟩ :: UInt256.ofNat ee.calldata.size :: ret :: R)
      mem aw rdata acc k C)
    (hsltval :
      UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩)
    (hret : (D_J cBytecode 0).contains ret = true) (hov : R.length + 15 ≤ 1024) :
    ∃ k' C', RD fork cBytecode ee g s0 ret
      (uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ : UInt256).toNat 32) :: R)
      mem aw rdata acc k' C' :=
  ⟨_, _, c_block_154 (by rd_stack) hret
    (c_block_139_taken (by rd_stack) (by erw [hsltval]; decide) h)⟩

/-- Reuse's ABI decoder failure path at pc 139 (`calldata` too short or huge). -/
theorem RD.cDecodeUint256_revert {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork cBytecode ee g s0 ⟨139⟩ (⟨4⟩ :: UInt256.ofNat ee.calldata.size :: ret :: R)
      mem aw rdata acc k C)
    (hsltval :
      UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩)
    (hov : R.length + 15 ≤ 1024) :
    RDrev fork cBytecode g s0 :=
  c_block_151 (by rd_stack) (c_block_139_fallthrough (by rd_stack) (by erw [hsltval]; decide) h)

/-- The shared `f` routine at pc 102, used by both external `f` and internal `g`: checked
    `v * 2` (pc 181) and checked `+ 1` (pc 201), each returning through the tail at pc 121. -/
theorem RD.cFRoutine {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {v ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork cBytecode ee g s0 ⟨102⟩ (v :: ret :: R) mem aw rdata acc k C)
    (hbound : 2 * v.toNat + 1 < UInt256.size)
    (hret : (D_J cBytecode 0).contains ret = true) (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork cBytecode ee g s0 ret ((UInt256.mul v ⟨2⟩ + ⟨1⟩) :: R)
      mem aw rdata acc k' C' := by
  have hmul : 2 * v.toNat < UInt256.size := by omega
  have hprod : (UInt256.mul v ⟨2⟩).toNat = 2 * v.toNat := mul2_toNat hmul
  have hsum : (UInt256.mul v ⟨2⟩ + ⟨1⟩).toNat = (UInt256.mul v ⟨2⟩).toNat + 1 :=
    add1_toNat (by rw [hprod]; exact hbound)
  have hcmul :
      UInt256.lor (UInt256.eq v (UInt256.div (UInt256.mul v ⟨2⟩) ⟨2⟩))
          (UInt256.isZero ⟨2⟩) ≠ ⟨0⟩ := by
    rw [Reasoning.Theory.cDiv_mul2 hmul, uInt256_eq_self]
    decide
  have hcadd : UInt256.isZero (UInt256.gt ⟨1⟩ (UInt256.mul v ⟨2⟩ + ⟨1⟩)) ≠ ⟨0⟩ := by
    rw [ugt_zero (by change 1 ≤ (UInt256.mul v ⟨2⟩ + ⟨1⟩).toNat; omega)]
    decide
  have r1 := c_block_181_taken (by rd_stack) hcmul (c_block_102 (by rd_stack) h)
  have r2 := c_block_112 (by rd_stack) (c_block_121 (by rd_stack) (by jump_dest) r1)
  have r3 := c_block_121 (by rd_stack) (by jump_dest) (c_block_201_taken (by rd_stack) hcadd r2)
  exact ⟨_, _, c_block_121 (by rd_stack) hret r3⟩

/-- The shared `f` routine panics when checked arithmetic would overflow. -/
theorem RD.cFRoutine_overflow {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {v ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork cBytecode ee g s0 ⟨102⟩ (v :: ret :: R) mem aw rdata acc k C)
    (hover : UInt256.size ≤ 2 * v.toNat + 1) (hov : R.length + 13 ≤ 1024) :
    RDrev fork cBytecode g s0 := by
  have r1 := c_block_102 (by rd_stack) h
  by_cases hmulOver : UInt256.size ≤ 2 * v.toNat
  · have hcmul :
        UInt256.lor (UInt256.eq v (UInt256.div (UInt256.mul v ⟨2⟩) ⟨2⟩))
            (UInt256.isZero ⟨2⟩) = ⟨0⟩ := by
      rw [Reasoning.Theory.cEq_mul2_div_overflow hmulOver]
      decide
    exact c_block_161 (by rd_stack) <| c_block_196 (by rd_stack) <|
      c_block_181_fallthrough (by rd_stack) hcmul r1
  · have hmul : 2 * v.toNat < UInt256.size := by omega
    have hprod : (UInt256.mul v ⟨2⟩).toNat = 2 * v.toNat := mul2_toNat hmul
    have hcmul :
        UInt256.lor (UInt256.eq v (UInt256.div (UInt256.mul v ⟨2⟩) ⟨2⟩))
            (UInt256.isZero ⟨2⟩) ≠ ⟨0⟩ := by
      rw [Reasoning.Theory.cDiv_mul2 hmul, uInt256_eq_self]
      decide
    have hcadd : UInt256.isZero (UInt256.gt ⟨1⟩ (UInt256.mul v ⟨2⟩ + ⟨1⟩)) = ⟨0⟩ := by
      rw [Reasoning.Theory.cAdd1_overflow_gt (by rw [hprod]; exact hover)]
      decide
    have r2 := c_block_112 (by rd_stack) <| c_block_121 (by rd_stack) (by jump_dest) <|
      c_block_181_taken (by rd_stack) hcmul r1
    exact c_block_161 (by rd_stack) <| c_block_212 (by rd_stack) <|
      c_block_201_fallthrough (by rd_stack) hcadd r2

/-- External return wrapper at pc 67: ABI-encode and return one `uint256` word. -/
theorem RD.cEncodeReturn {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {val : UInt256} {Rt : List UInt256} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork cBytecode ee g s0 ⟨67⟩ (val :: Rt) solcFreePtrMem aw rdata acc k C)
    (hov : Rt.length + 4 ≤ 1024) :
    RDret fork cBytecode g s0 acc (UInt256.toByteArray val) := by
  have r := c_block_67 (by rd_stack) h
  have hp : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ := by decide +kernel
  have hm : val.toByteArray.write 0 solcFreePtrMem (⟨128⟩ : UInt256).toNat 32
      = solcReturnMem val := rfl
  have hq : memLoad (UInt256.ofNat 64) (solcReturnMem val) = ⟨128⟩ := solcReturnMem_mload64 val
  rw [hp, hm, hq] at r
  rw [← solcReturnMem_read128]
  exact r

end Reasoning.Reach

/-- External `f(uint256)` wrapper: dispatch and decode, then jump into the shared `f` routine. -/
theorem cX_f_to102 {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hmatch : (cSelBytes 0 == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork cBytecode I g (initState σ g A I) ⟨102⟩
        [cArgWord I, ⟨67⟩, cSelWord I] solcFreePtrMem aw
        ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r52⟩ := cX_f_to52 (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv (by omega) hsize hmatch
  obtain ⟨_, _, r63⟩ := RD.cDecodeUint256 (c_block_52 (by rd_stack) r52)
    (solcDecodeLenCheckOk_4_32 hsz36 hsz255 hsize) (by jump_dest) (by rd_stack)
  exact ⟨_, _, _, c_block_63 (by rd_stack) r63⟩

/-- External `g(uint256)` wrapper: dispatch and decode, then jump to `g`'s body at pc 127. -/
theorem cX_g_to127 {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hfmiss : (cSelBytes 0 == I.calldata.extract 0 4) = false)
    (hgmatch : (cSelBytes 1 == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork cBytecode I g (initState σ g A I) ⟨127⟩
        [cArgWord I, ⟨100⟩, cSelWord I] solcFreePtrMem aw
        ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r85⟩ := cX_g_to85 (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv (by omega) hsize hfmiss hgmatch
  obtain ⟨_, _, r96⟩ := RD.cDecodeUint256 (c_block_85 (by rd_stack) r85)
    (solcDecodeLenCheckOk_4_32 hsz36 hsz255 hsize) (by jump_dest) (by rd_stack)
  exact ⟨_, _, _, c_block_96 (by rd_stack) r96⟩

/-- `g`'s body performs an internal jump into the same shared `f` routine at pc 102. -/
theorem cX_g_internalCall_to102 {σ A I} {g : Sat256} {aw : UInt256} {k C : ℕ}
    (rd127 : RD fork cBytecode I g (initState σ g A I) ⟨127⟩
        [cArgWord I, ⟨100⟩, cSelWord I] solcFreePtrMem aw
        ByteArray.empty σ k C) :
    ∃ k' C', RD fork cBytecode I g (initState σ g A I) ⟨102⟩
        [cArgWord I, ⟨134⟩, cArgWord I, ⟨100⟩, cSelWord I] solcFreePtrMem
        aw ByteArray.empty σ k' C' :=
  ⟨_, _, c_block_127 (by rd_stack) rd127⟩

/-- External `f(uint256)` happy path: decode, run the shared routine, encode one word. -/
theorem cX_f_success {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hmatch : (cSelBytes 0 == I.calldata.extract 0 4) = true)
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size) :
    RDret fork cBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (cFResultWord I)) := by
  obtain ⟨_, _, _, rd102⟩ := cX_f_to102 (g := g) hcode hwv hsz36 hsz255 hsize hmatch
  obtain ⟨_, _, rd67⟩ := RD.cFRoutine rd102 hbound (by jump_dest) (by evm_ov)
  exact RD.cEncodeReturn rd67 (by evm_ov)

/-- External `f(uint256)` overflow path: the shared routine panics. -/
theorem cX_f_overflow {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hmatch : (cSelBytes 0 == I.calldata.extract 0 4) = true)
    (hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, rd102⟩ := cX_f_to102 (g := g) hcode hwv hsz36 hsz255 hsize hmatch
  exact RD.cFRoutine_overflow rd102 hover (by evm_ov)

/-- External `g(uint256)` happy path: reuse `f`'s routine and store its result in slot 0.  With
    write permission the run returns; in static mode it halts at that `SSTORE`. -/
theorem cX_g_success {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hfmiss : (cSelBytes 0 == I.calldata.extract 0 4) = false)
    (hgmatch : (cSelBytes 1 == I.calldata.extract 0 4) = true)
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size) :
    (I.perm = true ∧ RDret fork cBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ (cFResultWord I)) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork cBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, _, rd127⟩ :=
    cX_g_to127 (fork := fork) (σ := σ) (A := A) (g := g)
      hcode hwv hsz36 hsz255 hsize hfmiss hgmatch
  obtain ⟨_, _, rd102⟩ := cX_g_internalCall_to102 (fork := fork) rd127
  obtain ⟨_, _, rd134⟩ := RD.cFRoutine (fork := fork) rd102 hbound (by jump_dest) (by evm_ov)
  by_cases hp : I.perm = true
  · obtain ⟨_, _, rd100⟩ := c_block_134 (by rd_stack) hp (by jump_dest) rd134
    exact Or.inl ⟨hp, c_block_100 (by rd_stack) rd100⟩
  · -- static mode: `JUMPDEST; PUSH0` and the `SSTORE` halts
    have hpf : I.perm = false := by simpa using hp
    have d0 := Examples.Reuse.Bytecode.decodes_code (t := 134) rfl
    have r1 := rd134.jumpdest d0.head (by evm_ov)
    have d1 := d0.next 1 rfl
    have r2 := r1.push0 d1.head (by evm_ov)
    exact Or.inr ⟨hpf, RD.sstoreStatic r2 hpf (d1.next 1 rfl).head (by evm_ov)⟩

/-- External `g(uint256)` overflow path: the internal call to `f` panics before storage writes. -/
theorem cX_g_overflow {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hfmiss : (cSelBytes 0 == I.calldata.extract 0 4) = false)
    (hgmatch : (cSelBytes 1 == I.calldata.extract 0 4) = true)
    (hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, rd127⟩ :=
    cX_g_to127 (σ := σ) (A := A) (g := g)
      hcode hwv hsz36 hsz255 hsize hfmiss hgmatch
  obtain ⟨_, _, rd102⟩ := cX_g_internalCall_to102 rd127
  exact RD.cFRoutine_overflow rd102 hover (by evm_ov)

/-! ## Decode-failure traces -/

/-- External `f(uint256)`: selector matched, but the `uint256` word is incomplete. -/
theorem cX_f_shortarg {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hmatch : (cSelBytes 0 == I.calldata.extract 0 4) = true) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r52⟩ := cX_f_to52 (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize hmatch
  exact RD.cDecodeUint256_revert (c_block_52 (by rd_stack) r52)
    (solcDecodeLenCheckShort_4_32 hsz4 hshort hsize) (by rd_stack)

/-- External `f(uint256)`: selector matched, but solc's signed length check rejects huge calldata. -/
theorem cX_f_hugearg {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hmatch : (cSelBytes 0 == I.calldata.extract 0 4) = true) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r52⟩ := cX_f_to52 (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize hmatch
  exact RD.cDecodeUint256_revert (c_block_52 (by rd_stack) r52)
    (solcDecodeLenCheckHuge_4_32 hbig hsize) (by rd_stack)

/-- External `g(uint256)`: selector matched, but the `uint256` word is incomplete. -/
theorem cX_g_shortarg {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hfmiss : (cSelBytes 0 == I.calldata.extract 0 4) = false)
    (hgmatch : (cSelBytes 1 == I.calldata.extract 0 4) = true) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r85⟩ := cX_g_to85 (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize hfmiss hgmatch
  exact RD.cDecodeUint256_revert (c_block_85 (by rd_stack) r85)
    (solcDecodeLenCheckShort_4_32 hsz4 hshort hsize) (by rd_stack)

/-- External `g(uint256)`: selector matched, but solc's signed length check rejects huge calldata. -/
theorem cX_g_hugearg {σ A I} {g : Sat256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hfmiss : (cSelBytes 0 == I.calldata.extract 0 4) = false)
    (hgmatch : (cSelBytes 1 == I.calldata.extract 0 4) = true) :
    RDrev fork cBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r85⟩ := cX_g_to85 (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize hfmiss hgmatch
  exact RD.cDecodeUint256_revert (c_block_85 (by rd_stack) r85)
    (solcDecodeLenCheckHuge_4_32 hbig hsize) (by rd_stack)

/-! ## Source-side body obligations -/

theorem cFResultWord_toNat {I : ExecutionEnv}
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size) :
    (cFResultWord I).toNat = 2 * (cArgWord I).toNat + 1 := by
  unfold cFResultWord
  have hmul : 2 * (cArgWord I).toNat < UInt256.size := by omega
  have hprod : (UInt256.mul (cArgWord I) ⟨2⟩).toNat = 2 * (cArgWord I).toNat :=
    mul2_toNat hmul
  have hadd : (UInt256.mul (cArgWord I) ⟨2⟩).toNat + 1 < UInt256.size := by
    rw [hprod]
    exact hbound
  rw [add1_toNat hadd, hprod]

theorem cArgStore_v (I : ExecutionEnv) :
    (cArgStore I).get? "v" = some (cArgValue I) := by
  simp [cArgStore, cArgValue]

theorem cEvalFReturn_ok (evm : EVM.State) (I : ExecutionEnv)
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size) :
    evalExpr? cConfig { contract := Reuse.cContract, locals := cArgStore I } evm
      (.inRange Reuse.uint256Int
        (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1))) =
      .ok (cFResultValue I) := by
  have hres := cFResultWord_toNat (I := I) hbound
  have hnotNeg : ¬ Int.ofNat (cArgWord I).toNat * 2 + 1 < 0 := by
    have hn : 0 ≤ Int.ofNat (cArgWord I).toNat := Int.natCast_nonneg _
    nlinarith
  have hnotGe : ¬ Int.ofNat (cArgWord I).toNat * 2 + 1 ≥ (2 : Int) ^ 256 := by
    have hlt : Int.ofNat (2 * (cArgWord I).toNat + 1) < (2 : Int) ^ 256 :=
      Int.ofNat_lt.mpr (by simpa [UInt256.size] using hbound)
    have heq : Int.ofNat (2 * (cArgWord I).toNat + 1) =
        Int.ofNat (cArgWord I).toNat * 2 + 1 := by
      rw [show 2 * (cArgWord I).toNat + 1 = (cArgWord I).toNat * 2 + 1 by omega]
      simp
    omega
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [cArgStore_v]
  simp only [evalBinaryOp?, Reuse.uint256Int]
  rw [show (decide (Int.ofNat (cArgWord I).toNat * 2 + 1 < 0) ||
        decide (Int.ofNat (cArgWord I).toNat * 2 + 1 ≥ (2 : Int) ^ 256)) = false by
      rw [decide_eq_false hnotNeg, decide_eq_false hnotGe]
      rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [cFResultValue]
  rw [hres]
  rw [show Int.ofNat (2 * (cArgWord I).toNat + 1) =
      Int.ofNat (cArgWord I).toNat * 2 + 1 by
      rw [show 2 * (cArgWord I).toNat + 1 = (cArgWord I).toNat * 2 + 1 by omega]
      simp]

theorem cEvalFReturn_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1) :
    evalExpr? cConfig { contract := Reuse.cContract, locals := cArgStore I } evm
      (.inRange Reuse.uint256Int
        (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1))) = .revert := by
  have hge : Int.ofNat (cArgWord I).toNat * 2 + 1 ≥ (2 : Int) ^ 256 := by
    have hge' : (2 : Int) ^ 256 ≤ Int.ofNat (2 * (cArgWord I).toNat + 1) :=
      Int.ofNat_le.mpr (by simpa [UInt256.size] using hover)
    have heq : Int.ofNat (2 * (cArgWord I).toNat + 1) =
        Int.ofNat (cArgWord I).toNat * 2 + 1 := by
      rw [show 2 * (cArgWord I).toNat + 1 = (cArgWord I).toNat * 2 + 1 by omega]
      simp
    omega
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [cArgStore_v]
  simp only [evalBinaryOp?, Reuse.uint256Int]
  rw [show (decide (Int.ofNat (cArgWord I).toNat * 2 + 1 < 0) ||
        decide (Int.ofNat (cArgWord I).toNat * 2 + 1 ≥ (2 : Int) ^ 256)) = true by
      rw [decide_eq_true hge]
      simp]
  rfl

theorem cFBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore I) Reuse.fTransition.body
      (.returned { contract := Reuse.cContract, locals := cArgStore I } evm
        (some [(cFResultValue I)])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).returns
      (cEvalFReturn_ok evm I hbound)

theorem cFBodyReverts_overflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore I) Reuse.fTransition.body
      .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).run
      (ExecBlock.consRevert (ExecStmt.returnRevert (by simp [evalExprs?, cEvalFReturn_revert evm I hover, EvalResult.bind, bind, pure])))

abbrev cGStoreAfterF (I : ExecutionEnv) : Store :=
  (cArgStore I).insert "r" (cFResultValue I)

theorem cGStoreAfterF_r (I : ExecutionEnv) :
    (cGStoreAfterF I).get? "r" = some (cFResultValue I) := by
  simp [cGStoreAfterF, cFResultValue]

theorem cGStoreAfterF_s_none (I : ExecutionEnv) :
    (cGStoreAfterF I).get? "s" = none := by
  simp [cGStoreAfterF, cArgStore, cFResultValue, cArgValue]

theorem cEvalArgs_v (evm : EVM.State) (I : ExecutionEnv) :
    evalExprs? cConfig { contract := Reuse.cContract, locals := cArgStore I } evm [.var "v"] =
      .ok [cArgValue I] := by
  simp only [evalExprs?, evalExpr?, EvalResult.ofOption, cArgStore_v, EvalResult.bind, bind, pure]

theorem cEvalR (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? cConfig { contract := Reuse.cContract, locals := cGStoreAfterF I } evm (.var "r") =
      .ok (cFResultValue I) := by
  simp only [evalExpr?, EvalResult.ofOption, cGStoreAfterF_r]

theorem cLookupF : lookupCallable? Reuse.cContract "f" = some Reuse.fTransition.toCallable := by
  rfl

theorem cBindFArg (I : ExecutionEnv) :
    bindParams? Reuse.fTransition.toCallable.params [cArgValue I] = some (cArgStore I) := by
  change bindParams? [{ name := "v", ty := Reuse.uint256 }] [cArgValue I] =
    some ((∅ : Store).insert "v" (cArgValue I))
  rfl

theorem cStorageLocStore_uint256 (evm : EVM.State) (val : UInt256) :
    storageLocStore evm Reuse.sLoc (.int (Int.ofNat val.toNat)) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ val) := by
  exact storageLocStore_uint256 evm ⟨0⟩ val

theorem cAssignS (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? cConfig { contract := Reuse.cContract, locals := cGStoreAfterF I } evm
        .storage Reuse.sRef (cFResultValue I) =
      .ok ({ contract := Reuse.cContract, locals := cGStoreAfterF I },
        Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ (cFResultWord I)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (er := ({ base := "s", steps := [] } : EvaledStorageRef))
    (ty := .elem (.int Reuse.uint256Int)) (loc := Reuse.sLoc)
  · exact cGStoreAfterF_s_none I
  · simp [evalStorageRef, evalStorageRefSteps, Reuse.sRef, EvalResult.bind, bind, pure]
  · simp [storageTypeAt?, Reuse.cContract]
  · rfl
  · exact cStorageLocStore_uint256 evm (cFResultWord I)

theorem cGBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore I) Reuse.gTransition.body
      (.returned { contract := Reuse.cContract, locals := cGStoreAfterF I }
        (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ (cFResultWord I)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hcall : ExecStmt fork cConfig { contract := Reuse.cContract, locals := cArgStore I } evm
      (.internalCall "f" [.var "v"] "r")
      (.ok { contract := Reuse.cContract, locals := cGStoreAfterF I } evm) := by
    simpa [cGStoreAfterF] using
      internalCallTransitionReturn (cfg := cConfig)
        (caller := { contract := Reuse.cContract, locals := cArgStore I })
        (evm := evm) (calleeEvm := evm) (name := "f") (args := [.var "v"])
        (retVar := "r") (argVals := [cArgValue I]) (callee := Reuse.fTransition)
        (locals := cArgStore I)
        (calleeStele := { contract := Reuse.cContract, locals := cArgStore I })
        (value := cFResultValue I)
        (cEvalArgs_v evm I) cLookupF (cBindFArg I) (cFBodyReturns evm I hwv hbound)
  refine ExecBlock.consNormal hcall ?_
  exact ExecBlock.consNormal (ExecStmt.assign
    (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
    (cEvalR evm I) (cAssignS evm I)) ExecBlock.nil

/-- Static mode: `g` halts at its storage write. -/
theorem cGBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore I) Reuse.gTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hcall : ExecStmt fork cConfig { contract := Reuse.cContract, locals := cArgStore I } evm
      (.internalCall "f" [.var "v"] "r")
      (.ok { contract := Reuse.cContract, locals := cGStoreAfterF I } evm) := by
    simpa [cGStoreAfterF] using
      internalCallTransitionReturn (cfg := cConfig)
        (caller := { contract := Reuse.cContract, locals := cArgStore I })
        (evm := evm) (calleeEvm := evm) (name := "f") (args := [.var "v"])
        (retVar := "r") (argVals := [cArgValue I]) (callee := Reuse.fTransition)
        (locals := cArgStore I)
        (calleeStele := { contract := Reuse.cContract, locals := cArgStore I })
        (value := cFResultValue I)
        (cEvalArgs_v evm I) cLookupF (cBindFArg I) (cFBodyReturns evm I hwv hbound)
  refine ExecBlock.consNormal hcall ?_
  exact ExecBlock.consStatic (ExecStmt.assignStatic (cEvalR evm I) (cAssignS evm I) hperm)

theorem cGBodyReverts_overflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore I) Reuse.gTransition.body
      .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert <|
    internalCallTransitionRevert (cfg := cConfig)
      (caller := { contract := Reuse.cContract, locals := cArgStore I })
      (evm := evm) (name := "f") (args := [.var "v"]) (retVar := "r")
      (argVals := [cArgValue I]) (callee := Reuse.fTransition) (locals := cArgStore I)
      (cEvalArgs_v evm I) cLookupF (cBindFArg I) (cFBodyReverts_overflow evm I hwv hover)

theorem cUint256ReturnEncoding (I : ExecutionEnv) :
    encodeReturnValue? Reuse.uint256 (cFResultValue I) =
      some (UInt256.toByteArray (cFResultWord I)) := by
  exact uint256ReturnEncoding (cFResultWord I)

/-! ## Top-level revert obligations -/

/-- No selector matches: the EVM falls through to the no-match revert and Stele does not dispatch. -/
theorem cNoDispatch {σ A I} {g : UInt256}
    (hcode : I.code = cBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hnm : ∀ i, i < 2 → (cSelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork cConfig Reuse.cContract
      σ g A I := by
  by_cases hsz : 4 ≤ I.calldata.size
  · exact (cX_noMatch (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hnm).reEquivNoDispatch
      hcode (cDispatch_none_nomatch hnm)
  · have hshort : I.calldata.size < 4 := by omega
    exact (cX_short (g := Sat256.ofUInt256 g) hcode hwv hshort).reEquivNoDispatch hcode
      (cDispatch_none_short hshort)

/-- Calldata shorter than a selector: the size guard reverts before dispatch. -/
theorem cShortRevert {σ A I} {g : UInt256}
    (hcode : I.code = cBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    runtimeRefinementFor fork cConfig Reuse.cContract
      σ g A I := by
  exact (cX_short (g := Sat256.ofUInt256 g) hcode hwv hsz).reEquivNoDispatch hcode
    (cDispatch_none_short hsz)

/-- Non-zero callvalue: both Stele transition bodies and the bytecode revert as non-payable. -/
theorem cNonPayable {σ A I} {g : UInt256}
    (hcode : I.code = cBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    runtimeRefinementFor fork cConfig Reuse.cContract
      σ g A I := by
  exact (cX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivElim hcode
    fun _ _ hrev => by
      by_cases hdisp : dispatchMsg Reuse.cContract I.calldata = none
      · exact reEquiv_noDispatch hdisp hrev
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
        have htmem : t ∈ Reuse.cContract.transitions := by
          rw [dispatchMsg_eq_dispatchList Reuse.cContract I.calldata (by rfl)] at ht
          exact dispatchList_some_mem ht
        by_cases hdec : decodeCalldata (t.params.map Param.name)
            (transitionSignature t).paramTypes I.calldata = none
        · exact reEquiv_decodingFailed ht hdec hrev
        · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
          exact reEquiv_execution ht hca
            (cBodyReverts_nonPayable t htmem
              (initState σ (Sat256.ofUInt256 g) A I) callargs
              (by simp only [initState]; exact hwv))
            (by rw [hrev]; exact execResultsEquiv.revert rfl rfl)

/-- Runtime equivalence when the global non-payable guard accepts the call. -/
theorem cReEquiv_callvalueZero {σ A I} {g : UInt256}
    (hcode : I.code = cBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) :
    runtimeRefinementFor fork cConfig Reuse.cContract
      σ g A I := by
  by_cases hselShort : I.calldata.size < 4
  · exact cShortRevert hcode hsize hwv hselShort
  · have hsz4 : 4 ≤ I.calldata.size := by omega
    by_cases hf : (cSelBytes 0 == I.calldata.extract 0 4) = true
    · have hd := cDispatch_f (cd := I.calldata) hf
      by_cases hsz36 : 36 ≤ I.calldata.size
      · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
        · have hdec := cDecode_f_ok (I := I) hsz36 hbig
          by_cases hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size
          · have hbody := cFBodyReturns (fork := fork)
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv) hbound
            exact (cX_f_success (g := Sat256.ofUInt256 g) hcode hwv hsz36 hbig hsize hf
                hbound).reEquivExecution hcode hd hdec hbody
              (returnEquiv_of_encode (cUint256ReturnEncoding I))
          · have hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1 := by omega
            have hbody := cFBodyReverts_overflow (fork := fork)
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv) hover
            exact (cX_f_overflow (g := Sat256.ofUInt256 g) hcode hwv hsz36 hbig hsize hf
                hover).reEquivExecutionRevert hcode hd hdec hbody
        · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
          have hdec := cDecode_f_none_huge (I := I) hbigge
          exact (cX_f_hugearg (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hbigge
              hf).reEquivDecodingFailed hcode hd hdec
      · have hshort : I.calldata.size < 36 := by omega
        have hdec := cDecode_f_none_short (I := I) hshort
        exact (cX_f_shortarg (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hshort
            hf).reEquivDecodingFailed hcode hd hdec
    · rw [Bool.not_eq_true] at hf
      by_cases hg : (cSelBytes 1 == I.calldata.extract 0 4) = true
      · have hd := cDispatch_g (cd := I.calldata) hf hg
        by_cases hsz36 : 36 ≤ I.calldata.size
        · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
          · have hdec := cDecode_g_ok (I := I) hsz36 hbig
            by_cases hbound : 2 * (cArgWord I).toNat + 1 < UInt256.size
            · by_cases hperm : I.perm = true
              · have hbody := cGBodyReturns (fork := fork) (hperm := hperm)
                  (initState σ (Sat256.ofUInt256 g) A I) I
                  (by simp only [initState]; exact hwv) hbound
                exact (permSplit_true hperm (cX_g_success (g := Sat256.ofUInt256 g) hcode hwv
                    hsz36 hbig hsize hf hg hbound)).reEquivExecutionGen hcode hd hdec hbody
                  (by rw [storageStore_accountMap]; simp [initState])
                  (returnEquiv.fallthrough rfl rfl (by
                    simp [Reuse.gTransition, encodeReturnValues?, encodeABIValues?,
                      encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
              · have hpf : I.perm = false := by simpa using hperm
                have hbody := cGBodyStatic (fork := fork)
                  (initState σ (Sat256.ofUInt256 g) A I) I
                  (by simp only [initState]; exact hwv) hbound
                  (by simp only [initState]; exact hpf)
                exact (permSplit_false hpf (cX_g_success (g := Sat256.ofUInt256 g) hcode hwv
                    hsz36 hbig hsize hf hg hbound)).reEquivStaticHalt hcode hd hdec hbody
            · have hover : UInt256.size ≤ 2 * (cArgWord I).toNat + 1 := by omega
              have hbody := cGBodyReverts_overflow (fork := fork)
                (initState σ (Sat256.ofUInt256 g) A I) I
                (by simp only [initState]; exact hwv) hover
              exact (cX_g_overflow (g := Sat256.ofUInt256 g) hcode hwv hsz36 hbig hsize
                  hf hg hover).reEquivExecutionRevert hcode hd hdec hbody
          · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
            have hdec := cDecode_g_none_huge (I := I) hbigge
            exact (cX_g_hugearg (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hbigge
                hf hg).reEquivDecodingFailed hcode hd hdec
        · have hshort : I.calldata.size < 36 := by omega
          have hdec := cDecode_g_none_short (I := I) hshort
          exact (cX_g_shortarg (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hshort
              hf hg).reEquivDecodingFailed hcode hd hdec
      · rw [Bool.not_eq_true] at hg
        have hnm : ∀ i, i < 2 → (cSelBytes i == I.calldata.extract 0 4) = false := by
          intro i hi
          interval_cases i
          · exact hf
          · exact hg
        exact cNoDispatch hcode hsize hwv hnm

/-- **Correctness of `C`.** -/
theorem cCorrect : runtimeRefinement cConfig cBytecode Reuse.cContract := by
  refine ⟨fun fork _hfork σ g A I hcode hsize => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · exact cReEquiv_callvalueZero hcode hsize hwv
  · exact cNonPayable hcode hwv

/-! ## Constructor and full-contract equivalence -/

def cInitReturnMem : ByteArray :=
  (cInitcode).write 12 ByteArray.empty 0 271

theorem cBytecode_size : cBytecode.size = 271 := by
  decide +kernel

theorem cInitcode_runtime_window :
    (cInitcode).extract 12 (12 + 271) = cBytecode :=
  ByteArray.extract_append_eq_right (by decide +kernel) (by rw [cBytecode_size]; decide +kernel)

theorem cFinal_read :
    cInitReturnMem.readWithPadding 0 271 = cBytecode := by
  unfold cInitReturnMem
  rw [write0_read_back_from_gen cInitcode ByteArray.empty 12 271
    (by decide) (by rw [cInitcode, ByteArray.size_append, cBytecode_size]; decide +kernel)
    (by decide)]
  exact cInitcode_runtime_window

open cCreationBlocks in
/-- The initcode is one block over `cCreationBytecode ++ cBytecode`: `CODECOPY` the runtime (the
    tail) to memory 0 and `RETURN` it. -/
theorem cInitcodeRun {σ A I} {g : Sat256}
    (hcode : I.code = cInitcode) :
    RDret fork cInitcode g
      (initState σ g A I) σ
      cBytecode := by
  have r0 : RD fork cInitcode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r := cCreation_block_0 (by rd_stack) r0
  change RDret fork cInitcode g _ σ (cInitReturnMem.readWithPadding 0 271) at r
  rwa [cFinal_read] at r

/-- The creation/initcode bytecode refines the Stele constructor specification. -/
theorem cConstructorCorrect :
    typedConstructorRefinement cConfig cInitcode Reuse.cContract (fun _ => cBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl (fun hcode => cInitcodeRun hcode)

/-- The full contract equivalence combines constructor/initcode and runtime equivalence. -/
theorem cContractCorrect :
    contractRefinement cConfig cInitcode Reuse.cContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl (fun hcode => cInitcodeRun hcode) cCorrect
