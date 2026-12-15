import Examples.OpenZeppelinBench.ERC6909.Selectors
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Storage
import Mathlib.Tactic.IntervalCases
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_001
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_002
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_003
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_004
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_005
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_006
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_007
import Examples.OpenZeppelinBench.ERC6909.RuntimeBlocks_008

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ERC6909-wide selector and dispatcher helpers -/

/-- The 4-byte function selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev erc6909SelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- The 4-byte selector of `I`'s calldata equals `sel`. -/
abbrev selIs (I : ExecutionEnv) (sel : ByteArray) : Prop :=
  (sel == I.calldata.extract 0 4) = true

/-- ERC6909 selectors in bytecode dispatcher order. -/
def erc6909SelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x00, 0xfd, 0xd5, 0x8e]⟩  -- balanceOf
  | 1 => ⟨#[0x01, 0xff, 0xc9, 0xa7]⟩  -- supportsInterface
  | 2 => ⟨#[0x09, 0x5b, 0xcd, 0xb6]⟩  -- transfer
  | 3 => ⟨#[0x42, 0x6a, 0x84, 0x93]⟩  -- approve
  | 4 => ⟨#[0x55, 0x8a, 0x72, 0x97]⟩  -- setOperator
  | 5 => ⟨#[0x59, 0x8a, 0xf9, 0xe7]⟩  -- allowance
  | 6 => ⟨#[0xb6, 0x36, 0x3c, 0xf2]⟩  -- isOperator
  | _ => ⟨#[0xfe, 0x99, 0x04, 0x9a]⟩  -- transferFrom

/-! ### Selector tables

The dispatcher (block 25) splits on `0x558a7297 > sel`: the low arms are blocks 88, 99, 110, 121
(fallthrough reverts at 132), the high arms blocks 41, 52, 63, 74 (fallthrough reverts at 85).
Arm `i` tests `erc6909SelBytes i`; arms 0–3 are the low group, 4–7 the high group. -/

/-- The selector word each arm compares against, in `erc6909SelBytes` order. -/
def erc6909SelNat : ℕ → ℕ
  | 0 => 16635278
  | 1 => 33540519
  | 2 => 157011382
  | 3 => 1114277011
  | 4 => 1435136663
  | 5 => 1502280167
  | 6 => 3057007858
  | _ => 4271441050

/-- The body entry pc of each arm, in `erc6909SelBytes` order. -/
def erc6909BodyPc : ℕ → ℕ
  | 0 => 136
  | 1 => 174
  | 2 => 209
  | 3 => 228
  | 4 => 247
  | 5 => 266
  | 6 => 329
  | _ => 388

/-- If `calldata[0:4]` matches a selector byte literal, the EVM selector word is that literal. -/
theorem erc6909SelWord_eq_of_beq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (c0 c1 c2 c3 : UInt8) (sel : UInt256)
    (hsel : (fromBytesBigEndian [c0, c1, c2, c3] : ℕ) = sel.toNat)
    (hmatch : ((⟨#[c0, c1, c2, c3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    erc6909SelWord I = sel := by
  apply u256_inj
  dsimp [erc6909SelWord]
  rw [selector_toNat I.calldata hsz]
  rw [(extract4_eq_iff I.calldata c0 c1 c2 c3 hsz).mp hmatch, hsel]

theorem erc6909ArmEq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size) (j : ℕ) (hj : j < 8) :
    UInt256.eq (UInt256.ofNat (erc6909SelNat j)) (erc6909SelWord I) =
      if (erc6909SelBytes j == I.calldata.extract 0 4) then ⟨1⟩ else ⟨0⟩ := by
  interval_cases j <;> exact evmSelectorDecode hsz _ _ _ _ _ (by decide)

theorem erc6909ArmMiss {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) {j : ℕ} (hj : j < 8)
    (hb : (erc6909SelBytes j == I.calldata.extract 0 4) = false) :
    UInt256.eq (UInt256.ofNat (erc6909SelNat j)) (erc6909SelWord I) = ⟨0⟩ := by
  rw [erc6909ArmEq I hsz j hj, hb]
  rfl

/-- Arm `i`'s selector matches: every other arm misses, arm `i` hits, and the selector word is
    `erc6909SelNat i`. -/
theorem erc6909ArmFacts {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) (i : ℕ) (hi : i < 8)
    (hsel : (erc6909SelBytes i == I.calldata.extract 0 4) = true) :
    (∀ j, j < 8 → j ≠ i →
      UInt256.eq (UInt256.ofNat (erc6909SelNat j)) (erc6909SelWord I) = ⟨0⟩)
    ∧ UInt256.eq (UInt256.ofNat (erc6909SelNat i)) (erc6909SelWord I) ≠ ⟨0⟩
    ∧ erc6909SelWord I = UInt256.ofNat (erc6909SelNat i) := by
  have hci : I.calldata.extract 0 4 = erc6909SelBytes i := (byteArray_eq_of_beq hsel).symm
  refine ⟨fun j hj hji => erc6909ArmMiss hsz hj ?_, ?_, ?_⟩
  · rw [hci]
    interval_cases i <;> interval_cases j <;> first | omega | decide
  · rw [erc6909ArmEq I hsz i hi, hsel]
    decide
  · interval_cases i <;> simp only [erc6909SelBytes] at hsel <;>
      exact erc6909SelWord_eq_of_beq I hsz _ _ _ _ _ (by decide) hsel

/-! ### Dispatcher reachability -/

open erc6909BenchBlocks in
/-- The solc prologue (blocks 0 and 15): free pointer, callvalue and calldata-size guards. -/
theorem erc6909ReachSplit {σ A I} {g : Sat256}
    (hcode : I.code = erc6909BenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I) (UInt256.ofNat 25) []
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have r0 : RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := erc6909Bench_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact ⟨_, _, erc6909Bench_block_15_fallthrough (by rd_stack)
    (lt_four_eq_zero_of_ge hsz hsize) r1⟩

open erc6909BenchBlocks in
/-- The prologue, the split (block 25) and the selector arms to the body of arm `i`. -/
theorem erc6909ReachBody {σ A I} {g : Sat256} (i : ℕ) (hi : i < 8)
    (hcode : I.code = erc6909BenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : (erc6909SelBytes i == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork erc6909BenchBytecode I g (initState σ g A I)
        (UInt256.ofNat (erc6909BodyPc i))
        [erc6909SelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨hmiss, htake, hw⟩ := erc6909ArmFacts hsz i hi hsel
  obtain ⟨_, _, r25⟩ := erc6909ReachSplit (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize
  have hgt : UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) =
      UInt256.gt (UInt256.ofNat 1435136663) (UInt256.ofNat (erc6909SelNat i)) := by
    rw [hw]
  interval_cases i
  · have r88 := erc6909Bench_block_25_taken (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) ≠ ⟨0⟩ by
        rw [hgt]; decide) r25
    exact ⟨_, _, erc6909Bench_block_88_taken (by rd_stack) htake r88⟩
  · have r88 := erc6909Bench_block_25_taken (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) ≠ ⟨0⟩ by
        rw [hgt]; decide) r25
    have r99 := erc6909Bench_block_88_fallthrough (by rd_stack) (hmiss 0 (by omega) (by omega)) r88
    exact ⟨_, _, erc6909Bench_block_99_taken (by rd_stack) htake r99⟩
  · have r88 := erc6909Bench_block_25_taken (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) ≠ ⟨0⟩ by
        rw [hgt]; decide) r25
    have r99 := erc6909Bench_block_88_fallthrough (by rd_stack) (hmiss 0 (by omega) (by omega)) r88
    have r110 := erc6909Bench_block_99_fallthrough (by rd_stack) (hmiss 1 (by omega) (by omega))
      r99
    exact ⟨_, _, erc6909Bench_block_110_taken (by rd_stack) htake r110⟩
  · have r88 := erc6909Bench_block_25_taken (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) ≠ ⟨0⟩ by
        rw [hgt]; decide) r25
    have r99 := erc6909Bench_block_88_fallthrough (by rd_stack) (hmiss 0 (by omega) (by omega)) r88
    have r110 := erc6909Bench_block_99_fallthrough (by rd_stack) (hmiss 1 (by omega) (by omega))
      r99
    have r121 := erc6909Bench_block_110_fallthrough (by rd_stack) (hmiss 2 (by omega) (by omega))
      r110
    exact ⟨_, _, erc6909Bench_block_121_taken (by rd_stack) htake r121⟩
  · have r41 := erc6909Bench_block_25_fallthrough (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) = ⟨0⟩ by
        rw [hgt]; decide) r25
    exact ⟨_, _, erc6909Bench_block_41_taken (by rd_stack) htake r41⟩
  · have r41 := erc6909Bench_block_25_fallthrough (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) = ⟨0⟩ by
        rw [hgt]; decide) r25
    have r52 := erc6909Bench_block_41_fallthrough (by rd_stack) (hmiss 4 (by omega) (by omega)) r41
    exact ⟨_, _, erc6909Bench_block_52_taken (by rd_stack) htake r52⟩
  · have r41 := erc6909Bench_block_25_fallthrough (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) = ⟨0⟩ by
        rw [hgt]; decide) r25
    have r52 := erc6909Bench_block_41_fallthrough (by rd_stack) (hmiss 4 (by omega) (by omega)) r41
    have r63 := erc6909Bench_block_52_fallthrough (by rd_stack) (hmiss 5 (by omega) (by omega)) r52
    exact ⟨_, _, erc6909Bench_block_63_taken (by rd_stack) htake r63⟩
  · have r41 := erc6909Bench_block_25_fallthrough (by rd_stack)
      (show UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) = ⟨0⟩ by
        rw [hgt]; decide) r25
    have r52 := erc6909Bench_block_41_fallthrough (by rd_stack) (hmiss 4 (by omega) (by omega)) r41
    have r63 := erc6909Bench_block_52_fallthrough (by rd_stack) (hmiss 5 (by omega) (by omega)) r52
    have r74 := erc6909Bench_block_63_fallthrough (by rd_stack) (hmiss 6 (by omega) (by omega)) r63
    exact ⟨_, _, erc6909Bench_block_74_taken (by rd_stack) htake r74⟩

open erc6909BenchBlocks in
theorem erc6909X_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = erc6909BenchBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  have r0 : RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact erc6909Bench_block_12 (by rd_stack)
    (erc6909Bench_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

open erc6909BenchBlocks in
theorem erc6909X_short {σ A I} {g : Sat256}
    (hcode : I.code = erc6909BenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : I.calldata.size < 4) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  have r0 : RD fork erc6909BenchBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := erc6909Bench_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact erc6909Bench_block_132 (by rd_stack)
    (erc6909Bench_block_15_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1)

open erc6909BenchBlocks in
theorem erc6909X_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = erc6909BenchBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 8 → (erc6909SelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  have hm : ∀ j, j < 8 →
      UInt256.eq (UInt256.ofNat (erc6909SelNat j)) (erc6909SelWord I) = ⟨0⟩ :=
    fun j hj => erc6909ArmMiss hsz hj (hnm j hj)
  obtain ⟨_, _, r25⟩ := erc6909ReachSplit (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize
  by_cases hpivot : UInt256.gt (UInt256.ofNat 1435136663) (erc6909SelWord I) = ⟨0⟩
  · have r41 := erc6909Bench_block_25_fallthrough (by rd_stack) hpivot r25
    have r52 := erc6909Bench_block_41_fallthrough (by rd_stack) (hm 4 (by omega)) r41
    have r63 := erc6909Bench_block_52_fallthrough (by rd_stack) (hm 5 (by omega)) r52
    have r74 := erc6909Bench_block_63_fallthrough (by rd_stack) (hm 6 (by omega)) r63
    exact erc6909Bench_block_85 (by rd_stack)
      (erc6909Bench_block_74_fallthrough (by rd_stack) (hm 7 (by omega)) r74)
  · have r88 := erc6909Bench_block_25_taken (by rd_stack) hpivot r25
    have r99 := erc6909Bench_block_88_fallthrough (by rd_stack) (hm 0 (by omega)) r88
    have r110 := erc6909Bench_block_99_fallthrough (by rd_stack) (hm 1 (by omega)) r99
    have r121 := erc6909Bench_block_110_fallthrough (by rd_stack) (hm 2 (by omega)) r110
    exact erc6909Bench_block_132 (by rd_stack)
      (erc6909Bench_block_121_fallthrough (by rd_stack) (hm 3 (by omega)) r121)

/-! ## Shared ABI-decoder routine -/

/-- The solc address mask `(1 << 160) - 1` as the generated summaries spell it. -/
theorem erc6909AddrMask :
    UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1) =
      solcAddrMask := by
  decide

open erc6909BenchBlocks in
/-- ERC6909's optimizer-on bytecode shares one inlined address decoder at pc 1629 (blocks 1629,
    1651): a canonical address word is returned to `ret`. -/
theorem erc6909DecodeAddrOk {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {off ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork erc6909BenchBytecode ee g s0 ⟨1629⟩ (off :: ret :: R) mem aw rdata acc k C)
    (hcanon : (uInt256OfByteArray (ee.calldata.readBytes off.toNat 32)).toNat
        < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret
      (uInt256OfByteArray (ee.calldata.readBytes off.toNat 32) :: R) mem aw rdata acc k' C' := by
  have r1651 := erc6909Bench_block_1629_taken (by rd_stack) (by
    rw [erc6909AddrMask, solcAddrCanon_eq hcanon]
    decide) h
  exact ⟨_, _, erc6909Bench_block_1651 (by rd_stack) hret r1651⟩

open erc6909BenchBlocks in
/-- The inlined address decoder reverts (blocks 1629, 1648) on a non-canonical word. -/
theorem erc6909DecodeAddrRevert {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {off ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork erc6909BenchBytecode ee g s0 ⟨1629⟩ (off :: ret :: R) mem aw rdata acc k C)
    (hnc : UInt256.eq (uInt256OfByteArray (ee.calldata.readBytes off.toNat 32))
      (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes off.toNat 32)) solcAddrMask) =
        ⟨0⟩)
    (hov : R.length + 6 ≤ 1024) :
    RDrev fork erc6909BenchBytecode g s0 :=
  erc6909Bench_block_1648 (by rd_stack)
    (erc6909Bench_block_1629_fallthrough (by rd_stack) (by rw [erc6909AddrMask]; exact hnc) h)

end OpenZeppelinBench.ERC6909
