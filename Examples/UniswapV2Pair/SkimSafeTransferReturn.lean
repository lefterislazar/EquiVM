import Examples.UniswapV2Pair.SkimSafeTransferRuntime
import Examples.UniswapV2Pair.RuntimeBlocks_024
import Examples.UniswapV2Pair.RuntimeBlocks_025
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair
open uniswapV2PairBlocks

/-!
  Dynamic `_safeTransfer` return-data tails for the Uniswap runtime.

  The control-flow idea is contract-independent, but these statements are still tied to
  Uniswap bytecode PCs and Skim memory layouts.
-/

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyHugeReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ}
    {status returnPc base gasMarker value toWord token ret : UInt256}
    {R : List UInt256} {callMem out : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (status :: returnPc :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: R)
      callMem gasMarker out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < UInt256.size)
    (hcallMem64 :
      (if (⟨64⟩ : UInt256).toNat ≥ callMem.size
       then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (callMem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
      base)
    (haw64 :
      UInt256.ofNat (MachineState.M gasMarker.toNat (⟨64⟩ : UInt256).toNat 32) =
        gasMarker)
    (hawBase :
      UInt256.ofNat (MachineState.M gasMarker.toNat base.toNat 32) = gasMarker)
    (hHugeCost : g.toNat <
      Cₘ (UInt256.ofNat (MachineState.M gasMarker.toNat ((base + ⟨32⟩).toNat) out.size)) -
        Cₘ gasMarker)
    (hR : R.length + 16 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hrdsz_ne : UInt256.ofNat out.size ≠ ⟨0⟩ := by
    intro hzero
    have hnat : (UInt256.ofNat out.size).toNat = 0 := by rw [hzero]; rfl
    rw [UInt256.toNat_ofNat_of_lt houtSize] at hnat
    exact houtNe hnat
  have r1 := uniswapV2Pair_block_6595_fallthrough (by rd_stack) (u256_eq_of_ne hrdsz_ne) h
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_seg_6608_6636 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad (UInt256.ofNat 64) callMem = base from hcallMem64,
    show M gasMarker (UInt256.ofNat 64) ⟨32⟩ = gasMarker from haw64,
    show M gasMarker (UInt256.ofNat 64) ⟨32⟩ = gasMarker from haw64,
    show M gasMarker base ⟨32⟩ = gasMarker from hawBase] at r2
  exact RD.returndatacopyOOG
    (Cₘ (UInt256.ofNat (MachineState.M gasMarker.toNat ((base + ⟨32⟩).toNat) out.size)) -
      Cₘ gasMarker)
    r2 (by skim_nd)
    (by erw [UInt256.toNat_ofNat_of_lt houtSize]; show 0 + out.size ≤ out.size; omega)
    (by simp [M, UInt256.toNat_ofNat_of_lt houtSize]; rfl)
    hHugeCost
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnFailureMessageFrom6697Reverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {base status value toWord token ret : UInt256}
    {R : List UInt256} {mem0 out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6697⟩
      (base :: status :: value :: toWord :: token :: ret :: R) mem0 aw0 out σ k C)
    (hR : R.length + 16 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact uniswapV2Pair_block_6697 (by rd_stack) h

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyFailureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {base value toWord token ret : UInt256}
    {R : List UInt256} {mem0 out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6652⟩
      (base :: ⟨0⟩ :: value :: toWord :: token :: ret :: R) mem0 aw0 out σ k C)
    (hR : R.length + 16 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have r1 := uniswapV2Pair_seg_6652_6659_taken (by rd_stack) (by decide) h
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_6692_fallthrough (by rd_stack) rfl r1
  simp only [rd_block] at r2
  exact uniswapV2Pair_block_6697 (by rd_stack) r2

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyTrueStatusToLengthLoaded {g : Sat256}
    {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {base retPtr value toWord token ret : UInt256}
    {R : List UInt256} {mem0 out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6652⟩
      (base :: ⟨1⟩ :: value :: toWord :: token :: ret :: R) mem0 aw0 out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (hloadBase :
      (if base.toNat ≥ mem0.size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian (mem0.readWithPadding base.toNat 32))) =
      UInt256.ofNat out.size)
    (hawBase : UInt256.ofNat (MachineState.M aw0.toNat base.toNat 32) = aw0)
    (hretPtr : (⟨32⟩ : UInt256) + base = retPtr)
    (hR : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6676⟩
      (UInt256.ofNat out.size :: retPtr :: base :: ⟨1⟩ ::
        value :: toWord :: token :: ret :: R)
      mem0 aw0 out σ k' C' := by
  have hsizeNe : UInt256.ofNat out.size ≠ ⟨0⟩ := by
    intro hzero
    have hnat : (UInt256.ofNat out.size).toNat = 0 := by rw [hzero]; rfl
    rw [UInt256.toNat_ofNat_of_lt (lt_size_of_lt_sign houtSize)] at hnat
    exact houtNe hnat
  have hsizeIsZero : UInt256.isZero (UInt256.ofNat out.size) = ⟨0⟩ :=
    isZero_eq_zero_of_ne hsizeNe
  have hload : memLoad base mem0 = UInt256.ofNat out.size := hloadBase
  have haw : M aw0 base ⟨32⟩ = aw0 := hawBase
  have r1 := uniswapV2Pair_seg_6652_6659_fallthrough (by rd_stack) (by decide) h
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_6659_fallthrough (by rd_stack)
    (by rw [hload]; exact hsizeIsZero) r1
  simp only [rd_block] at r2
  rw [hload, haw] at r2
  have r3 := uniswapV2Pair_seg_6668_6676 (by rd_stack) r2
  simp only [rd_block] at r3
  rw [hload, haw, show UInt256.ofNat 32 + base = retPtr from hretPtr] at r3
  exact ⟨_, _, r3⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyShortReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {next : UInt256} {T : List UInt256} {mem0 out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6676⟩
      (UInt256.ofNat out.size :: next :: T) mem0 aw0 out σ k C)
    (hs : out.size < 32) (ho : out.size < 2 ^ 255) (hT : T.length + 4 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hlt : UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256) = ⟨1⟩ :=
    Reasoning.Theory.ult_one (by
    rw [show (⟨32⟩ : UInt256).toNat = 32 from by decide,
      UInt256.toNat_ofNat_of_lt (lt_size_of_lt_sign ho)]
    exact hs)
  have r1 := uniswapV2Pair_seg_6676_6685_fallthrough (by rd_stack) (by erw [hlt]; decide) h
  exact uniswapV2Pair_block_6685 (by rd_stack) r1

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyFalseReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {base retPtr value toWord token ret : UInt256}
    {R : List UInt256} {mem0 out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6676⟩
      (UInt256.ofNat out.size :: retPtr :: base :: ⟨1⟩ :: value :: toWord :: token ::
        ret :: R)
      mem0 aw0 out σ k C)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < 2 ^ 255)
    (hword : UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) = ⟨0⟩)
    (hloadRet :
      (if retPtr.toNat ≥ mem0.size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian (mem0.readWithPadding retPtr.toNat 32))) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)))
    (hawRet : UInt256.ofNat (MachineState.M aw0.toNat retPtr.toNat 32) = aw0)
    (hR : R.length + 16 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hlt : UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256) = ⟨0⟩ := by
    apply Reasoning.Theory.ult_zero
    rw [show (⟨32⟩ : UInt256).toNat = 32 from by decide,
      UInt256.toNat_ofNat_of_lt (lt_size_of_lt_sign houtSize)]
    exact hout32
  have hload : memLoad retPtr mem0 = UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) :=
    hloadRet
  have haw : M aw0 retPtr ⟨32⟩ = aw0 := hawRet
  have r1 := uniswapV2Pair_seg_6676_6685_taken (by rd_stack) (by erw [hlt]; decide) h
  have r2 := uniswapV2Pair_block_6689 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [hload, haw] at r2
  rw [hword] at r2
  have r3 := uniswapV2Pair_block_6692_fallthrough (by rd_stack) rfl r2
  simp only [rd_block] at r3
  exact uniswapV2Pair_block_6697 (by rd_stack) r3

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyTrueToRet {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {base retPtr value toWord token ret : UInt256}
    {R : List UInt256} {mem0 out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6676⟩
      (UInt256.ofNat out.size :: retPtr :: base :: ⟨1⟩ :: value :: toWord :: token ::
        ret :: R)
      mem0 aw0 out σ k C)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < 2 ^ 255)
    (hword : UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) ≠ ⟨0⟩)
    (hloadRet :
      (if retPtr.toNat ≥ mem0.size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian (mem0.readWithPadding retPtr.toNat 32))) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)))
    (hawRet : UInt256.ofNat (MachineState.M aw0.toNat retPtr.toNat 32) = aw0)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true)
    (hR : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret R mem0 aw0 out σ k' C' := by
  have hlt : UInt256.lt (UInt256.ofNat out.size) (⟨32⟩ : UInt256) = ⟨0⟩ := by
    apply Reasoning.Theory.ult_zero
    rw [show (⟨32⟩ : UInt256).toNat = 32 from by decide,
      UInt256.toNat_ofNat_of_lt (lt_size_of_lt_sign houtSize)]
    exact hout32
  have hload : memLoad retPtr mem0 = UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) :=
    hloadRet
  have haw : M aw0 retPtr ⟨32⟩ = aw0 := hawRet
  have r1 := uniswapV2Pair_seg_6676_6685_taken (by rd_stack) (by erw [hlt]; decide) h
  have r2 := uniswapV2Pair_block_6689 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [hload, haw] at r2
  have r3 := uniswapV2Pair_block_6692_taken (by rd_stack) hword r2
  simp only [rd_block] at r3
  have r4 := uniswapV2Pair_block_6773 (by rd_stack) hret r3
  simp only [rd_block] at r4
  exact ⟨_, _, r4⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferReturnNonemptyReturnToCheck {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ}
    {status callRetOffset maskedToken value toWord token ret dataPtr finalAw : UInt256}
    {R : List UInt256} {mem0 memFinal out : ByteArray}
    {σ : AccountMap} {aw0 : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (status :: callRetOffset :: maskedToken :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: R) mem0 aw0 out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (hloadPtr :
      (if (⟨64⟩ : UInt256).toNat ≥ mem0.size
       then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem0.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
      dataPtr)
    (haw64 : UInt256.ofNat (MachineState.M aw0.toNat (⟨64⟩ : UInt256).toNat 32) = aw0)
    (hawDataPtr : UInt256.ofNat (MachineState.M aw0.toNat dataPtr.toNat 32) = aw0)
    (hmemFinal :
      out.write 0
        ((UInt256.toByteArray (UInt256.ofNat out.size)).write 0
          ((UInt256.toByteArray
            (dataPtr +
              (UInt256.land (UInt256.ofNat out.size + ⟨63⟩)
                (UInt256.lnot ⟨31⟩)))).write 0 mem0 64 32)
          dataPtr.toNat 32)
        ((dataPtr + ⟨32⟩).toNat) out.size =
      memFinal)
    (hawFinal :
      UInt256.ofNat
        (MachineState.M aw0.toNat ((dataPtr + ⟨32⟩).toNat) out.size) =
      finalAw)
    (hR : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6652⟩
      (dataPtr :: status :: value :: toWord :: token :: ret :: R)
      memFinal finalAw out σ k' C' := by
  have hsz : (UInt256.ofNat out.size).toNat = out.size :=
    UInt256.toNat_ofNat_of_lt (lt_size_of_lt_sign houtSize)
  have hrdsz_ne : UInt256.ofNat out.size ≠ ⟨0⟩ := by
    intro hzero
    have hnat : (UInt256.ofNat out.size).toNat = 0 := by rw [hzero]; rfl
    rw [hsz] at hnat
    exact houtNe hnat
  have hload : memLoad (UInt256.ofNat 64) mem0 = dataPtr := hloadPtr
  have r1 := uniswapV2Pair_block_6595_fallthrough (by rd_stack) (u256_eq_of_ne hrdsz_ne) h
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_6608 (by rd_stack)
    (by erw [hsz]; show 0 + out.size ≤ out.size; omega) r1
  simp only [rd_block] at r2
  rw [hload, show M aw0 (UInt256.ofNat 64) ⟨32⟩ = aw0 from haw64,
    show M aw0 (UInt256.ofNat 64) ⟨32⟩ = aw0 from haw64,
    show M aw0 dataPtr ⟨32⟩ = aw0 from hawDataPtr,
    show M aw0 (dataPtr + UInt256.ofNat 32) (UInt256.ofNat out.size) = finalAw by
      simp only [M]; rw [hsz]; exact hawFinal, hsz] at r2
  have r3 := uniswapV2Pair_seg_6646_6652 (by rd_stack) r2
  simp only [rd_block] at r3
  rw [← hmemFinal]
  exact ⟨_, _, r3⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferNonemptyReturnToCheck {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel status : UInt256}
    {o out : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (status :: ⟨360⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out σ k C)
    (houtNe : out.size ≠ 0) (houtSize : out.size < 2 ^ 255)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6652⟩
      (⟨292⟩ :: status :: value :: toWord :: token :: ret :: token1 :: token :: toWord ::
        ⟨570⟩ :: sel :: [])
      (skimSafeTransferReturnDataMem self o toWord value out)
      (skimSafeTransferReturnDataActiveWords out) out σ k' C' := by
  exact RD.uniswapSafeTransferReturnNonemptyReturnToCheck
    (R := token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
    h houtNe houtSize
    (skimSafeTransferCallMem2_mload64 self toWord value ho32 hoSize)
    (by skim_nd)
    (by skim_nd)
    (by
      rw [
        show (UInt256.ofNat out.size + ⟨63⟩) =
          UInt256.add (UInt256.ofNat out.size) ⟨63⟩ from rfl,
        show (⟨292⟩ : UInt256).toNat = 292 from by decide,
        show ((⟨292⟩ : UInt256) + ⟨32⟩).toNat = 324 from by decide]
      rfl)
    (by
      rw [show ((⟨292⟩ : UInt256) + ⟨32⟩).toNat = 324 from by decide]
      rfl)
    (by simp only [List.length_cons, List.length_nil]; omega)
set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferEmptyFailureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {callRetOffset maskedToken value toWord token ret : UInt256}
    {R : List UInt256} {mem out : ByteArray}
    {σ : AccountMap} {aw : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨0⟩ :: callRetOffset :: maskedToken :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: R)
      mem aw out σ k C)
    (hout : out.size = 0) (hR : R.length + 16 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have r1 := uniswapV2Pair_block_6595_taken (by rd_stack) (by rw [hout]; decide) h
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_6641 (by rd_stack) r1
  simp only [rd_block] at r2
  have r3 := uniswapV2Pair_seg_6646_6652 (by rd_stack) r2
  simp only [rd_block] at r3
  exact RD.uniswapSafeTransferReturnNonemptyFailureReverts (R := R) r3 hR

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeTransferEmptyReturnToRet {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {callRetOffset maskedToken value toWord token ret : UInt256}
    {R : List UInt256} {mem out : ByteArray}
    {σ : AccountMap} {aw : UInt256}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: callRetOffset :: maskedToken :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: R)
      mem aw out σ k C)
    (hout : out.size = 0)
    (hload96 :
      (if (⟨96⟩ : UInt256).toNat ≥ mem.size then
          ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨96⟩ : UInt256).toNat 32))) =
        ⟨0⟩)
    (haw96 : UInt256.ofNat (MachineState.M aw.toNat (⟨96⟩ : UInt256).toNat 32) = aw)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true)
    (hR : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret R mem aw out σ k' C' := by
  have r1 := uniswapV2Pair_block_6595_taken (by rd_stack) (by rw [hout]; decide) h
  simp only [rd_block] at r1
  have r2 := uniswapV2Pair_block_6641 (by rd_stack) r1
  simp only [rd_block] at r2
  have r3 := uniswapV2Pair_block_6646_fallthrough (by rd_stack) (by decide) r2
  simp only [rd_block] at r3
  have hload : memLoad (UInt256.ofNat 96) mem = ⟨0⟩ := hload96
  have r4 := uniswapV2Pair_block_6659_taken (by rd_stack) (by rw [hload]; decide) r3
  simp only [rd_block] at r4
  rw [hload, show M aw (UInt256.ofNat 96) ⟨32⟩ = aw from haw96] at r4
  have r5 := uniswapV2Pair_block_6692_taken (by rd_stack) (by decide) r4
  simp only [rd_block] at r5
  have r6 := uniswapV2Pair_block_6773 (by rd_stack) hret r5
  simp only [rd_block] at r6
  exact ⟨_, _, r6⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferEmptyFailureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o out : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨0⟩ :: ⟨360⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out acc k C)
    (hout : out.size = 0)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact RD.uniswapSafeTransferEmptyFailureReverts
    (R := token1 :: token :: toWord :: ⟨570⟩ :: sel :: []) h hout
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferEmptyReturnToRet {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 ret sel : UInt256}
    {o out : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨360⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ret :: token1 :: token :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out acc k C)
    (hout : out.size = 0)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret
      (token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out acc k' C' := by
  exact RD.uniswapSafeTransferEmptyReturnToRet
    (R := token1 :: token :: toWord :: ⟨570⟩ :: sel :: []) h hout
    (mloadWordValue_of_readWithPadding
      (by rw [skimSafeTransferCallMem2_size self toWord value ho32 hoSize]; skim_nd)
      (skimSafeTransferCallMem2_read96_zero self toWord value ho32 hoSize))
    (by skim_nd) hret
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSkimSafeTransferEmptyReturnTo5330 {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {self value toWord token token1 sel : UInt256}
    {o out : ByteArray} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨6595⟩
      (⟨1⟩ :: ⟨360⟩ :: UInt256.land token solcAddrMask :: ⟨96⟩ :: ⟨0⟩ ::
        value :: toWord :: token :: ⟨5330⟩ :: token1 :: token :: toWord :: ⟨570⟩ ::
        sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out acc k C)
    (hout : out.size = 0) (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5330⟩
      (token1 :: token :: toWord :: ⟨570⟩ :: sel :: [])
      (skimSafeTransferCallMem2 self o toWord value) (UInt256.ofNat 13) out acc k' C' := by
  exact RD.uniswapSkimSafeTransferEmptyReturnToRet h hout ho32 hoSize (by jump_dest)

end UniswapV2Pair
