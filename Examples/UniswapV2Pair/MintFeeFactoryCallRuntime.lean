import Examples.UniswapV2Pair.MintCommon
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
set_option maxRecDepth 2000000
namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxHeartbeats 1500000 in
theorem uniswapMintFeeRuntimeFactoryExtcodesizeOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ'' : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ} {reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7696 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7696⟩
      (reserve1 :: reserve0 :: ret :: R)
      mem
      feeToStaticcallActiveWords rdata σ'' k C)
    (hmem : 160 ≤ mem.size)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hov : R.length + 32 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g
      s0 ⟨7765⟩
      (mintFeeFactoryWord σ'' I :: mintFeeFactoryWord σ'' I :: ⟨128⟩ :: ⟨4⟩ :: ⟨128⟩ :: ⟨32⟩ ::
        ⟨132⟩ :: feeToSelectorWord :: mintFeeFactoryWord σ'' I :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 ::
        ret :: R)
      (feeToSelectorMem mem)
      feeToStaticcallActiveWords rdata σ'' k' C' := by
  have hld : memLoad (UInt256.ofNat 64) mem = ⟨128⟩ := mloadFreePtrValue (by omega) hread64
  have hsel : UInt256.shiftLeft (UInt256.land (UInt256.ofNat 4294967295)
      (UInt256.ofNat 25067096)) (UInt256.ofNat 224) = feeToSelectorShifted := by decide
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have hexp : UInt256.exp (UInt256.ofNat 256) (UInt256.ofNat 0) = ⟨1⟩ := by decide +kernel
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_7696_7765 (by rd_stack) rd7696
  simp only [rd_block] at r
  rw [hld, hsel, hmask, hexp, u256_div_one, solcAddrMask_idem_left_left] at r
  have hld2 : memLoad (UInt256.ofNat 64)
      (feeToSelectorShifted.toByteArray.write 0 mem (⟨128⟩ : UInt256).toNat 32) = ⟨128⟩ :=
    mloadFreePtrValue
      (by change 64 < (feeToSelectorMem mem).size; rw [feeToSelectorMem_size_of_ge160 hmem]; omega)
      (feeToSelectorMem_read64_of_ge160 hmem hread64)
  have haw : M (M (M feeToStaticcallActiveWords (UInt256.ofNat 64) ⟨32⟩) ⟨128⟩ ⟨32⟩)
      (UInt256.ofNat 64) ⟨32⟩ = feeToStaticcallActiveWords := by decide
  rw [hld2, show UInt256.ofNat 4 + (⟨128⟩ : UInt256) = ⟨132⟩ from by decide,
    show UInt256.sub (⟨132⟩ : UInt256) ⟨128⟩ = ⟨4⟩ from by decide, haw] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1500000 in
theorem uniswapMintFeeRuntimeFactoryMissingCodeRevertsOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ'' : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ} {reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7765 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7765⟩
      (mintFeeFactoryWord σ'' I :: mintFeeFactoryWord σ'' I :: ⟨128⟩ :: ⟨4⟩ :: ⟨128⟩ :: ⟨32⟩ ::
        ⟨132⟩ :: feeToSelectorWord :: mintFeeFactoryWord σ'' I :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 ::
        ret :: R)
      (feeToSelectorMem mem)
      feeToStaticcallActiveWords rdata σ'' k C)
    (hfactoryNoCode : extCodeSizeWord σ'' (mintFeeFactoryWord σ'' I) = ⟨0⟩)
    (hov : R.length + 32 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g
      s0 := by
  exact RD.solcExtcodesizeGuardMissing (okPc := ⟨7777⟩) rd7765 hfactoryNoCode
    (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
    (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
    (by mint_nd)
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1500000 in
theorem uniswapMintFeeRuntimeFactoryStaticcallMadeOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ'' : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ} {reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (rd7765 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7765⟩
      (mintFeeFactoryWord σ'' I :: mintFeeFactoryWord σ'' I :: ⟨128⟩ :: ⟨4⟩ :: ⟨128⟩ :: ⟨32⟩ ::
        ⟨132⟩ :: feeToSelectorWord :: mintFeeFactoryWord σ'' I :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 ::
        ret :: R)
      (feeToSelectorMem mem)
      feeToStaticcallActiveWords rdata σ'' k C)
    (hdepth : I.depth.val < 1024)
    (hfactoryCode : extCodeSizeWord σ'' (mintFeeFactoryWord σ'' I) ≠ ⟨0⟩)
    (hov : R.length + 32 ≤ 1024) :
    ∃ (σFee : AccountMap)
      (zFee : Bool) (outFee : ByteArray) (A_inFee : Substate) (callGasFee : UInt256)
      (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σFee, g'', A', zFee, outFee) = Ethereum.EVM.Θ
          fork σ'' A_inFee
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256 (mintFeeFactoryWord σ'' I))
          (toExecute fork σ'' (AccountAddress.ofUInt256 (mintFeeFactoryWord σ'' I)))
          callGasFee ⟨0⟩ ⟨0⟩
          ((feeToSelectorMem
            mem).readWithPadding
              128 4)
          (I.depth + 1) I.block I.tx false)
      ∧ RD fork uniswapV2PairBytecode I g
          s0 ⟨7781⟩
          ((if zFee then (⟨1⟩ : UInt256) else ⟨0⟩) :: ⟨132⟩ :: feeToSelectorWord ::
        mintFeeFactoryWord σ'' I :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
          (feeToStaticcallMem
            mem
            outFee)
          feeToStaticcallActiveWords outFee σFee k' C'
      ∧ outFee.size < UInt256.size := by
  let baseMem := mem
  let factory := mintFeeFactoryWord σ'' I
  obtain ⟨_, _, _, rd7780⟩ :=
    RD.solcExtcodesizeGuardOkGas (okPc := ⟨7777⟩) rd7765 hfactoryCode
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by jump_dest)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons]; omega)
  obtain ⟨σFee, zFee, outFee, A_inFee, callGasFee, k', C', hΘ, rd7781,
      houtFeeSize⟩ :=
    RD.solcStaticcall rd7780 (by mint_nd) hdepth
      (by simp only [List.length_cons]; omega)
  exact ⟨σFee, zFee, outFee, A_inFee, callGasFee, k', C',
    by simpa [baseMem, factory] using! hΘ,
    by simpa [baseMem, factory, feeToStaticcallMem, feeToStaticcallActiveWords] using! rd7781,
    houtFeeSize⟩

set_option maxHeartbeats 1500000 in
theorem uniswapMintFeeRuntimeFactoryResultBranchesFromCallOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
    {σ'' : AccountMap} {mem outFee : ByteArray} {k C : ℕ}
    {reserve0 reserve1 ret : UInt256} {R : List UInt256} {zFee : Bool}
    (rd7781 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7781⟩
      ((if zFee then (⟨1⟩ : UInt256) else ⟨0⟩) :: ⟨132⟩ :: feeToSelectorWord ::
        mintFeeFactoryWord σ'' I :: ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
      (feeToStaticcallMem
        mem
        outFee)
      feeToStaticcallActiveWords outFee σFee k C)
    (hmem : 160 ≤ mem.size)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (houtFeeSize : outFee.size < UInt256.size)
    (hov : R.length + 32 ≤ 1024) :
    (zFee = false →
      RDrev fork uniswapV2PairBytecode g
        s0)
    ∧ (zFee = true → outFee.size < 32 →
      RDrev fork uniswapV2PairBytecode g
        s0)
    ∧ (zFee = true → 32 ≤ outFee.size →
      ∃ k' C', RD fork uniswapV2PairBytecode I g
        s0 ⟨7825⟩
        (mintFeeKLastSlotWord σFee I :: UInt256.ofNat (fromByteArrayBigEndian (outFee.extract 0 32)) ::
        ⟨0⟩ :: ⟨0⟩ :: reserve1 :: reserve0 :: ret :: R)
        (feeToStaticcallMem
          mem
          outFee)
        feeToStaticcallActiveWords outFee σFee k' C') := by
  let baseMem := mem
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hstatus : (if zFee then (⟨1⟩ : UInt256) else ⟨0⟩) = ⟨0⟩ := by
      simp [hz]
    exact RD.solcCallSuccessGuardMissing (okPc := ⟨7797⟩) rd7781 hstatus
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) houtFeeSize
      (by simp only [List.length_cons]; omega)
  · intro hz hshort
    have hstatus : (if zFee then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz]
      decide
    obtain ⟨_, _, rd7799⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨7797⟩) rd7781 hstatus
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by jump_dest) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons]; omega)
    exact RD.solcUint256ReturnWordDecodeShortReverts (pc := ⟨7799⟩) (okPc := ⟨7819⟩)
      rd7799 hshort houtFeeSize
      (by mint_nd)
      (mloadFreePtrValue
        (by rw [feeToStaticcallMem_size_of_ge160 outFee hmem houtFeeSize]; omega) (feeToStaticcallMem_read64_of_ge160 outFee hmem houtFeeSize hread64))
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons]; omega)
  · intro hz hout32
    have hstatus : (if zFee then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz]
      decide
    obtain ⟨_, _, rd7799⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨7797⟩) rd7781 hstatus
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by jump_dest) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons]; omega)
    obtain ⟨_, _, rd7822⟩ :=
      RD.solcUint256ReturnWordDecodeOk (pc := ⟨7799⟩) (okPc := ⟨7819⟩)
        (retWord := UInt256.ofNat (fromByteArrayBigEndian (outFee.extract 0 32)))
        rd7799 hout32 houtFeeSize
        (by mint_nd)
        (mloadFreePtrValue
        (by rw [feeToStaticcallMem_size_of_ge160 outFee hmem houtFeeSize]; omega) (feeToStaticcallMem_read64_of_ge160 outFee hmem houtFeeSize hread64))
        (by
          rw [if_neg]
          · exact congrArg (fun bytes ↦ UInt256.ofNat (fromByteArrayBigEndian bytes))
              (feeToStaticcallMem_read128_of_ge160 outFee hmem hout32 houtFeeSize)
          · rw [feeToStaticcallMem_size_of_ge160 outFee hmem houtFeeSize]
            change ¬ 128 ≥ mem.size
            omega)
        (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by jump_dest) (by mint_nd) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons]; omega)
    obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_7822_7825 (by rd_stack) rd7822
    exact ⟨_, _, r⟩

end UniswapV2Pair
