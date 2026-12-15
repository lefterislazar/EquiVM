import Examples.UniswapV2Pair.BurnFirstBalanceRuntime

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeSecondBalanceOfExtcodesize
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {out : ByteArray} {balance0 token1 : UInt256} {R : List UInt256} {k C : ℕ}
    (rd4324 : RD fork uniswapV2PairBytecode I g s0 ⟨4324⟩
      (balance0 :: ⟨0⟩ :: token1 :: R)
      (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) out)
      balanceOfThisStaticcallActiveWords out σ k C)
    (hout32 : 32 ≤ out.size) (houtSize : out.size < UInt256.size)
    (hov : R.length + 24 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4387⟩
      (UInt256.land token1 solcAddrMask :: UInt256.land token1 solcAddrMask ::
        ⟨128⟩ :: ⟨36⟩ :: ⟨128⟩ :: ⟨32⟩ :: ⟨164⟩ :: balanceOfSelectorWord ::
        UInt256.land token1 solcAddrMask :: ⟨0⟩ :: balance0 :: token1 :: R)
      (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) out)
      balanceOfThisStaticcallActiveWords out σ k' C' := by
  have r := uniswapV2Pair_seg_4324_4387 (by rd_stack) rd4324
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) out)
      = ⟨128⟩ from balanceOfThisStaticcallMem_mload64_of_size_ge _ out hout32 houtSize] at r
  rw [show ((UInt256.ofNat I.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) out) (⟨128⟩ : UInt256).toNat 32)
      ((⟨128⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) out from rfl,
    show memLoad (UInt256.ofNat 64) (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) out)
      = ⟨128⟩ from balanceOfThisRebuiltCalldataMem_mload64_of_size_ge _ out hout32 houtSize] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeSecondBalanceOfResultBranchesOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {o : ByteArray} {target : UInt256} {R : List UInt256} {k C : ℕ}
    (rd4387 : RD fork uniswapV2PairBytecode I g s0 ⟨4387⟩
      (target :: target :: ⟨128⟩ :: ⟨36⟩ :: ⟨128⟩ :: ⟨32⟩ :: ⟨164⟩ ::
        balanceOfSelectorWord :: target :: R)
      (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o) balanceOfThisStaticcallActiveWords
      o σ k C)
    (hdepth : I.depth.val < 1024) (hcode : extCodeSizeWord σ target ≠ ⟨0⟩)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hov : R.length + 20 ≤ 1024) :
    ∃ (σ'' : AccountMap)
      (z1 : Bool) (o1 : ByteArray) (A_in1 : Substate) (callGas1 : UInt256),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ'', g'', A', z1, o1) = Ethereum.EVM.Θ
          fork σ A_in1
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas1 ⟨0⟩ ⟨0⟩
          ((balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ (z1 = false → RDrev fork uniswapV2PairBytecode g s0)
      ∧ (z1 = true → o1.size < 32 → RDrev fork uniswapV2PairBytecode g s0)
      ∧ (z1 = true → 32 ≤ o1.size → ∃ k' C',
        RD fork uniswapV2PairBytecode I g s0 ⟨4444⟩
          (UInt256.ofNat (fromByteArrayBigEndian (o1.extract 0 32)) :: R)
          (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
          balanceOfThisStaticcallActiveWords o1 σ'' k' C')
      ∧ o1.size < UInt256.size := by
  obtain ⟨gasWord, _, _, rd4402⟩ :=
    RD.solcExtcodesizeGuardOkGas (okPc := ⟨4399⟩) rd4387 hcode
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) (by uniswap_decode) (by jump_dest)
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by simp only [List.length_cons]; omega)
  obtain ⟨σ'', z1, o1, A_in1, callGas1, k', C', hΘ1, rd4403, ho1Size⟩ :=
    RD.solcStaticcall rd4402 (by uniswap_decode) hdepth
      (by simp only [List.length_cons]; omega)
  refine ⟨σ'', z1, o1, A_in1, callGas1, ?_, ?_, ?_, ?_, ho1Size⟩
  · simpa [balanceOfThisRebuiltStaticcallMem] using! hΘ1
  · intro hz1
    have hstatus : (if z1 then (⟨1⟩ : UInt256) else ⟨0⟩) = ⟨0⟩ := by
      simp [hz1]
    exact RD.solcCallSuccessGuardMissing (okPc := ⟨4419⟩) rd4403 hstatus
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) ho1Size
      (by simp only [List.length_cons]; omega)
  · intro hz1 hshort
    have hstatus : (if z1 then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz1]
      decide
    obtain ⟨_, _, rd4421⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨4419⟩) rd4403 hstatus
        (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
        (by uniswap_decode) (by jump_dest) (by uniswap_decode) (by uniswap_decode)
        (by simp only [List.length_cons]; omega)
    exact RD.uniswapRebuiltBalanceOfReturnWordDecodeShortReverts
      (pc := ⟨4421⟩) (okPc := ⟨4441⟩) (self := UInt256.ofNat I.codeOwner.val)
      rd4421 ho32 hoSize hshort ho1Size
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
      (by omega)
  · intro hz1 ho132
    have hstatus : (if z1 then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz1]
      decide
    obtain ⟨_, _, rd4421⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨4419⟩) rd4403 hstatus
        (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
        (by uniswap_decode) (by jump_dest) (by uniswap_decode) (by uniswap_decode)
        (by simp only [List.length_cons]; omega)
    obtain ⟨k'', C'', rd4444⟩ :=
      RD.uniswapRebuiltBalanceOfReturnWordDecodeOk
        (pc := ⟨4421⟩) (okPc := ⟨4441⟩) (self := UInt256.ofNat I.codeOwner.val)
        rd4421 ho32 hoSize ho132 ho1Size
        (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
        (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
        (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
        (by jump_dest) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
        (by omega)
    exact ⟨k'', C'', rd4444⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeSecondBalanceOfMissingCodeReverts
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw target : UInt256} {R : List UInt256} {k C : ℕ}
    (rd4387 : RD fork uniswapV2PairBytecode I g s0 ⟨4387⟩
      (target :: target :: R) mem aw rdata σ k C)
    (hnoCode : extCodeSizeWord σ target = ⟨0⟩) (hov : R.length + 4 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g s0 := by
  exact RD.solcExtcodesizeGuardMissing (okPc := ⟨4399⟩) rd4387 hnoCode
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) hov

end UniswapV2Pair
