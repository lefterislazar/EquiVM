import Examples.UniswapV2Pair.MintRuntimeBalance
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeReservesLoaded
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {toWord ret sel : UInt256} {k C : ℕ}
    (rd4179 : RD fork uniswapV2PairBytecode I g s0 ⟨4179⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, toWord, ret, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4189⟩
      [reserve1Word σ I, reserve0Word σ I, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, toWord, ret, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have rd2852 := uniswapV2Pair_seg_4179_4187 (by rd_stack) rd4179
  simp only [rd_block] at rd2852
  obtain ⟨_, _, rd4187⟩ := RD.uniswapGetReservesRoutine rd2852 (by jump_dest) (by simp)
  have rd4189 := uniswapV2Pair_seg_4187_4189 (by simp) rd4187
  simp only [rd_block] at rd4189
  exact ⟨_, _, rd4189⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeFirstBalanceOfExtcodesize
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {toWord ret sel : UInt256} {k C : ℕ}
    (rd4179 : RD fork uniswapV2PairBytecode I g s0 ⟨4179⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, toWord, ret, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 ⟨4267⟩
      [UInt256.land solcAddrMask (solcSlotWordAt ⟨6⟩ σ I),
        UInt256.land solcAddrMask (solcSlotWordAt ⟨6⟩ σ I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask (solcSlotWordAt ⟨6⟩ σ I), ⟨0⟩,
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ I),
        UInt256.land solcAddrMask (solcSlotWordAt ⟨6⟩ σ I),
        reserve1Word σ I, reserve0Word σ I, ⟨0⟩, ⟨0⟩, toWord, ret, sel]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty σ k' C' := by
  obtain ⟨_, _, rd4189⟩ := uniswapBurnRuntimeReservesLoaded rd4179
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_4189_4267 (by rd_stack) rd4189
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ from solcFreePtrMem_mload64] at r
  rw [show ((UInt256.ofNat I.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        solcFreePtrMem (⟨128⟩ : UInt256).toNat 32)
      ((⟨128⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val) from rfl,
    show memLoad (UInt256.ofNat 64) (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) =
      ⟨128⟩ from balanceOfThisCalldataMem_mload64 _] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
theorem uniswapBurnRuntimeFirstBalanceOfMissingCodeReverts
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {aw target : UInt256} {R : List UInt256} {k C : ℕ}
    (rd4267 : RD fork uniswapV2PairBytecode I g s0 ⟨4267⟩
      (target :: target :: R) mem aw rdata σ k C)
    (hnoCode : extCodeSizeWord σ target = ⟨0⟩) (hov : R.length + 4 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g s0 := by
  exact RD.solcExtcodesizeGuardMissing (okPc := ⟨4279⟩) rd4267 hnoCode
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) hov

end UniswapV2Pair
