import Examples.UniswapV2Pair.ConstructorMemory
import Examples.UniswapV2Pair.CreationBlocks_001

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

set_option maxRecDepth 2000

open uniswapV2PairCreationBlocks in
/-- Prologue (creation blocks 0, 17): free pointer, `unlocked = 1`, the non-payable guard. -/
theorem uniswapConstructorEntryCases {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairInitcode) (hperm : I.perm = true) :
    (I.weiValue ≠ ⟨0⟩ ∧ RDrev fork uniswapV2PairInitcode g (initState σ g A I)) ∨
    (I.weiValue = ⟨0⟩ ∧ ∃ k C,
      RD fork uniswapV2PairInitcode I g (initState σ g A I) ⟨23⟩ []
        solcFreePtrMem ⟨3⟩ ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨1⟩) k C) := by
  have r0 : RD fork (uniswapV2PairCreationBytecode ++ ByteArray.empty) I g (initState σ g A I) ⟨0⟩
      [] ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState (hcode.trans uniswapV2PairInitcode_eq)
  by_cases hz : I.weiValue = ⟨0⟩
  · obtain ⟨_, _, r1⟩ := uniswapV2PairCreation_block_0_taken (by rd_stack) hperm
      (by rw [hz]; decide) r0
    rw [← uniswapV2PairInitcode_eq] at r1
    have haw : M (UInt256.ofNat 0) (UInt256.ofNat 64) ⟨32⟩ = ⟨3⟩ := by decide
    simp only [rd_block] at r1
    rw [haw] at r1
    exact Or.inr ⟨hz, _, _, ctor_run r1 with [jumpdest, pop]⟩
  · obtain ⟨_, _, r1⟩ := uniswapV2PairCreation_block_0_fallthrough (by rd_stack) hperm
      (isZero_eq_zero_of_ne hz) r0
    exact Or.inl ⟨hz, uniswapV2PairInitcode_eq ▸ uniswapV2PairCreation_block_17 (by rd_stack) r1⟩

end UniswapV2Pair
