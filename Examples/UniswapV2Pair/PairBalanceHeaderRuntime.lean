import Examples.UniswapV2Pair.PairBalanceCallRuntime
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

abbrev PairBalanceCallSite.headerPc : PairBalanceCallSite → UInt256
  | .burn0 => ⟨4640⟩
  | .burn1 => ⟨4754⟩
  | .swap0 => ⟨2092⟩
  | .swap1 => ⟨2206⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPairBalanceHeaderStored
    {g : Sat256} {s0 : State} {I : ExecutionEnv} {site : PairBalanceCallSite}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw ptr : UInt256} {R : List UInt256} {k C : Nat}
    (rd : RD fork uniswapV2PairBytecode I g s0 site.headerPc R mem aw rdata acc k C)
    (hin : 96 ≤ mem.size) (hgap : ptr.toNat - mem.size < USize.size) (hlo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hawLo : 96 ≤ aw.toNat * 32)
    (hfit : ptr.toNat + 67 < UInt256.size) (hread : mem.readWithPadding 64 32 = ptr.toByteArray)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork uniswapV2PairBytecode I g s0 (site.headerPc + ⟨22⟩) (ptr :: ptr :: R)
      (balanceDynamicCalldataMem mem ptr (UInt256.ofNat I.codeOwner.val))
      (balanceDynamicCalldataWords aw ptr) rdata acc k' C' := by
  have h64c : (⟨64⟩ : UInt256).toNat + 32 ≤ aw.toNat * 32 := hawLo
  have hload : memoryWordLoad mem ⟨64⟩ = ptr :=
    mloadWordValue_of_readWithPadding (by change 64 < mem.size; omega) hread
  have haw64 : memoryWordActiveWords aw ⟨64⟩ = aw := UInt256_M_same_of_cover aw ⟨64⟩ haw h64c
  obtain ⟨hm64, hw64⟩ := balanceDynamicCalldataMem_mload64 aw ptr (UInt256.ofNat I.codeOwner.val)
    hin hlo hgap hfit haw hread
  have hload' : memLoad (UInt256.ofNat 64) mem = ptr := hload
  have haw' : M aw (UInt256.ofNat 64) ⟨32⟩ = aw := haw64
  cases site
  all_goals
    first
    | have r := uniswapV2Pair_seg_4640_4662 (by rd_stack) rd
    | have r := uniswapV2Pair_seg_4754_4776 (by rd_stack) rd
    | have r := uniswapV2Pair_seg_2092_2114 (by rd_stack) rd
    | have r := uniswapV2Pair_seg_2206_2228 (by rd_stack) rd
    simp only [rd_block] at r
    rw [hload', haw'] at r
    change RD fork _ _ _ _ _
      (memoryWordLoad (balanceDynamicCalldataMem mem ptr (UInt256.ofNat I.codeOwner.val)) ⟨64⟩ :: ptr :: R)
      (balanceDynamicCalldataMem mem ptr (UInt256.ofNat I.codeOwner.val))
      (memoryWordActiveWords (balanceDynamicCalldataWords aw ptr) ⟨64⟩) _ _ _ _ at r
    rw [hm64, hw64] at r
    exact ⟨_, _, r⟩

end UniswapV2Pair
