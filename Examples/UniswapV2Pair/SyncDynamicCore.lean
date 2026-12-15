import Examples.UniswapV2Pair.Routines
import Examples.UniswapV2Pair.PairDynamicMemory
import Reasoning.HeapMemory
import Examples.UniswapV2Pair.RuntimeBlocks_027
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
open uniswapV2PairBlocks
set_option maxRecDepth 2000000

abbrev uniswapSyncTopic : UInt256 :=
  ⟨0x1c411e9a96e071241c2f21f7726b17ae89e3cab4c78be50e062b03a9fffbbad1⟩

abbrev uniswapSyncReserve0Word (packed : UInt256) : UInt256 :=
  UInt256.land reserve112Mask packed

abbrev uniswapSyncReserve1Word (packed : UInt256) : UInt256 :=
  UInt256.land reserve112Mask (UInt256.div packed reserve112Shift)

def uniswapSyncLogReserve0Mem (packed : UInt256) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray (uniswapSyncReserve0Word packed)).write 0 mem 128 32

def uniswapSyncLogMem (packed : UInt256) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray (uniswapSyncReserve1Word packed)).write 0
    (uniswapSyncLogReserve0Mem packed mem) 160 32

set_option maxHeartbeats 3000000 in
/-- Shared `_update` suffix that emits the `Sync(uint112,uint112)` event from the packed reserve
word and jumps to the dynamic return pc. The memory-cost hypotheses keep the helper independent of
the caller's current memory-active-word shape. -/
theorem RD.uniswapUpdateEmitSyncAndJumpCore {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ}
    {packed elapsed timestamp reserve1 reserve0 balance1 balance0 ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray} {aw awLoad awStore0 awLog ptr : UInt256}
    {mcostLoad mcostStore0 mcostStore1 mcostLoadLog mcostLog : ℕ}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7339⟩
      (reserve112Shift :: reserve112Mask :: packed :: elapsed :: timestamp :: reserve1 ::
        reserve0 :: balance1 :: balance0 :: ret :: R)
      mem aw rdata acc k C)
    (_hmcLoad : Cₘ (M aw ⟨64⟩ ⟨32⟩) - Cₘ aw = mcostLoad)
    (hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = ptr)
    (hawLoad : UInt256.ofNat (MachineState.M aw.toNat 64 32) = awLoad)
    (_hmcStore0 : Cₘ (M awLoad ptr ⟨32⟩) - Cₘ awLoad = mcostStore0)
    (hawStore0 : UInt256.ofNat (MachineState.M awLoad.toNat ptr.toNat 32) = awStore0)
    (_hmcStore1 : Cₘ (M awStore0 (ptr + ⟨32⟩) ⟨32⟩) - Cₘ awStore0 = mcostStore1)
    (hawStore1 :
      UInt256.ofNat (MachineState.M awStore0.toNat (((ptr : UInt256) + ⟨32⟩).toNat) 32) =
        awLog)
    (_hmcLoadLog : Cₘ (M awLog ⟨64⟩ ⟨32⟩) - Cₘ awLog = mcostLoadLog)
    (hmload64Log :
      (if (⟨64⟩ : UInt256).toNat ≥ (pairDynamicMem mem ptr (uniswapSyncReserve0Word packed) (uniswapSyncReserve1Word packed)).size then ⟨0⟩
       else UInt256.ofNat
         (fromByteArrayBigEndian
          ((pairDynamicMem mem ptr (uniswapSyncReserve0Word packed) (uniswapSyncReserve1Word packed)).readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ptr)
    (hawLoadLog : UInt256.ofNat (MachineState.M awLog.toNat 64 32) = awLog)
    (_hmcLog : Cₘ (M awLog ptr (⟨64⟩ + UInt256.sub ptr ptr)) - Cₘ awLog = mcostLog)
    (hawLog : UInt256.ofNat
      (MachineState.M awLog.toNat ptr.toNat
        (((⟨64⟩ : UInt256) + UInt256.sub ptr ptr).toNat)) =
        awLog)
    (hperm : ee.perm = true)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 16 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret R
      (pairDynamicMem mem ptr (uniswapSyncReserve0Word packed) (uniswapSyncReserve1Word packed)) awLog rdata acc k' C' := by
  have hload : memLoad (UInt256.ofNat 64) mem = ptr := hmload64
  have r1 := uniswapV2Pair_seg_7339_7350 (by rd_stack) h
  simp only [rd_block] at r1
  rw [hload] at r1
  have r2 := uniswapV2Pair_block_7350 (by rd_stack) hperm hret r1
  simp only [rd_block] at r2
  have r3 : RD fork _ _ _ _ _ R
      (pairDynamicMem mem ptr (uniswapSyncReserve0Word packed) (uniswapSyncReserve1Word packed))
      (M (M (M (M (M aw (UInt256.ofNat 64) ⟨32⟩) ptr ⟨32⟩) (ptr + UInt256.ofNat 32) ⟨32⟩)
        (UInt256.ofNat 64) ⟨32⟩)
        (memLoad (UInt256.ofNat 64)
          (pairDynamicMem mem ptr (uniswapSyncReserve0Word packed) (uniswapSyncReserve1Word packed)))
        (UInt256.ofNat 64 + UInt256.sub ptr (memLoad (UInt256.ofNat 64)
          (pairDynamicMem mem ptr (uniswapSyncReserve0Word packed)
            (uniswapSyncReserve1Word packed))))) _ _ _ _ := r2
  rw [show memLoad (UInt256.ofNat 64) (pairDynamicMem mem ptr (uniswapSyncReserve0Word packed)
      (uniswapSyncReserve1Word packed)) = ptr from hmload64Log,
    show M aw (UInt256.ofNat 64) ⟨32⟩ = awLoad from hawLoad,
    show M awLoad ptr ⟨32⟩ = awStore0 from hawStore0,
    show M awStore0 (ptr + UInt256.ofNat 32) ⟨32⟩ = awLog from hawStore1,
    show M awLog (UInt256.ofNat 64) ⟨32⟩ = awLog from hawLoadLog,
    show M awLog ptr (UInt256.ofNat 64 + UInt256.sub ptr ptr) = awLog from hawLog] at r3
  exact ⟨_, _, r3⟩

end UniswapV2Pair
