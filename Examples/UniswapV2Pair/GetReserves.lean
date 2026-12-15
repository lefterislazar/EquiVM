import Reasoning.WordArithmetic
import Examples.UniswapV2Pair.Dispatch
import Examples.UniswapV2Pair.RuntimeBlocks_006
import Examples.UniswapV2Pair.RuntimeBlocks_013
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}


open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `getReserves()` getter -/

abbrev getReservesSlotWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt ⟨8⟩ σ I

abbrev reserve0Word (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (getReservesSlotWord σ I) reserve112Mask

abbrev reserve1Word (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (UInt256.div (getReservesSlotWord σ I) reserve112Shift) reserve112Mask

abbrev blockTimestampLastWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (UInt256.div (getReservesSlotWord σ I) reserve224Shift) reserve32Mask

theorem reserve112Word_lt (w : UInt256) :
    (UInt256.land w reserve112Mask).toNat < EVM.twoPow 112 := by
  rw [uland_toNat]
  have hmask : reserve112Mask.toNat = 2 ^ 112 - 1 := by decide
  rw [hmask]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num [EVM.twoPow])

theorem reserve32Word_lt (w : UInt256) :
    (UInt256.land w reserve32Mask).toNat < EVM.twoPow 32 := by
  rw [uland_toNat]
  have hmask : reserve32Mask.toNat = 2 ^ 32 - 1 := by decide
  rw [hmask]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num [EVM.twoPow])

theorem reserve112Mask_clean_of_lt (w : UInt256) (h : w.toNat < EVM.twoPow 112) :
    UInt256.land w reserve112Mask = w := by
  apply u256_inj
  rw [uland_toNat]
  have hmask : reserve112Mask.toNat = 2 ^ 112 - 1 := by decide
  rw [hmask]
  change Nat.land w.toNat (2 ^ 112 - 1) = w.toNat
  rw [nat_land_mask_eq_mod]
  exact Nat.mod_eq_of_lt (by simpa [EVM.twoPow] using h)

theorem reserve32Mask_clean_of_lt (w : UInt256) (h : w.toNat < EVM.twoPow 32) :
    UInt256.land w reserve32Mask = w := by
  apply u256_inj
  rw [uland_toNat]
  have hmask : reserve32Mask.toNat = 2 ^ 32 - 1 := by decide
  rw [hmask]
  change Nat.land w.toNat (2 ^ 32 - 1) = w.toNat
  rw [nat_land_mask_eq_mod]
  exact Nat.mod_eq_of_lt (by simpa [EVM.twoPow] using h)

theorem getReservesReturnEncoding (r0 r1 ts : UInt256)
    (hr0 : r0.toNat < EVM.twoPow 112)
    (hr1 : r1.toNat < EVM.twoPow 112)
    (hts : ts.toNat < EVM.twoPow 32) :
    encodeReturnValues? [uint112, uint112, uint32]
      [.int (Int.ofNat r0.toNat), .int (Int.ofNat r1.toNat),
        .int (Int.ofNat ts.toNat)] =
      some (UInt256.toByteArray r0 ++ UInt256.toByteArray r1 ++ UInt256.toByteArray ts) := by
  have hword0 : EVM.word r0.toNat = r0 := u256_ofNat_toNat r0
  have hword1 : EVM.word r1.toNat = r1 := u256_ofNat_toNat r1
  have hwordTs : EVM.word ts.toNat = ts := u256_ofNat_toNat ts
  have henc0 :
      encodeABIValue? uint112 (.int (Int.ofNat r0.toNat)) =
        some (EVM.Word.toBytesBE r0) := by
    simp [uint112, uint112Int, encodeABIValue?, encodeABIWord?, hword0, hr0]
  have henc1 :
      encodeABIValue? uint112 (.int (Int.ofNat r1.toNat)) =
        some (EVM.Word.toBytesBE r1) := by
    simp [uint112, uint112Int, encodeABIValue?, encodeABIWord?, hword1, hr1]
  have hencTs :
      encodeABIValue? uint32 (.int (Int.ofNat ts.toNat)) =
        some (EVM.Word.toBytesBE ts) := by
    simp [uint32, uint32Int, encodeABIValue?, encodeABIWord?, hwordTs, hts]
  have hhead : abiTupleHeadSize? [uint112, uint112, uint32] = some 96 := by
    simp [abiTupleHeadSize?, uint112, uint32, isDynamicABIType, staticABIEncodedSize?]
  have hdyn112 : isDynamicABIType uint112 = false := by rfl
  have hdyn32 : isDynamicABIType uint32 = false := by rfl
  rw [toByteArray_eq_toBytesBE r0, toByteArray_eq_toBytesBE r1, toByteArray_eq_toBytesBE ts]
  simp only [encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?, hhead, henc0,
    henc1, hencTs, hdyn112, hdyn32, bind, Option.bind, Bool.false_eq_true, ite_false,
    List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

theorem uniswapDecode_getReserves {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (getReservesTransition.params.map Param.name)
      (transitionSignature getReservesTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- The Stele `getReserves()` body returns the three packed values from slot 8. -/
theorem uniswapGetReservesBodyReturns (evm : EVM.State)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm ∅ getReservesTransition.body
      (.returned { contract := contract, locals := ∅ } evm
        (some  [
          .int (Int.ofNat (UInt256.land
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩) reserve112Mask).toNat),
          .int (Int.ofNat (UInt256.land
            (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
              reserve112Shift) reserve112Mask).toNat),
          .int (Int.ofNat (UInt256.land
            (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
              reserve224Shift) reserve32Mask).toNat)])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).run <|
      ExecBlock.consReturn <| ExecStmt.return (by
      have hload0 :
          storageLocLoad evm (uint112Loc0 ⟨8⟩) =
            .int (Int.ofNat (UInt256.land
              (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
              reserve112Mask).toNat) := by
        simpa using uniswapStorageLocLoad_uint112_offset0 evm ⟨8⟩
      have hload1 :
          storageLocLoad evm (uint112Loc14 ⟨8⟩) =
            .int (Int.ofNat (UInt256.land
              (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
                reserve112Shift) reserve112Mask).toNat) := by
        simpa using uniswapStorageLocLoad_uint112_offset14 evm ⟨8⟩
      have hloadTs :
          storageLocLoad evm (uint32Loc28 ⟨8⟩) =
            .int (Int.ofNat (UInt256.land
              (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
                reserve224Shift) reserve32Mask).toNat) := by
        simpa using uniswapStorageLocLoad_uint32_offset28 evm ⟨8⟩
      have hret0 :
          evalExpr? config { contract := contract, locals := ∅ } evm (.storage reserve0Ref) =
            .ok (.int (Int.ofNat (UInt256.land
              (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
              reserve112Mask).toNat)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint112Int) (slot := reserve0Ref)
          (er := ({ base := "reserve0", steps := [] } : EvaledStorageRef))
          (loc := uint112Loc0 ⟨8⟩)
          (hbase := by simp [reserve0Ref])
          (her := by simp [evalStorageRef, evalStorageRefSteps, reserve0Ref, EvalResult.bind,
            pure, bind])
          (hty := by rfl)
          (hloc := by rfl)]
        rw [hload0]
      have hret1 :
          evalExpr? config { contract := contract, locals := ∅ } evm (.storage reserve1Ref) =
            .ok (.int (Int.ofNat (UInt256.land
              (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
                reserve112Shift) reserve112Mask).toNat)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint112Int) (slot := reserve1Ref)
          (er := ({ base := "reserve1", steps := [] } : EvaledStorageRef))
          (loc := uint112Loc14 ⟨8⟩)
          (hbase := by simp [reserve1Ref])
          (her := by simp [evalStorageRef, evalStorageRefSteps, reserve1Ref, EvalResult.bind,
            pure, bind])
          (hty := by rfl)
          (hloc := by rfl)]
        rw [hload1]
      have hretTs :
          evalExpr? config { contract := contract, locals := ∅ } evm (.storage blockTimestampLastRef) =
            .ok (.int (Int.ofNat (UInt256.land
              (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩)
                reserve224Shift) reserve32Mask).toNat)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint32Int) (slot := blockTimestampLastRef)
          (er := ({ base := "blockTimestampLast", steps := [] } : EvaledStorageRef))
          (loc := uint32Loc28 ⟨8⟩)
          (hbase := by simp [blockTimestampLastRef])
          (her := by simp [evalStorageRef, evalStorageRefSteps, blockTimestampLastRef,
            EvalResult.bind, pure, bind])
          (hty := by rfl)
          (hloc := by rfl)]
        rw [hloadTs]
      simp only [Stele.evalExprs?.eq_def, hret0, hret1, hretTs, EvalResult.bind, bind, pure])

/-! ## Return wrapper memory -/

def getReservesReturn0Mem (r0 : UInt256) : ByteArray :=
  (UInt256.toByteArray r0).write 0 solcFreePtrMem 128 32

def getReservesReturn1Mem (r0 r1 : UInt256) : ByteArray :=
  (UInt256.toByteArray r1).write 0 (getReservesReturn0Mem r0) 160 32

def getReservesReturnMem (r0 r1 ts : UInt256) : ByteArray :=
  (UInt256.toByteArray ts).write 0 (getReservesReturn1Mem r0 r1) 192 32

theorem getReservesReturn0Mem_size (r0 : UInt256) :
    (getReservesReturn0Mem r0).size = 160 := by
  unfold getReservesReturn0Mem
  rw [toByteArray_write_eq _ _ _ (by rw [solcFreePtrMem_size]; omega)
      (by rw [solcFreePtrMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, solcFreePtrMem_size, ByteArray_zeroes_size,
    toByteArray_size]

theorem getReservesReturn1Mem_size (r0 r1 : UInt256) :
    (getReservesReturn1Mem r0 r1).size = 192 := by
  unfold getReservesReturn1Mem
  rw [toByteArray_write_eq _ _ _ (by rw [getReservesReturn0Mem_size])
      (by rw [getReservesReturn0Mem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, getReservesReturn0Mem_size,
    ByteArray_zeroes_size, 
    toByteArray_size]

theorem getReservesReturnMem_size (r0 r1 ts : UInt256) :
    (getReservesReturnMem r0 r1 ts).size = 224 := by
  unfold getReservesReturnMem
  rw [toByteArray_write_eq _ _ _ (by rw [getReservesReturn1Mem_size])
      (by rw [getReservesReturn1Mem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, getReservesReturn1Mem_size,
    ByteArray_zeroes_size, 
    toByteArray_size]

theorem getReservesReturn0Mem_read64 (r0 : UInt256) :
    (getReservesReturn0Mem r0).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold getReservesReturn0Mem
  rw [toByteArray_write_eq _ _ _ (by rw [solcFreePtrMem_size]; omega)
      (by rw [solcFreePtrMem_size]; exact lt_usize _ (by norm_num))]
  rw [readWithPadding_eq_extract _ 64 (by
      rw [ByteArray.size_append, ByteArray.size_append, solcFreePtrMem_size,
        ByteArray_zeroes_size, 
        toByteArray_size]
      omega)]
  rw [extract_append_left _ _ _ _ (by
      rw [ByteArray.size_append, solcFreePtrMem_size, ByteArray_zeroes_size]
      omega)]
  rw [extract_append_left _ _ _ _ (by rw [solcFreePtrMem_size]),
    ← readWithPadding_eq_extract _ 64 (by rw [solcFreePtrMem_size]), solcFreePtrMem_read64]

theorem getReservesReturnMem_read64 (r0 r1 ts : UInt256) :
    (getReservesReturnMem r0 r1 ts).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold getReservesReturnMem
  rw [write32_read_below _ _ 192 64 (by rw [toByteArray_size])
      (by rw [getReservesReturn1Mem_size]) (by omega)]
  unfold getReservesReturn1Mem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
      (by rw [getReservesReturn0Mem_size]) (by omega)]
  exact getReservesReturn0Mem_read64 r0

theorem getReservesReturnMem_mload64 (r0 r1 ts : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (getReservesReturnMem r0 r1 ts).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((getReservesReturnMem r0 r1 ts).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [getReservesReturnMem_size]; decide)
    (getReservesReturnMem_read64 r0 r1 ts)

set_option maxHeartbeats 800000 in
theorem getReservesReturnMem_read128_96 (r0 r1 ts : UInt256) :
    (getReservesReturnMem r0 r1 ts).readWithPadding 128 96 =
      UInt256.toByteArray r0 ++ UInt256.toByteArray r1 ++ UInt256.toByteArray ts := by
  rw [readWithPadding_eq_extract' _ 128 96 (by norm_num) (by norm_num)
      (by rw [getReservesReturnMem_size])]
  unfold getReservesReturnMem
  rw [toByteArray_write_eq _ _ _ (by rw [getReservesReturn1Mem_size])
      (by rw [getReservesReturn1Mem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_span
      (getReservesReturn1Mem r0 r1 ++
        ByteArray.zeroes ((192 - (getReservesReturn1Mem r0 r1).size)))
      (UInt256.toByteArray ts) 128 (128 + 96) (by
        rw [ByteArray.size_append, getReservesReturn1Mem_size, ByteArray_zeroes_size]
        omega) (by
        rw [ByteArray.size_append, getReservesReturn1Mem_size, ByteArray_zeroes_size]
        omega)]
  rw [ByteArray.size_append, getReservesReturn1Mem_size, ByteArray_zeroes_size]
  rw [show ByteArray.zeroes (192 - 192) = ByteArray.empty from zeroes_zero rfl]
  simp
  unfold getReservesReturn1Mem
  rw [toByteArray_write_eq _ _ _ (by rw [getReservesReturn0Mem_size])
      (by rw [getReservesReturn0Mem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_span
      (getReservesReturn0Mem r0 ++
        ByteArray.zeroes ((160 - (getReservesReturn0Mem r0).size)))
      (UInt256.toByteArray r1) 128 192 (by
        rw [ByteArray.size_append, getReservesReturn0Mem_size, ByteArray_zeroes_size]
        omega) (by
        rw [ByteArray.size_append, getReservesReturn0Mem_size, ByteArray_zeroes_size]
        omega)]
  rw [ByteArray.size_append, getReservesReturn0Mem_size, ByteArray_zeroes_size]
  rw [show ByteArray.zeroes (160 - 160) = ByteArray.empty from zeroes_zero rfl]
  simp
  unfold getReservesReturn0Mem
  rw [toByteArray_write_eq _ _ _ (by rw [solcFreePtrMem_size]; omega)
      (by rw [solcFreePtrMem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_right_window
      (solcFreePtrMem ++ ByteArray.zeroes ((128 - solcFreePtrMem.size)))
      (UInt256.toByteArray r0) 128 160 (by
        rw [ByteArray.size_append, solcFreePtrMem_size, ByteArray_zeroes_size])]
  rw [ByteArray.size_append, solcFreePtrMem_size, ByteArray_zeroes_size]
  norm_num
  repeat'
    first
    | rw [show (UInt256.toByteArray r0).extract 0 32 = UInt256.toByteArray r0 from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray r0).size ≤ 32
          rw [toByteArray_size])]
    | rw [show (UInt256.toByteArray r1).extract 0 32 = UInt256.toByteArray r1 from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray r1).size ≤ 32
          rw [toByteArray_size])]
    | rw [show (UInt256.toByteArray ts).extract 0 32 = UInt256.toByteArray ts from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray ts).size ≤ 32
          rw [toByteArray_size])]


end UniswapV2Pair

namespace Reasoning.Reach

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

/-! ## `getReserves()` runtime routines -/

/-- `getReserves()`'s storage routine (block 2852): loads slot 8 and returns the three
unpacked fields to `ret`. -/
theorem RD.uniswapGetReservesRoutine {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨2852⟩ (ret :: R) mem aw rdata
        σ k C)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 8 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret
      (UniswapV2Pair.blockTimestampLastWord σ ee :: UniswapV2Pair.reserve1Word σ ee ::
        UniswapV2Pair.reserve0Word σ ee :: R)
      mem aw rdata σ k' C' := by
  obtain ⟨_, _, r⟩ := uniswapV2PairBlocks.uniswapV2Pair_block_2852 (by omega) hret h
  simp only [uniswapV2PairBlocks.uniswapV2Pair_block_2852_stack] at r
  rw [u256_land_comm (UInt256.ofNat 4294967295), u256_land_comm (UInt256.sub _ _) (UInt256.div _ _)]
    at r
  exact ⟨_, _, r⟩

end Reasoning.Reach

namespace UniswapV2Pair

/-! ## EVM trace and refinement bridge -/

/-- From `getReserves()`'s external body entry (pc 697), the bytecode returns the packed values. -/
theorem uniswapX_getReserves {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨697⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (reserve0Word σ I) ++ UInt256.toByteArray (reserve1Word σ I) ++
        UInt256.toByteArray (blockTimestampLastWord σ I)) := by
  obtain ⟨_, _, h⟩ := hreach
  have r1 := uniswapV2PairBlocks.uniswapV2Pair_block_697 (by rd_stack) h
  simp only [rd_block] at r1
  obtain ⟨_, _, r2⟩ := RD.uniswapGetReservesRoutine r1 (by jump_dest) (by simp)
  have r3 := uniswapV2PairBlocks.uniswapV2Pair_block_705 (by simp) r2
  have hm64 : memLoad (UInt256.ofNat 64) solcFreePtrMem = UInt256.ofNat 128 :=
    solcFreePtrMem_mload64
  rw [hm64, show (UInt256.ofNat 128 + UInt256.ofNat 32).toNat = 160 from rfl,
    show (UInt256.ofNat 64 + UInt256.ofNat 128).toNat = 192 from rfl,
    show (UInt256.ofNat 128).toNat = 128 from rfl,
    show ∀ a b c : UInt256, (UInt256.toByteArray c).write 0 ((UInt256.toByteArray b).write 0
      ((UInt256.toByteArray a).write 0 solcFreePtrMem 128 32) 160 32) 192 32 =
        getReservesReturnMem a b c from fun _ _ _ => rfl,
    show ∀ a b c : UInt256, memLoad (UInt256.ofNat 64) (getReservesReturnMem a b c) =
      UInt256.ofNat 128 from getReservesReturnMem_mload64,
    show (UInt256.ofNat 128).toNat = 128 from rfl,
    show (UInt256.ofNat 96 + UInt256.sub (UInt256.ofNat 128) (UInt256.ofNat 128)).toNat = 96
      from rfl, getReservesReturnMem_read128_96] at r3
  have hA : UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1)) (reserve0Word σ I) = reserve0Word σ I := by
    rw [u256_land_comm]
    exact reserve112Mask_clean_of_lt _ (reserve112Word_lt _)
  have hB : UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1)) (reserve1Word σ I) = reserve1Word σ I := by
    rw [u256_land_comm]
    exact reserve112Mask_clean_of_lt _ (reserve112Word_lt _)
  have hC : UInt256.land (UInt256.ofNat 4294967295) (blockTimestampLastWord σ I) =
      blockTimestampLastWord σ I := by
    rw [u256_land_comm]
    exact reserve32Mask_clean_of_lt _ (reserve32Word_lt _)
  rwa [hA, hB, hC] at r3

/-- `getReserves()` body core, parameterized by dispatcher/decode facts owned by `Correct`. -/
theorem uniswapGetReservesBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some getReservesTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (getReservesTransition.params.map Param.name)
        (transitionSignature getReservesTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨697⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        getReservesTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some  [
            .int (Int.ofNat (reserve0Word σ I).toNat),
            .int (Int.ofNat (reserve1Word σ I).toNat),
            .int (Int.ofNat (blockTimestampLastWord σ I).toNat)])) := by
    simpa [reserve0Word, reserve1Word, blockTimestampLastWord, getReservesSlotWord,
      initState, Stele.EVM.storageLoad, State.lookupAccount] using!
      uniswapGetReservesBodyReturns
        (initState σ (Sat256.ofUInt256 g) A I)
        (by simp only [initState]; exact hwv)
  have henc :
      returnEquiv
        (UInt256.toByteArray (reserve0Word σ I) ++
          UInt256.toByteArray (reserve1Word σ I) ++
          UInt256.toByteArray (blockTimestampLastWord σ I))
        (some [
          .int (Int.ofNat (reserve0Word σ I).toNat),
          .int (Int.ofNat (reserve1Word σ I).toNat),
          .int (Int.ofNat (blockTimestampLastWord σ I).toNat)])
        getReservesTransition.returnType := by
    rw [show getReservesTransition.returnType = [uint112, uint112, uint32] from rfl]
    exact returnEquiv.returned rfl
      (getReservesReturnEncoding (reserve0Word σ I) (reserve1Word σ I)
        (blockTimestampLastWord σ I)
        (by simpa [reserve0Word] using reserve112Word_lt (getReservesSlotWord σ I))
        (by
          simpa [reserve1Word] using
            reserve112Word_lt (UInt256.div (getReservesSlotWord σ I) reserve112Shift))
        (by
          simpa [blockTimestampLastWord] using
            reserve32Word_lt (UInt256.div (getReservesSlotWord σ I) reserve224Shift)))
  exact (uniswapX_getReserves (g := Sat256.ofUInt256 g) hreach)
    |>.reEquivExecution hcode hdispatch hdecode hbody henc

/-- `getReserves()` refinement slice, packaged from selector dispatch through the body core. -/
theorem uniswapGetReservesBody
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x09, 0x02, 0xf1, 0xac]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some getReservesTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x09, 0x02, 0xf1, 0xac]⟩ rfl hsel
  exact uniswapGetReservesBodyCore hcode hwv hdispatch (uniswapDecode_getReserves hsz)
    (uniswapReachGetReservesBody (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
