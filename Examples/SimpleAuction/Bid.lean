import Reasoning.WordArithmetic
import Examples.SimpleAuction.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace SimpleAuction

/-! ## `bid()` local words, storage slots, and small EVM helpers -/


def bidTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.block.time

def bidAuctionEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def bidHighestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨3⟩ ⟨0⟩)

def bidHighestBidderRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def bidHighestBidderWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (bidHighestBidderRawWord σ I) solcAddrMask

def bidHighestBidderKey (σ : AccountMap) (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (bidHighestBidderWord σ I).toNat)

def bidPendingSlot (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  pendingReturnsSlot (bidHighestBidderKey σ I)

def bidPendingReturnsWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (bidPendingSlot σ I) ⟨0⟩)

def bidSenderWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def bidPackedSenderWord (old : UInt256) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor (bidSenderWord I) (UInt256.land (UInt256.lnot solcAddrMask) old)

def bidPendingMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (bidPendingSlot σ I)
    (bidPendingReturnsWord σ I + bidHighestBidWord σ I)

def bidWriteHighestBidderMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨2⟩
    (bidPackedSenderWord (bidHighestBidderRawWord σ I) I)

def bidWriteHighestBidMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨3⟩ I.weiValue

def bidFinalMapNoPending (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  bidWriteHighestBidMap (bidWriteHighestBidderMap σ I) I

def bidFinalMapWithPending (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  bidWriteHighestBidMap (bidWriteHighestBidderMap (bidPendingMap σ I) I) I

def bidPendingBaseMem : ByteArray :=
  (UInt256.toByteArray (⟨4⟩ : UInt256)).write 0 solcFreePtrMem 32 32

def bidPendingHashMem (key : UInt256) : ByteArray :=
  (UInt256.toByteArray key).write 0 bidPendingBaseMem 0 32

def bidPendingKeyMem (key : UInt256) : ByteArray :=
  (UInt256.toByteArray key).write 0 solcFreePtrMem 0 32

theorem bidSenderWord_canonical (I : ExecutionEnv) :
    (bidSenderWord I).toNat < EVM.addressModulus := by
  unfold bidSenderWord
  rw [ulit_toNat' _ (lt_of_lt_of_le I.source.isLt (by decide))]
  exact I.source.isLt

theorem bidPendingSlot_eq (σ : AccountMap) (I : ExecutionEnv) :
    bidPendingSlot σ I = simpleAuctionMappingSlot (bidHighestBidderWord σ I) ⟨4⟩ := by
  unfold bidPendingSlot pendingReturnsSlot simpleAuctionMappingSlot bidHighestBidderKey
  rw [keyValueToWord_address_of_canonical]
  exact solcAddrMask_result_canonical (bidHighestBidderRawWord σ I)

theorem bidPendingBaseMem_size : bidPendingBaseMem.size = 96 := by
  unfold bidPendingBaseMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  norm_num

theorem bidPendingHashMem_size (key : UInt256) : (bidPendingHashMem key).size = 96 := by
  unfold bidPendingHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [bidPendingBaseMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, bidPendingBaseMem_size, toByteArray_size]
  norm_num

theorem bidPendingHashMem_writeSlot (key : UInt256) :
    (UInt256.toByteArray (⟨4⟩ : UInt256)).write 0 (bidPendingKeyMem key) 32 32 =
      bidPendingHashMem key := by
  unfold bidPendingKeyMem bidPendingHashMem bidPendingBaseMem
  rw [write32_eq _ solcFreePtrMem 0 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  have hkeyFull : (UInt256.toByteArray key).extract 0 32 = UInt256.toByteArray key := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray key).size ≤ 32
      rw [toByteArray_size])
  have hslotFull :
      (UInt256.toByteArray (⟨4⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨4⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨4⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hkeyFull, hslotFull]
  have hsolc0 : solcFreePtrMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hsolc0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  have hleft0 :
      (UInt256.toByteArray key ++ solcFreePtrMem.extract 32 96).extract 0 32 =
        UInt256.toByteArray key := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hkeyFull
  rw [hleft0]
  have hleftTail :
      (UInt256.toByteArray key ++ solcFreePtrMem.extract 32 96).extract 64
          (UInt256.toByteArray key ++ solcFreePtrMem.extract 32 96).size =
        solcFreePtrMem.extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, solcFreePtrMem_size]
    rw [extract_extract_BA]
    rfl
  rw [hleftTail]
  have hrightZero :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨4⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hrightZero, ByteArray.empty_append]
  have hrightTail :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨4⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 32
        (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨4⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).size =
      UInt256.toByteArray (⟨4⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, solcFreePtrMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size])
  rw [hrightTail]
  exact ByteArray.append_assoc

theorem bidPendingBaseMem_read32 :
    bidPendingBaseMem.readWithPadding 32 32 = UInt256.toByteArray (⟨4⟩ : UInt256) := by
  unfold bidPendingBaseMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [solcFreePtrMem_size]; omega)]
  rw [show (UInt256.toByteArray (⟨4⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨4⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (⟨4⟩ : UInt256)).data.size ≤ 32
        rw [show (UInt256.toByteArray (⟨4⟩ : UInt256)).data.size =
          (UInt256.toByteArray (⟨4⟩ : UInt256)).size from rfl, toByteArray_size]]

theorem bidPendingHashMem_read0_64 (key : UInt256) :
    (bidPendingHashMem key).readWithPadding 0 64 =
      UInt256.toByteArray key ++ UInt256.toByteArray (⟨4⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' (bidPendingHashMem key) 0 64
    (by norm_num) (by norm_num) (by rw [bidPendingHashMem_size]; omega)]
  unfold bidPendingHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [bidPendingBaseMem_size]; omega)]
  have hempty : bidPendingBaseMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    simp
  rw [hempty, empty_append]
  have hfirst :
      ((UInt256.toByteArray key ++ bidPendingBaseMem.extract 32 bidPendingBaseMem.size).extract
          0 64) =
        UInt256.toByteArray key ++
          (bidPendingBaseMem.extract 32 bidPendingBaseMem.size).extract 0 32 := by
    rw [extract_append_span (UInt256.toByteArray key)
      (bidPendingBaseMem.extract 32 bidPendingBaseMem.size) 0 64
      (by omega) (by rw [toByteArray_size]; omega)]
    rw [show (UInt256.toByteArray key).extract 0 (UInt256.toByteArray key).size =
        UInt256.toByteArray key from by
          apply ByteArray.ext
          rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
          rfl]
    rw [toByteArray_size]
  rw [show (UInt256.toByteArray key).extract 0 32 = UInt256.toByteArray key from by
      apply ByteArray.ext
      rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
      show (UInt256.toByteArray key).data.size ≤ 32
      rw [show (UInt256.toByteArray key).data.size =
        (UInt256.toByteArray key).size from rfl, toByteArray_size]]
  simp only [Nat.zero_add]
  rw [hfirst]
  have htail :
      (bidPendingBaseMem.extract 32 bidPendingBaseMem.size).extract 0 32 =
        UInt256.toByteArray (⟨4⟩ : UInt256) := by
    rw [extract_extract_BA]
    rw [show 32 + 0 = 32 by norm_num]
    rw [show min (32 + 32) bidPendingBaseMem.size = 64 by
      rw [bidPendingBaseMem_size]; norm_num]
    rw [← readWithPadding_eq_extract bidPendingBaseMem 32
      (by rw [bidPendingBaseMem_size]; omega)]
    exact bidPendingBaseMem_read32
  rw [htail]

theorem bidPendingKeccak (σ : AccountMap) (I : ExecutionEnv) :
    UInt256.ofNat
        (fromByteArrayBigEndian
          (KEC ((bidPendingHashMem (bidHighestBidderWord σ I)).readWithPadding 0 64)))
      = bidPendingSlot σ I := by
  rw [bidPendingHashMem_read0_64, bidPendingSlot_eq]
  exact mappingSlot_single (bidHighestBidderWord σ I) ⟨4⟩

theorem bidStorageLocStore_uint256 (evm : EVM.State) (slot val : UInt256) :
    storageLocStore evm (simpleAuctionUint256Loc slot) (.int (Int.ofNat val.toNat)) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot val) := by
  exact storageLocStore_uint256 evm slot val


/-! ## `bid()` EVM traces

The traces chain the generated block summaries (`RuntimeBlocks_00*.lean`).  On the static path
(`perm = false`) the trace is stepped by hand, with the decodes of the disassembly, up to the
first `SSTORE`. -/

open simpleAuctionBlocks in
/-- solc's checked addition routine (pc 956) without overflow: returns `b + a` to `ret`. -/
theorem bidCheckedAddOk {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {a b ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork simpleAuctionBytecode ee g s0 ⟨956⟩ (a :: b :: ret :: R) mem aw rdata acc k C)
    (hfit : a.toNat + b.toNat < UInt256.size)
    (hret : (D_J simpleAuctionBytecode 0).contains ret = true) (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD fork simpleAuctionBytecode ee g s0 ret ((b + a) :: R) mem aw rdata acc k' C' := by
  have r1 := simpleAuction_block_956_taken (by rd_stack)
    (by rw [checkedAddNoOverflowGt a b hfit]; decide) h
  exact ⟨_, _, simpleAuction_block_987 (by rd_stack) hret r1⟩

open simpleAuctionBlocks in
/-- solc's checked addition routine (pc 956) with overflow: `Panic(0x11)` revert. -/
theorem bidCheckedAddOverflow {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {a b ret : UInt256} {R : List UInt256} {mem : ByteArray}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork simpleAuctionBytecode ee g s0 ⟨956⟩ (a :: b :: ret :: R) mem (UInt256.ofNat 3)
      rdata acc k C)
    (hover : UInt256.size ≤ a.toNat + b.toNat) (hov : R.length + 9 ≤ 1024) :
    RDrev fork simpleAuctionBytecode g s0 :=
  simpleAuction_block_968 (by rd_stack) (simpleAuction_block_956_fallthrough (by rd_stack)
    (by rw [checkedAddOverflowGt a b hover]; decide) h)

theorem simpleAuctionBidSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x19, 0x98, 0xae, 0xef]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x19, 0x98, 0xae, 0xef]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem simpleAuctionDispatch_bid {cd : ByteArray}
    (hsel : ((⟨#[0x19, 0x98, 0xae, 0xef]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some bidTransition := by
  refine dispatchMsg_eq_some_of_split
    (pre := []) (post := [withdrawTransition, auctionEndTransition, beneficiaryGetter,
      auctionEndTimeGetter, highestBidderGetter, highestBidGetter]) rfl rfl ?_
      (by rw [selectorOf, simpleAuctionBidSelectorBytes]; exact hsel)
  intro _ ht
  simp at ht

theorem simpleAuctionDecode_bid {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (bidTransition.params.map Param.name)
      (transitionSignature bidTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

open simpleAuctionBlocks in
theorem simpleAuctionX_bidToBody {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨326⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := hreach
  exact ⟨_, _, simpleAuction_block_114 (by rd_stack) r0⟩

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_timeRevert {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidAuctionEndWord σ I).toNat < (bidTimestampWord I).toNat) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bidToBody hreach
  obtain ⟨_, _, r1⟩ := simpleAuction_block_326_fallthrough (by rd_stack)
    (by
      show UInt256.isZero (UInt256.gt (bidTimestampWord I) (bidAuctionEndWord σ I)) = _
      rw [ugt_one htime]; decide) r0
  exact simpleAuction_block_337 (by rd_stack) r1

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_afterTime {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨361⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bidToBody hreach
  exact simpleAuction_block_326_taken (by rd_stack)
    (by
      show UInt256.isZero (UInt256.gt (bidTimestampWord I) (bidAuctionEndWord σ I)) ≠ _
      rw [ugt_zero htime]; decide) r0

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_bidRevert {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : I.weiValue.toNat ≤ (bidHighestBidWord σ I).toNat) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_afterTime hreach htime
  obtain ⟨_, _, r1⟩ := simpleAuction_block_361_fallthrough (by rd_stack)
    (by
      show UInt256.gt I.weiValue (bidHighestBidWord σ I) = _
      rw [ugt_zero hbid]; rfl) r0
  obtain ⟨_, _, r2⟩ := simpleAuction_block_371 (by rd_stack) r1
  exact simpleAuction_block_401 (by rd_stack) r2

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_afterBid {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨410⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_afterTime hreach htime
  exact simpleAuction_block_361_taken (by rd_stack)
    (by
      show UInt256.gt I.weiValue (bidHighestBidWord σ I) ≠ _
      rw [ugt_one hbid]; decide) r0

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_afterNoPending {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat)
    (hzero : bidHighestBidWord σ I = ⟨0⟩) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨468⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_afterBid hreach htime hbid
  exact simpleAuction_block_410_taken (by rd_stack)
    (by
      show UInt256.isZero (bidHighestBidWord σ I) ≠ _
      rw [hzero]; decide) r0

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_pendingToCheckedAdd {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat)
    (hnz : bidHighestBidWord σ I ≠ ⟨0⟩) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨956⟩
      [bidPendingReturnsWord σ I, bidHighestBidWord σ I, ⟨462⟩, ⟨0⟩,
        bidPendingSlot σ I, bidHighestBidWord σ I, ⟨122⟩, simpleAuctionSelWord I]
      (bidPendingHashMem (bidHighestBidderWord σ I)) (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_afterBid hreach htime hbid
  obtain ⟨_, _, r1⟩ := simpleAuction_block_410_fallthrough (by rd_stack)
    (isZero_eq_zero_of_ne hnz) r0
  obtain ⟨_, _, r2⟩ := simpleAuction_block_419 (by rd_stack) r1
  have hmem : (UInt256.ofNat 4).toByteArray.write 0
      ((UInt256.land solcAddrMask (bidHighestBidderRawWord σ I)).toByteArray.write 0
        solcFreePtrMem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32
      = bidPendingHashMem (bidHighestBidderWord σ I) := by
    rw [u256_land_comm]; exact bidPendingHashMem_writeSlot _
  simp only [rd_block, sa_addrMask] at r2
  erw [hmem, show keccakWord ⟨0⟩ (UInt256.ofNat 64)
    (bidPendingHashMem (bidHighestBidderWord σ I)) = bidPendingSlot σ I
    from bidPendingKeccak σ I] at r2
  exact ⟨_, _, r2.saCast rfl rfl (by decide) rfl⟩

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_afterPending {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat)
    (hnz : bidHighestBidWord σ I ≠ ⟨0⟩)
    (hfit :
      (bidPendingReturnsWord σ I).toNat + (bidHighestBidWord σ I).toNat < UInt256.size) :
    (I.perm = true ∧ ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨468⟩
      [⟨122⟩, simpleAuctionSelWord I] (bidPendingHashMem (bidHighestBidderWord σ I))
      (UInt256.ofNat 3) ByteArray.empty (bidPendingMap σ I) k C)
    ∨ (I.perm = false ∧ RDstatic fork simpleAuctionBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_pendingToCheckedAdd hreach htime hbid hnz
  obtain ⟨_, _, r1⟩ := bidCheckedAddOk r0 hfit (by jump_dest) (by simp)
  by_cases hp : I.perm = true
  · obtain ⟨_, _, r2⟩ := simpleAuction_block_462 (by rd_stack) hp r1
    refine Or.inl ⟨hp, _, _, r2.saCast rfl rfl rfl ?_⟩
    rw [u256_add_comm]; rfl
  · have hpf : I.perm = false := by simpa using hp
    refine Or.inr ⟨hpf, ?_⟩
    have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 462) rfl
    have r2 := r1.jumpdest d0.head (by evm_ov)
    have d1 := d0.next 1 rfl
    have r3 := r2.swap1 d1.head (by evm_ov)
    have d2 := d1.next 1 rfl
    have r4 := r3.swap2 d2.head (by evm_ov)
    have d3 := d2.next 1 rfl
    exact r4.sstoreStatic hpf d3.head (by evm_ov)

theorem simpleAuctionX_bid_pendingOverflow {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat)
    (hnz : bidHighestBidWord σ I ≠ ⟨0⟩)
    (hover : UInt256.size ≤
      (bidPendingReturnsWord σ I).toNat + (bidHighestBidWord σ I).toNat) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_pendingToCheckedAdd hreach htime hbid hnz
  exact bidCheckedAddOverflow r0 hover (by simp)

/-- In a static call `bid()` halts at the `highestBidder` write (`SSTORE` at pc 489), stepped with
    the decodes of the disassembly. -/
theorem bidStaticWrite {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {R : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork simpleAuctionBytecode ee g s0 ⟨468⟩ R mem aw rdata acc k C)
    (hpf : ee.perm = false) (hov : R.length + 8 ≤ 1024) :
    RDstatic fork simpleAuctionBytecode g s0 := by
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 468) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 160) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.not d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.caller d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.or d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  exact r17.sstoreStatic hpf d17.head (by evm_ov)

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_successNoPending {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat)
    (hzero : bidHighestBidWord σ I = ⟨0⟩) :
    (I.perm = true ∧ RDret fork simpleAuctionBytecode g (initState σ g A I)
      (bidFinalMapNoPending σ I) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork simpleAuctionBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_bid_afterNoPending hreach htime hbid hzero
  by_cases hp : I.perm = true
  · obtain ⟨_, _, r1⟩ := simpleAuction_block_468 (by rd_stack) hp (by jump_dest) r0
    have r2 := simpleAuction_block_122 (by rd_stack) r1
    simp only [sa_addrMask] at r2
    exact Or.inl ⟨hp, r2⟩
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, bidStaticWrite r0 hpf (by simp)⟩

open simpleAuctionBlocks in
theorem simpleAuctionX_bid_successWithPending {σ A I} {g : Sat256}
    (hperm : I.perm = true)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat)
    (hbid : (bidHighestBidWord σ I).toNat < I.weiValue.toNat)
    (hnz : bidHighestBidWord σ I ≠ ⟨0⟩)
    (hfit :
      (bidPendingReturnsWord σ I).toNat + (bidHighestBidWord σ I).toNat < UInt256.size) :
    RDret fork simpleAuctionBytecode g (initState σ g A I)
      (bidFinalMapWithPending σ I) ByteArray.empty := by
  obtain ⟨_, _, r0⟩ := permSplit_true hperm <|
    simpleAuctionX_bid_afterPending hreach htime hbid hnz hfit
  obtain ⟨_, _, r1⟩ := simpleAuction_block_468 (by rd_stack) hperm (by jump_dest) r0
  have r2 := simpleAuction_block_122 (by rd_stack) r1
  simp only [sa_addrMask] at r2
  exact r2

/-! ## `bid()` Stele-side source execution helpers -/

def bidAfterHighestBidderState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨2⟩
    (setAddressOffset0Word
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩) (bidSenderWord I))

def bidPostStateNoPending (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (bidAfterHighestBidderState evm I)
    (bidAfterHighestBidderState evm I).executionEnv.codeOwner ⟨3⟩ I.weiValue

def bidHighestBidWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩

def bidHighestBidderRawState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩

def bidHighestBidderWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (bidHighestBidderRawState evm) solcAddrMask

def bidHighestBidderKeyState (evm : EVM.State) : KeyValue :=
  .address (AccountAddress.ofNat (bidHighestBidderWordState evm).toNat)

def bidPendingSlotState (evm : EVM.State) : UInt256 :=
  pendingReturnsSlot (bidHighestBidderKeyState evm)

def bidPendingReturnsWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (bidPendingSlotState evm)

def bidAfterPendingState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (bidPendingSlotState evm)
    (bidPendingReturnsWordState evm + bidHighestBidWordState evm)

def bidPostStateWithPending (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  bidPostStateNoPending (bidAfterPendingState evm) I

theorem bidSenderWord_toNat (I : ExecutionEnv) :
    (bidSenderWord I).toNat = I.source.val := by
  unfold bidSenderWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem bidSender_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (bidSenderWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [bidSenderWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem bidPackedSenderWord_eq_setAddress (old : UInt256) (I : ExecutionEnv) :
    bidPackedSenderWord old I = setAddressOffset0Word old (bidSenderWord I) := by
  unfold bidPackedSenderWord setAddressOffset0Word
  rw [u256_land_comm (UInt256.lnot solcAddrMask) old]
  rw [solcAddrMask_clean (bidSenderWord_canonical I)]
  exact u256_lor_comm (bidSenderWord I) (UInt256.land old (UInt256.lnot solcAddrMask))

theorem evalExpr_bid_auctionEndTime (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage auctionEndTimeRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm auctionEndTimeRef =
      .ok { base := "auctionEndTime", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, auctionEndTimeRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "auctionEndTime", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_auctionEndTime)]
  erw [storageLocLoad_uint256]

theorem evalExpr_bid_highestBid (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage highestBidRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm highestBidRef =
      .ok { base := "highestBid", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "highestBid", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_highestBid)]
  erw [storageLocLoad_uint256]

theorem evalExpr_bid_highestBidder (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage highestBidderRef) =
        .ok (.address (AccountAddress.ofNat (bidHighestBidderWordState evm).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm highestBidderRef =
      .ok { base := "highestBidder", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "highestBidder", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_highestBidder)]
  erw [storageLocLoad_address_offset0]
  rfl

theorem evalStorageRef_bid_pending_current (evm : EVM.State) :
    evalStorageRef simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (pendingReturnsRef (.storage highestBidderRef)) =
        .ok { base := "pendingReturns", steps := [.mindex (bidHighestBidderKeyState evm)] } := by
  simp [evalStorageRef, evalStorageRefStep, pendingReturnsRef, evalExpr_bid_highestBidder,
    bidHighestBidderKeyState, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem evalExpr_bid_pendingReturns_current (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage (pendingReturnsRef (.storage highestBidderRef))) =
        .ok (.int (Int.ofNat (bidPendingReturnsWordState evm).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp [pendingReturnsRef])
    (her := evalStorageRef_bid_pending_current evm)
    (hty := by simp [storageTypeAt?, simpleAuctionContract, storageDecls, uint256St,
      storageTypeStep?])
    (hloc := simpleAuctionConfig_storage_pendingReturns (bidHighestBidderKeyState evm))]
  erw [storageLocLoad_uint256]
  rfl

theorem evalExpr_bid_sender (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_bid_callvalue_I (evm : EVM.State) (I : ExecutionEnv)
    (hEnv : evm.executionEnv = I) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.env .callvalue) = .ok (.int (Int.ofNat I.weiValue.toNat)) := by
  subst I
  simp [evalExpr?, envValue, UInt256.toNat, pure]

theorem evalExpr_bid_time_true (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .le now (.storage auctionEndTimeRef)) = .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_bid_auctionEndTime, bind, EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_bid_time_false (evm : EVM.State)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .le now (.storage auctionEndTimeRef)) = .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_bid_auctionEndTime, bind, EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_bid_value_gt_true (evm : EVM.State)
    (hbid :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
        evm.executionEnv.weiValue.toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .gt (.env .callvalue) (.storage highestBidRef)) = .ok (.bool true) := by
  have hgt : Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
      Int.ofNat evm.executionEnv.weiValue.toNat :=
    Int.ofNat_lt.mpr hbid
  simp only [evalExpr?, envValue, evalExpr_bid_highestBid, bind, EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using hbid

theorem evalExpr_bid_value_gt_false (evm : EVM.State)
    (hbid :
      evm.executionEnv.weiValue.toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .gt (.env .callvalue) (.storage highestBidRef)) = .ok (.bool false) := by
  simp only [evalExpr?, envValue, evalExpr_bid_highestBid, bind, EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using hbid

theorem evalExpr_bid_highestBid_ne_true (evm : EVM.State)
    (hnz : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ ≠ ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .ne (.storage highestBidRef) (.intLit 0)) = .ok (.bool true) := by
  rw [evalExpr?]
  simp only [evalExpr_bid_highestBid, evalExpr?, bind, EvalResult.bind, pure]
  have hnat : (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat ≠ 0 := by
    intro h
    apply hnz
    apply u256_inj
    simpa [UInt256.toNat] using h
  change evalBinaryOp? .ne
      (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat))
      (.int 0) = .ok (.bool true)
  rw [evalBinaryOp_ne_int_ok]
  simp [hnat]
  all_goals decide

theorem evalExpr_bid_highestBid_ne_false (evm : EVM.State)
    (hzero : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ = ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .ne (.storage highestBidRef) (.intLit 0)) = .ok (.bool false) := by
  rw [evalExpr?]
  simp only [evalExpr_bid_highestBid, evalExpr?, bind, EvalResult.bind, pure]
  rw [hzero]
  change evalBinaryOp? .ne (.int 0) (.int 0) = .ok (.bool false)
  rw [evalBinaryOp_ne_int_ok]
  rfl
  all_goals decide

theorem bidPendingSum_toNat (evm : EVM.State)
    (hfit :
      (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat < UInt256.size) :
    (bidPendingReturnsWordState evm + bidHighestBidWordState evm).toNat =
      (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat := by
  rw [uadd_toNat, Nat.mod_eq_of_lt hfit]

theorem evalExpr_bid_pending_add_ok (evm : EVM.State)
    (hfit :
      (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat < UInt256.size) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (u256 (.binary .add
        (.storage (pendingReturnsRef (.storage highestBidderRef)))
        (.storage highestBidRef))) =
        .ok (.int
          (Int.ofNat (bidPendingReturnsWordState evm + bidHighestBidWordState evm).toNat)) := by
  have hsumWord := bidPendingSum_toNat evm hfit
  have hsumWordRaw :
      (bidPendingReturnsWordState evm +
          Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat =
        (bidPendingReturnsWordState evm).toNat +
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat := by
    simpa [bidHighestBidWordState] using hsumWord
  have hfitNatRaw :
      (bidPendingReturnsWordState evm).toNat +
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat < 2 ^ 256 := by
    simpa [UInt256.size, bidHighestBidWordState] using hfit
  simp only [u256, evalExpr?, evalExpr_bid_pendingReturns_current, evalExpr_bid_highestBid,
    EvalResult.bind, bind, pure]
  simp only [evalBinaryOp?, uint256Int]
  rw [if_neg]
  · simp only [bidHighestBidWordState]
    have hInt :
        Int.ofNat (bidPendingReturnsWordState evm).toNat +
            Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat =
          Int.ofNat ((bidPendingReturnsWordState evm).toNat +
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat) := by
      norm_num
    rw [hInt, ← hsumWordRaw]
  · simp
    omega

theorem evalExpr_bid_pending_add_revert (evm : EVM.State)
    (hover :
      UInt256.size ≤
        (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (u256 (.binary .add
        (.storage (pendingReturnsRef (.storage highestBidderRef)))
        (.storage highestBidRef))) = .revert := by
  have hge :
      Int.ofNat ((bidPendingReturnsWordState evm).toNat +
          (bidHighestBidWordState evm).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp only [u256, evalExpr?, evalExpr_bid_pendingReturns_current, evalExpr_bid_highestBid,
    EvalResult.bind, bind, pure]
  simp [evalBinaryOp?, uint256Int]
  intro _
  simpa using! hge

theorem bidAssignPending (evm : EVM.State) :
    assignStorageRef? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      .storage (pendingReturnsRef (.storage highestBidderRef))
      (.int (Int.ofNat (bidPendingReturnsWordState evm + bidHighestBidWordState evm).toNat)) =
        .ok ({ contract := simpleAuctionContract, locals := ∅ }, bidAfterPendingState evm) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256St)
      (hbase := by simp [pendingReturnsRef])
      (her := evalStorageRef_bid_pending_current evm)
      (hty := by simp [storageTypeAt?, simpleAuctionContract, storageDecls, uint256St,
        storageTypeStep?])
      (hloc := simpleAuctionConfig_storage_pendingReturns (bidHighestBidderKeyState evm)
       )
  rw [bidStorageLocStore_uint256]
  simp [bidAfterPendingState, bidPendingSlotState]

theorem bidAssignHighestBidder (evm : EVM.State) (I : ExecutionEnv)
    (hEnv : evm.executionEnv = I) :
    assignStorageRef? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      .storage highestBidderRef (.address evm.executionEnv.source) =
        .ok ({ contract := simpleAuctionContract, locals := ∅ },
          bidAfterHighestBidderState evm I) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl) (ty := addrSt)
      (hbase := by simp)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind, pure, bind])
      (hty := by decide)
      (hloc := simpleAuctionConfig_storage_highestBidder)
      (hleaf := Or.inl ⟨_, rfl⟩)
  have hsource : evm.executionEnv.source = AccountAddress.ofNat (bidSenderWord I).toNat := by
    rw [hEnv, bidSender_ofNat]
  rw [hsource]
  erw [storageLocStore_address_offset0 evm ⟨2⟩ (bidSenderWord I)
    (bidSenderWord_canonical I)]
  rfl

theorem bidAssignHighestBid (evm : EVM.State) (I : ExecutionEnv)
    (_hEnv : evm.executionEnv = I) :
    assignStorageRef? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ }
      (bidAfterHighestBidderState evm I) .storage highestBidRef
      (.int (Int.ofNat I.weiValue.toNat)) =
        .ok ({ contract := simpleAuctionContract, locals := ∅ },
          bidPostStateNoPending evm I) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256St)
      (hbase := by simp)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind])
      (hty := by decide)
      (hloc := simpleAuctionConfig_storage_highestBid
       )
  rw [bidStorageLocStore_uint256]
  simp [bidPostStateNoPending]

theorem simpleAuctionBidBodyReverts_time (evm : EVM.State)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold bidTransition
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_bid_time_false evm htime))

theorem simpleAuctionBidBodyReverts_bid (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)
    (hbid :
      evm.executionEnv.weiValue.toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold bidTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_time_true evm htime)) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_bid_value_gt_false evm hbid))

theorem simpleAuctionBidBodyReturnsNoPending (evm : EVM.State) (I : ExecutionEnv)
    (hEnv : evm.executionEnv = I)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)
    (hbid :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
        evm.executionEnv.weiValue.toNat)
    (hzero : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ = ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      (.returned { contract := simpleAuctionContract, locals := ∅ }
        (bidPostStateNoPending evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold bidTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_time_true evm htime)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_value_gt_true evm hbid)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse (evalExpr_bid_highestBid_ne_false evm hzero) ExecBlock.nil) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_bid_sender evm) (bidAssignHighestBidder evm I hEnv)) ?_
  have hAfterEnv : (bidAfterHighestBidderState evm I).executionEnv = I := by
    simp [bidAfterHighestBidderState, storageStore_executionEnv, hEnv]
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [bidAfterHighestBidderState] using hperm))
      (evalExpr_bid_callvalue_I (bidAfterHighestBidderState evm I) I hAfterEnv)
      (bidAssignHighestBid evm I hEnv)) ?_
  exact ExecBlock.nil

/-- Static mode, no previous bid: the body halts at the `highestBidder` write. -/
theorem simpleAuctionBidBodyStaticNoPending (evm : EVM.State) (I : ExecutionEnv)
    (hEnv : evm.executionEnv = I)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)
    (hbid :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
        evm.executionEnv.weiValue.toNat)
    (hzero : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ = ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold bidTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_time_true evm htime)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_value_gt_true evm hbid)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse (evalExpr_bid_highestBid_ne_false evm hzero) ExecBlock.nil) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_bid_sender evm) (bidAssignHighestBidder evm I hEnv) hperm)

theorem simpleAuctionBidBodyReverts_pendingOverflow (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)
    (hbid :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
        evm.executionEnv.weiValue.toNat)
    (hnz : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ ≠ ⟨0⟩)
    (hover :
      UInt256.size ≤
        (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold bidTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_time_true evm htime)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_value_gt_true evm hbid)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.iteTrue (evalExpr_bid_highestBid_ne_true evm hnz)
      (ExecBlock.consRevert
        (ExecStmt.assignExprRevert (evalExpr_bid_pending_add_revert evm hover))))

theorem simpleAuctionBidBodyReturnsWithPending (evm : EVM.State) (I : ExecutionEnv)
    (hEnv : evm.executionEnv = I)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)
    (hbid :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
        evm.executionEnv.weiValue.toNat)
    (hnz : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ ≠ ⟨0⟩)
    (hfit :
      (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      (.returned { contract := simpleAuctionContract, locals := ∅ }
        (bidPostStateWithPending evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold bidTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_time_true evm htime)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_value_gt_true evm hbid)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteTrue (evalExpr_bid_highestBid_ne_true evm hnz)
      (ExecBlock.consNormal
        (ExecStmt.assign
          (hperm := Or.inr hperm)
          (evalExpr_bid_pending_add_ok evm hfit) (bidAssignPending evm))
        ExecBlock.nil)) ?_
  have hPendingEnv : (bidAfterPendingState evm).executionEnv = I := by
    simp [bidAfterPendingState, storageStore_executionEnv, hEnv]
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [bidAfterPendingState] using hperm))
      (evalExpr_bid_sender (bidAfterPendingState evm))
      (bidAssignHighestBidder (bidAfterPendingState evm) I hPendingEnv)) ?_
  have hAfterEnv : (bidAfterHighestBidderState (bidAfterPendingState evm) I).executionEnv = I := by
    simp [bidAfterHighestBidderState, storageStore_executionEnv, hPendingEnv]
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [bidAfterHighestBidderState, bidAfterPendingState] using hperm))
      (evalExpr_bid_callvalue_I (bidAfterHighestBidderState (bidAfterPendingState evm) I) I
        hAfterEnv)
      (bidAssignHighestBid (bidAfterPendingState evm) I hPendingEnv)) ?_
  exact ExecBlock.nil

/-- Static mode, previous bid present: the body halts at the `pendingReturns` write. -/
theorem simpleAuctionBidBodyStaticWithPending (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)
    (hbid :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat <
        evm.executionEnv.weiValue.toNat)
    (hnz : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩ ≠ ⟨0⟩)
    (hfit :
      (bidPendingReturnsWordState evm).toNat + (bidHighestBidWordState evm).toNat < UInt256.size)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ bidTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold bidTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_time_true evm htime)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_bid_value_gt_true evm hbid)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.iteTrue (evalExpr_bid_highestBid_ne_true evm hnz)
      (ExecBlock.consStatic
        (ExecStmt.assignStatic (evalExpr_bid_pending_add_ok evm hfit) (bidAssignPending evm)
          hperm)))

theorem simpleAuctionBidBody {σ A I} {g : UInt256}
    (hcode : I.code = simpleAuctionBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x19, 0x98, 0xae, 0xef]⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨114⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract
      σ g A I := by
  have hsel' : ((⟨#[0x19, 0x98, 0xae, 0xef]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := simpleAuctionBidSelector_size hsel'
  have hd := simpleAuctionDispatch_bid (cd := I.calldata) hsel'
  have hdec := simpleAuctionDecode_bid (I := I) hsz
  let evmS := initState σ (Sat256.ofUInt256 g) A I
  have hAuctionEnd : bidAuctionEndWord σ I = bidAuctionEndWord σ I := rfl
  have hHighestBid : bidHighestBidWord σ I = bidHighestBidWord σ I := rfl
  have hHighestBidderRaw : bidHighestBidderRawWord σ I = bidHighestBidderRawWord σ I := rfl
  by_cases htimeBad : (bidAuctionEndWord σ I).toNat < (bidTimestampWord I).toNat
  · have htimeS' : (bidAuctionEndWord σ I).toNat < (bidTimestampWord I).toNat := by
      simpa [hAuctionEnd] using htimeBad
    have hbody :
        ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evmS ∅
          bidTransition.body .reverted :=
      simpleAuctionBidBodyReverts_time evmS (by
        simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord, Stele.EVM.storageLoad,
          State.lookupAccount] using! htimeS')
    exact (simpleAuctionX_bid_timeRevert (g := Sat256.ofUInt256 g) hreach htimeBad)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  · have htimeLe : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat := by
      omega
    have htimeS' : (bidTimestampWord I).toNat ≤ (bidAuctionEndWord σ I).toNat := by
      simpa [hAuctionEnd] using htimeLe
    by_cases hbidBad : I.weiValue.toNat ≤ (bidHighestBidWord σ I).toNat
    · have hbidS' : I.weiValue.toNat ≤ (bidHighestBidWord σ I).toNat := by
        simpa [hHighestBid] using hbidBad
      have hbody :
          ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evmS ∅
            bidTransition.body .reverted :=
        simpleAuctionBidBodyReverts_bid evmS
          (by
            simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord, Stele.EVM.storageLoad,
              State.lookupAccount] using! htimeS')
          (by
            simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad, State.lookupAccount]
              using! hbidS')
      exact (simpleAuctionX_bid_bidRevert (g := Sat256.ofUInt256 g) hreach htimeLe hbidBad)
        |>.reEquivExecutionRevert hcode hd hdec hbody
    · have hbidLt : (bidHighestBidWord σ I).toNat < I.weiValue.toNat := by
        omega
      by_cases hzero : bidHighestBidWord σ I = ⟨0⟩
      · have hbidS' : (bidHighestBidWord σ I).toNat < I.weiValue.toNat := by
          simpa [hHighestBid] using hbidLt
        have hzeroS' : bidHighestBidWord σ I = ⟨0⟩ := by
          simpa [hHighestBid] using hzero
        by_cases hperm : I.perm = true
        swap
        · have hpf : I.perm = false := by simpa using hperm
          have hbody := simpleAuctionBidBodyStaticNoPending (fork := fork) evmS I (by simp [evmS, initState])
            (by
              simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using! htimeS')
            (by
              simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                State.lookupAccount] using! hbidS')
            (by
              simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                State.lookupAccount] using! hzeroS')
            (by simp only [evmS, initState]; exact hpf)
          exact (permSplit_false hpf (simpleAuctionX_bid_successNoPending
              (g := Sat256.ofUInt256 g) hreach htimeLe hbidLt hzero))
            |>.reEquivStaticHalt hcode hd hdec hbody
        have hbody :
            ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evmS ∅
              bidTransition.body
              (.returned { contract := simpleAuctionContract, locals := ∅ }
                (bidPostStateNoPending evmS I) none) :=
          simpleAuctionBidBodyReturnsNoPending (hperm := hperm) evmS I (by simp [evmS, initState])
            (by
              simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using! htimeS')
            (by
              simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                State.lookupAccount] using! hbidS')
            (by
              simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                State.lookupAccount] using! hzeroS')
        exact (permSplit_true hperm (simpleAuctionX_bid_successNoPending
            (g := Sat256.ofUInt256 g) hreach htimeLe hbidLt hzero))
          |>.reEquivExecutionGen hcode hd hdec hbody
            (by simp [evmS, bidPostStateNoPending, bidAfterHighestBidderState, initState,
                bidFinalMapNoPending, bidWriteHighestBidMap, bidWriteHighestBidderMap,
                bidHighestBidderRawWord, bidPackedSenderWord_eq_setAddress,
                Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
                storageStore_executionEnv, storageStore_accountMap])
            (returnEquiv.fallthrough rfl rfl (by
                simp [bidTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
      · have hnzE : bidHighestBidWord σ I ≠ ⟨0⟩ := hzero
        have hbidS' : (bidHighestBidWord σ I).toNat < I.weiValue.toNat := by
          simpa [hHighestBid] using hbidLt
        have hnzS' : bidHighestBidWord σ I ≠ ⟨0⟩ := by
          intro hz
          apply hnzE
          simpa [hHighestBid] using hz
        have hPendingSlot : bidPendingSlot σ I = bidPendingSlot σ I := rfl
        have hPendingReturns : bidPendingReturnsWord σ I = bidPendingReturnsWord σ I := rfl
        by_cases hfit :
            (bidPendingReturnsWord σ I).toNat +
              (bidHighestBidWord σ I).toNat < UInt256.size
        · have hfitS' :
              (bidPendingReturnsWord σ I).toNat +
                (bidHighestBidWord σ I).toNat < UInt256.size := by
            simpa [← hPendingReturns, ← hHighestBid] using hfit
          have hfitSState :
              (bidPendingReturnsWordState evmS).toNat +
                (bidHighestBidWordState evmS).toNat < UInt256.size := by
            simpa [evmS, initState, bidPendingReturnsWordState, bidHighestBidWordState,
              bidPendingReturnsWord, bidHighestBidWord, Stele.EVM.storageLoad,
              State.lookupAccount] using! hfitS'
          by_cases hperm : I.perm = true
          swap
          · have hpf : I.perm = false := by simpa using hperm
            have hbody := simpleAuctionBidBodyStaticWithPending (fork := fork) evmS
              (by
                simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using! htimeS')
              (by
                simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                  State.lookupAccount] using! hbidS')
              (by
                simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                  State.lookupAccount] using! hnzS')
              hfitSState
              (by simp only [evmS, initState]; exact hpf)
            exact (permSplit_false hpf (simpleAuctionX_bid_afterPending
                (g := Sat256.ofUInt256 g) hreach htimeLe hbidLt hnzE hfit))
              |>.reEquivStaticHalt hcode hd hdec hbody
          have hbody :
              ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evmS ∅
                bidTransition.body
                (.returned { contract := simpleAuctionContract, locals := ∅ }
                  (bidPostStateWithPending evmS I) none) :=
            simpleAuctionBidBodyReturnsWithPending (hperm := hperm) evmS I (by simp [evmS, initState])
              (by
                simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using! htimeS')
              (by
                simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                  State.lookupAccount] using! hbidS')
              (by
                simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                  State.lookupAccount] using! hnzS')
              hfitSState
          exact (simpleAuctionX_bid_successWithPending (g := Sat256.ofUInt256 g) hperm hreach
              htimeLe hbidLt hnzE hfit)
            |>.reEquivExecutionGen hcode hd hdec hbody
              (by simp [evmS, bidPostStateWithPending, bidPostStateNoPending,
                  bidAfterHighestBidderState, bidAfterPendingState, initState,
                  bidFinalMapWithPending, bidWriteHighestBidMap, bidWriteHighestBidderMap,
                  bidPendingMap, bidHighestBidderRawWord, bidPendingReturnsWord,
                  bidPendingSlot, bidHighestBidderKey, bidHighestBidderWord, bidHighestBidWord,
                  bidPendingReturnsWordState, bidPendingSlotState, bidHighestBidWordState,
                  bidHighestBidderKeyState, bidHighestBidderWordState,
                  bidHighestBidderRawState, bidPackedSenderWord_eq_setAddress,
                  Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
                  storageStore_executionEnv, storageStore_accountMap])
              (returnEquiv.fallthrough rfl rfl (by
                simp [bidTransition, encodeReturnValues?, encodeABIValues?,
                  encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
        · have hoverE : UInt256.size ≤
              (bidPendingReturnsWord σ I).toNat +
                (bidHighestBidWord σ I).toNat := by
            omega
          have hoverS' : UInt256.size ≤
              (bidPendingReturnsWord σ I).toNat +
                (bidHighestBidWord σ I).toNat := by
            simpa [← hPendingReturns, ← hHighestBid] using hoverE
          have hoverSState :
              UInt256.size ≤
                (bidPendingReturnsWordState evmS).toNat +
                  (bidHighestBidWordState evmS).toNat := by
            simpa [evmS, initState, bidPendingReturnsWordState, bidHighestBidWordState,
              bidPendingReturnsWord, bidHighestBidWord, Stele.EVM.storageLoad,
              State.lookupAccount] using! hoverS'
          have hbody :
              ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evmS ∅
                bidTransition.body .reverted :=
            simpleAuctionBidBodyReverts_pendingOverflow evmS
              (by
                simpa [evmS, initState, bidAuctionEndWord, bidTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using! htimeS')
              (by
                simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                  State.lookupAccount] using! hbidS')
              (by
                simpa [evmS, initState, bidHighestBidWord, Stele.EVM.storageLoad,
                  State.lookupAccount] using! hnzS')
              hoverSState
          exact (simpleAuctionX_bid_pendingOverflow (g := Sat256.ofUInt256 g) hreach
              htimeLe hbidLt hnzE hoverE)
            |>.reEquivExecutionRevert hcode hd hdec hbody

end SimpleAuction
