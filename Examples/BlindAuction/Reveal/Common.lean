import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Examples.BlindAuction.Reveal.Decode
import Examples.BlindAuction.Bids
import Examples.BlindAuction.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 800000
namespace BlindAuction


abbrev revealScratchTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.block.time

def revealScratchBiddingEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def revealScratchRevealEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def revealScratchBidsLengthSlot (I : ExecutionEnv) : UInt256 :=
  bidsBase (.address I.source)

def revealScratchBidsLengthWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD (revealScratchBidsLengthSlot I) ⟨0⟩)

abbrev revealScratchSenderWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

abbrev revealDecodedStack (I : ExecutionEnv)
    (valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256) : List UInt256 :=
  [secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩,
    blindAuctionSelWord I]

open blindAuctionBlocks in
theorem blindAuctionRevealDecodeArrays1806_to_413
    {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : Nat}
    {sel valuesLen fakesLen secretsLen : UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (rd : RD fork blindAuctionBytecode ee g s0 ⟨1806⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
        UInt256.ofNat ee.calldata.size, ⟨413⟩, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hvaluesGt : UInt256.gt (revealValuesOffsetWord ee) revealMaxU64 = ⟨0⟩)
    (hvaluesStart :
      UInt256.slt ((⟨4⟩ + revealValuesOffsetWord ee) + ⟨31⟩)
        (UInt256.ofNat ee.calldata.size) = ⟨1⟩)
    (hvaluesLen :
      uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ + revealValuesOffsetWord ee).toNat 32)
        = valuesLen)
    (hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩)
    (hvaluesEnd :
      UInt256.gt (((⟨4⟩ + revealValuesOffsetWord ee) + UInt256.shiftLeft valuesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat ee.calldata.size) = ⟨0⟩)
    (hfakesGt : UInt256.gt (revealFakesOffsetWord ee) revealMaxU64 = ⟨0⟩)
    (hfakesStart :
      UInt256.slt ((⟨4⟩ + revealFakesOffsetWord ee) + ⟨31⟩)
        (UInt256.ofNat ee.calldata.size) = ⟨1⟩)
    (hfakesLen :
      uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ + revealFakesOffsetWord ee).toNat 32)
        = fakesLen)
    (hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩)
    (hfakesEnd :
      UInt256.gt (((⟨4⟩ + revealFakesOffsetWord ee) + UInt256.shiftLeft fakesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat ee.calldata.size) = ⟨0⟩)
    (hsecretsGt : UInt256.gt (revealSecretsOffsetWord ee) revealMaxU64 = ⟨0⟩)
    (hsecretsStart :
      UInt256.slt ((⟨4⟩ + revealSecretsOffsetWord ee) + ⟨31⟩)
        (UInt256.ofNat ee.calldata.size) = ⟨1⟩)
    (hsecretsLen :
      uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ + revealSecretsOffsetWord ee).toNat 32)
        = secretsLen)
    (hsecretsLenMax : UInt256.gt secretsLen revealMaxU64 = ⟨0⟩)
    (hsecretsEnd :
      UInt256.gt (((⟨4⟩ + revealSecretsOffsetWord ee) + UInt256.shiftLeft secretsLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat ee.calldata.size) = ⟨0⟩) :
    ∃ k' C', RD fork blindAuctionBytecode ee g s0 ⟨413⟩
      [secretsLen, (⟨4⟩ + revealSecretsOffsetWord ee) + ⟨32⟩,
        fakesLen, (⟨4⟩ + revealFakesOffsetWord ee) + ⟨32⟩,
        valuesLen, (⟨4⟩ + revealValuesOffsetWord ee) + ⟨32⟩, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  obtain ⟨_, _, r1⟩ := blindAuctionRevealDecodeValuesCall1806_to_1713 rd hvaluesGt
  obtain ⟨_, _, r2⟩ := RD.blindAuctionRevealDecodeArray1713 r1 hvaluesStart hvaluesLen
    (by simpa [revealMaxU64] using hvaluesLenMax) hvaluesEnd (by jump_dest) (by simp)
  obtain ⟨_, _, r3⟩ := blindAuctionRevealDecodeFakesCall1840_to_1713 r2 hfakesGt
  obtain ⟨_, _, r4⟩ := RD.blindAuctionRevealDecodeArray1713 r3 hfakesStart hfakesLen
    (by simpa [revealMaxU64] using hfakesLenMax) hfakesEnd (by jump_dest) (by simp)
  obtain ⟨_, _, r5⟩ := blindAuctionRevealDecodeSecretsCall1883_to_1713 r4 hsecretsGt
  obtain ⟨_, _, r6⟩ := RD.blindAuctionRevealDecodeArray1713 r5 hsecretsStart hsecretsLen
    (by simpa [revealMaxU64] using hsecretsLenMax) hsecretsEnd (by jump_dest) (by simp)
  exact ⟨_, _, blindAuction_block_1926 (by rd_stack) (by jump_dest) r6⟩

open blindAuctionBlocks in
theorem blindAuctionRevealDecodeArrays1806_to_887
    {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : Nat}
    {valuesLen fakesLen secretsLen : UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (rd : RD fork blindAuctionBytecode ee g s0 ⟨1806⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
        UInt256.ofNat ee.calldata.size, ⟨413⟩, ⟨276⟩, blindAuctionSelWord ee]
      mem aw rdata acc k C)
    (hvaluesGt : UInt256.gt (revealValuesOffsetWord ee) revealMaxU64 = ⟨0⟩)
    (hvaluesStart :
      UInt256.slt ((⟨4⟩ + revealValuesOffsetWord ee) + ⟨31⟩)
        (UInt256.ofNat ee.calldata.size) = ⟨1⟩)
    (hvaluesLen :
      uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ + revealValuesOffsetWord ee).toNat 32)
        = valuesLen)
    (hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩)
    (hvaluesEnd :
      UInt256.gt (((⟨4⟩ + revealValuesOffsetWord ee) + UInt256.shiftLeft valuesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat ee.calldata.size) = ⟨0⟩)
    (hfakesGt : UInt256.gt (revealFakesOffsetWord ee) revealMaxU64 = ⟨0⟩)
    (hfakesStart :
      UInt256.slt ((⟨4⟩ + revealFakesOffsetWord ee) + ⟨31⟩)
        (UInt256.ofNat ee.calldata.size) = ⟨1⟩)
    (hfakesLen :
      uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ + revealFakesOffsetWord ee).toNat 32)
        = fakesLen)
    (hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩)
    (hfakesEnd :
      UInt256.gt (((⟨4⟩ + revealFakesOffsetWord ee) + UInt256.shiftLeft fakesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat ee.calldata.size) = ⟨0⟩)
    (hsecretsGt : UInt256.gt (revealSecretsOffsetWord ee) revealMaxU64 = ⟨0⟩)
    (hsecretsStart :
      UInt256.slt ((⟨4⟩ + revealSecretsOffsetWord ee) + ⟨31⟩)
        (UInt256.ofNat ee.calldata.size) = ⟨1⟩)
    (hsecretsLen :
      uInt256OfByteArray (ee.calldata.readBytes (⟨4⟩ + revealSecretsOffsetWord ee).toNat 32)
        = secretsLen)
    (hsecretsLenMax : UInt256.gt secretsLen revealMaxU64 = ⟨0⟩)
    (hsecretsEnd :
      UInt256.gt (((⟨4⟩ + revealSecretsOffsetWord ee) + UInt256.shiftLeft secretsLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat ee.calldata.size) = ⟨0⟩) :
    ∃ k' C', RD fork blindAuctionBytecode ee g s0 ⟨887⟩
      (revealDecodedStack ee valuesLen ((⟨4⟩ + revealValuesOffsetWord ee) + ⟨32⟩)
        fakesLen ((⟨4⟩ + revealFakesOffsetWord ee) + ⟨32⟩)
        secretsLen ((⟨4⟩ + revealSecretsOffsetWord ee) + ⟨32⟩))
      mem aw rdata acc k' C' := by
  obtain ⟨_, _, rd413⟩ :=
    blindAuctionRevealDecodeArrays1806_to_413 rd hvaluesGt hvaluesStart hvaluesLen
      hvaluesLenMax hvaluesEnd hfakesGt hfakesStart hfakesLen hfakesLenMax hfakesEnd
      hsecretsGt hsecretsStart hsecretsLen hsecretsLenMax hsecretsEnd
  exact ⟨_, _, blindAuction_block_413 (by rd_stack) rd413⟩

def revealScratchBidsSourceMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (UInt256.ofNat I.source.val)).write 0 solcFreePtrMem 0 32

def revealScratchBidsHashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨4⟩ : UInt256)).write 0 (revealScratchBidsSourceMem I) 32 32

theorem revealScratchBidsSourceMem_size (I : ExecutionEnv) :
    (revealScratchBidsSourceMem I).size = 96 := by
  unfold revealScratchBidsSourceMem
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  norm_num

theorem revealScratchBidsSourceMem_read0 (I : ExecutionEnv) :
    (revealScratchBidsSourceMem I).readWithPadding 0 32 =
      UInt256.toByteArray (UInt256.ofNat I.source.val) := by
  unfold revealScratchBidsSourceMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    show (UInt256.toByteArray (UInt256.ofNat I.source.val)).extract 0 32 =
      UInt256.toByteArray (UInt256.ofNat I.source.val) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (UInt256.ofNat I.source.val)).size ≤ 32
          rw [toByteArray_size])]

theorem revealScratchBidsHashMem_size (I : ExecutionEnv) :
    (revealScratchBidsHashMem I).size = 96 := by
  unfold revealScratchBidsHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [revealScratchBidsSourceMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, revealScratchBidsSourceMem_size,
    toByteArray_size]
  norm_num

theorem revealScratchBidsHashMem_read64 (I : ExecutionEnv) :
    (revealScratchBidsHashMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold revealScratchBidsHashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [revealScratchBidsSourceMem_size]; norm_num) (by omega)
      (by rw [revealScratchBidsSourceMem_size])]
  unfold revealScratchBidsSourceMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; norm_num) (by omega)
      (by rw [solcFreePtrMem_size])]
  exact solcFreePtrMem_read64

theorem revealScratchBidsHashMem_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (revealScratchBidsHashMem I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((revealScratchBidsHashMem I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [revealScratchBidsHashMem_size]; decide)
    (revealScratchBidsHashMem_read64 I)

theorem revealScratchBidsHashMem_read0_64 (I : ExecutionEnv) :
    (revealScratchBidsHashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (UInt256.ofNat I.source.val) ++
        UInt256.toByteArray (⟨4⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
    (by rw [revealScratchBidsHashMem_size]; omega)]
  rw [show 0 + 64 = 64 by norm_num]
  unfold revealScratchBidsHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [revealScratchBidsSourceMem_size]; omega)]
  have hsource :
      (revealScratchBidsSourceMem I).extract 0 32 =
        UInt256.toByteArray (UInt256.ofNat I.source.val) := by
    rw [← readWithPadding_eq_extract (revealScratchBidsSourceMem I) 0
      (by rw [revealScratchBidsSourceMem_size]; omega)]
    exact revealScratchBidsSourceMem_read0 I
  have hslot :
      (UInt256.toByteArray (⟨4⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨4⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨4⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hsource, hslot]
  rw [extract_append_left
      (UInt256.toByteArray (UInt256.ofNat I.source.val) ++
        UInt256.toByteArray (⟨4⟩ : UInt256))
      ((revealScratchBidsSourceMem I).extract (32 + 32) (revealScratchBidsSourceMem I).size)
      0 64 (by rw [ByteArray.size_append, toByteArray_size, toByteArray_size])]
  rw [extract_append_span (UInt256.toByteArray (UInt256.ofNat I.source.val))
      (UInt256.toByteArray (⟨4⟩ : UInt256)) 0 64
      (by rw [toByteArray_size]; omega)
      (by rw [toByteArray_size]; omega)]
  rw [show (UInt256.toByteArray (UInt256.ofNat I.source.val)).extract 0
      (UInt256.toByteArray (UInt256.ofNat I.source.val)).size =
        UInt256.toByteArray (UInt256.ofNat I.source.val) by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      show (UInt256.toByteArray (UInt256.ofNat I.source.val)).data.size ≤
        (UInt256.toByteArray (UInt256.ofNat I.source.val)).size
      rfl)]
  rw [show 64 - (UInt256.toByteArray (UInt256.ofNat I.source.val)).size = 32 by
    rw [toByteArray_size]]
  rw [hslot]

theorem revealScratchBidsMappingBaseKeccak (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
      revealScratchBidsLengthSlot I := by
  rw [revealScratchBidsHashMem_read0_64]
  unfold revealScratchBidsLengthSlot bidsBase blindAuctionMappingSlot
  rw [keyValueToWord_address]
  exact keccakSlot_eq _

/-- The `bids[msg.sender].length` load of pc 963 (key `msg.sender` at 0, slot 4 at 32 over the
    free pointer memory). -/
theorem revealBidsLength_eq (σ : AccountMap) (I : ExecutionEnv) :
    (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD
      (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0
        ((UInt256.ofNat I.source.val).toByteArray.write 0 solcFreePtrMem (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) = revealScratchBidsLengthWord σ I := by
  have hk : keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0
      ((UInt256.ofNat I.source.val).toByteArray.write 0 solcFreePtrMem (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32) = revealScratchBidsLengthSlot I :=
    revealScratchBidsMappingBaseKeccak I
  rw [hk]; rfl

theorem revealBidsHashMem_memLoad64 (I : ExecutionEnv) :
    memLoad (UInt256.ofNat 64) (revealScratchBidsHashMem I) = ⟨128⟩ :=
  revealScratchBidsHashMem_mload64 I

theorem ba_decode1349 : decode blindAuctionBytecode (UInt256.ofNat 1349) = some (.CALL, .none) :=
  ((Examples.BlindAuction.Bytecode.decodes_code (t := 1331) rfl).drop 17 1349 rfl).head

open blindAuctionBlocks in
theorem blindAuctionRevealX_from887_tooEarly {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨887⟩
      (revealDecodedStack I valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime :
      (revealScratchTimestampWord I).toNat ≤
        (revealScratchBiddingEndWord σ I).toNat) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_887_fallthrough (by rd_stack)
    (by exact ugt_zero htime) rd
  exact blindAuction_block_600 (by rd_stack) (blindAuction_block_898 (by rd_stack) r1)

open blindAuctionBlocks in
theorem blindAuctionRevealX_from887_tooLate {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨887⟩
      (revealDecodedStack I valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (htime :
      (revealScratchRevealEndWord σ I).toNat ≤
        (revealScratchTimestampWord I).toNat) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_887_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ugt_one hafter)) rd
  obtain ⟨_, _, r2⟩ := blindAuction_block_925_fallthrough (by rd_stack)
    (by exact ult_zero htime) r1
  exact blindAuction_block_600 (by rd_stack) (blindAuction_block_936 (by rd_stack) r2)

open blindAuctionBlocks in
theorem blindAuctionRevealX_from887_afterTimeGuards {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨887⟩
      (revealDecodedStack I valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd,
        ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_887_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ugt_one hafter)) rd
  obtain ⟨_, _, r2⟩ := blindAuction_block_925_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ult_one hbefore)) r1
  exact ⟨_, _, r2⟩

open blindAuctionBlocks in
theorem blindAuctionRevealX_from887_valuesLengthMismatch {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨887⟩
      (revealDecodedStack I valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat)
    (hvaluesNe : revealScratchBidsLengthWord σ I ≠ valuesLen)
    (_hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, r0⟩ :=
    blindAuctionRevealX_from887_afterTimeGuards (σ := σ) (I := I)
      (g := g) (s0 := s0) rd hafter hbefore
  obtain ⟨_, _, r1⟩ := blindAuction_block_963_fallthrough (by rd_stack)
    (by rw [revealBidsLength_eq]; exact u256_eq_of_ne hvaluesNe) r0
  exact blindAuction_block_986 (by rd_stack) r1

open blindAuctionBlocks in
theorem blindAuctionRevealX_from887_fakesLengthMismatch {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨887⟩
      (revealDecodedStack I valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLen)
    (hfakesNe : revealScratchBidsLengthWord σ I ≠ fakesLen)
    (_hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, r0⟩ :=
    blindAuctionRevealX_from887_afterTimeGuards (σ := σ) (I := I)
      (g := g) (s0 := s0) rd hafter hbefore
  obtain ⟨_, _, r1⟩ := blindAuction_block_963_taken (by rd_stack)
    (by rw [revealBidsLength_eq, hvaluesEq]; exact ba_ne_zero_of_eq_one (u256_eq_refl _)) r0
  simp only [rd_block, revealBidsLength_eq] at r1
  exact blindAuction_block_997 (by rd_stack) (blindAuction_block_989_fallthrough (by rd_stack)
    (u256_eq_of_ne hfakesNe) r1)

open blindAuctionBlocks in
theorem blindAuctionRevealX_from887_secretsLengthMismatch {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨887⟩
      (revealDecodedStack I valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLen)
    (hfakesEq : revealScratchBidsLengthWord σ I = fakesLen)
    (hsecretsNe : revealScratchBidsLengthWord σ I ≠ secretsLen)
    (_hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, r0⟩ :=
    blindAuctionRevealX_from887_afterTimeGuards (σ := σ) (I := I)
      (g := g) (s0 := s0) rd hafter hbefore
  obtain ⟨_, _, r1⟩ := blindAuction_block_963_taken (by rd_stack)
    (by rw [revealBidsLength_eq, hvaluesEq]; exact ba_ne_zero_of_eq_one (u256_eq_refl _)) r0
  simp only [rd_block, revealBidsLength_eq] at r1
  have r2 := blindAuction_block_989_taken (by rd_stack)
    (by rw [hfakesEq]; exact ba_ne_zero_of_eq_one (u256_eq_refl _)) r1
  exact blindAuction_block_1008 (by rd_stack) (blindAuction_block_1000_fallthrough (by rd_stack)
    (u256_eq_of_ne hsecretsNe) r2)

theorem blindAuctionRevealDecodeArrays1806_valuesLengthMismatch_reverts
    {σ : AccountMap} {I : ExecutionEnv}
    {g : Sat256}
    {s0 : State} {k C : Nat}
    {valuesLen fakesLen secretsLen : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1806⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
        UInt256.ofNat I.calldata.size, ⟨413⟩, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hvaluesGt : UInt256.gt (revealValuesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hvaluesStart :
      UInt256.slt ((⟨4⟩ + revealValuesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hvaluesLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealValuesOffsetWord I).toNat 32)
        = valuesLen)
    (hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩)
    (hvaluesEnd :
      UInt256.gt (((⟨4⟩ + revealValuesOffsetWord I) + UInt256.shiftLeft valuesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hfakesGt : UInt256.gt (revealFakesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hfakesStart :
      UInt256.slt ((⟨4⟩ + revealFakesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hfakesLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealFakesOffsetWord I).toNat 32)
        = fakesLen)
    (hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩)
    (hfakesEnd :
      UInt256.gt (((⟨4⟩ + revealFakesOffsetWord I) + UInt256.shiftLeft fakesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hsecretsGt : UInt256.gt (revealSecretsOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hsecretsStart :
      UInt256.slt ((⟨4⟩ + revealSecretsOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hsecretsLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealSecretsOffsetWord I).toNat 32)
        = secretsLen)
    (hsecretsLenMax : UInt256.gt secretsLen revealMaxU64 = ⟨0⟩)
    (hsecretsEnd :
      UInt256.gt (((⟨4⟩ + revealSecretsOffsetWord I) + UInt256.shiftLeft secretsLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat)
    (hvaluesNe : revealScratchBidsLengthWord σ I ≠ valuesLen)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, rd887⟩ :=
    blindAuctionRevealDecodeArrays1806_to_887 (ee := I) rd hvaluesGt hvaluesStart
      hvaluesLen hvaluesLenMax hvaluesEnd hfakesGt hfakesStart hfakesLen hfakesLenMax
      hfakesEnd hsecretsGt hsecretsStart hsecretsLen hsecretsLenMax hsecretsEnd
  exact blindAuctionRevealX_from887_valuesLengthMismatch (σ := σ) (I := I)
    (g := g) (s0 := s0) rd887 hafter hbefore hvaluesNe hbidsHash

theorem blindAuctionRevealDecodeArrays1806_fakesLengthMismatch_reverts
    {σ : AccountMap} {I : ExecutionEnv}
    {g : Sat256}
    {s0 : State} {k C : Nat}
    {valuesLen fakesLen secretsLen : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1806⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
        UInt256.ofNat I.calldata.size, ⟨413⟩, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hvaluesGt : UInt256.gt (revealValuesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hvaluesStart :
      UInt256.slt ((⟨4⟩ + revealValuesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hvaluesLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealValuesOffsetWord I).toNat 32)
        = valuesLen)
    (hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩)
    (hvaluesEnd :
      UInt256.gt (((⟨4⟩ + revealValuesOffsetWord I) + UInt256.shiftLeft valuesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hfakesGt : UInt256.gt (revealFakesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hfakesStart :
      UInt256.slt ((⟨4⟩ + revealFakesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hfakesLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealFakesOffsetWord I).toNat 32)
        = fakesLen)
    (hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩)
    (hfakesEnd :
      UInt256.gt (((⟨4⟩ + revealFakesOffsetWord I) + UInt256.shiftLeft fakesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hsecretsGt : UInt256.gt (revealSecretsOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hsecretsStart :
      UInt256.slt ((⟨4⟩ + revealSecretsOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hsecretsLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealSecretsOffsetWord I).toNat 32)
        = secretsLen)
    (hsecretsLenMax : UInt256.gt secretsLen revealMaxU64 = ⟨0⟩)
    (hsecretsEnd :
      UInt256.gt (((⟨4⟩ + revealSecretsOffsetWord I) + UInt256.shiftLeft secretsLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLen)
    (hfakesNe : revealScratchBidsLengthWord σ I ≠ fakesLen)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, rd887⟩ :=
    blindAuctionRevealDecodeArrays1806_to_887 (ee := I) rd hvaluesGt hvaluesStart
      hvaluesLen hvaluesLenMax hvaluesEnd hfakesGt hfakesStart hfakesLen hfakesLenMax
      hfakesEnd hsecretsGt hsecretsStart hsecretsLen hsecretsLenMax hsecretsEnd
  exact blindAuctionRevealX_from887_fakesLengthMismatch (σ := σ) (I := I)
    (g := g) (s0 := s0) rd887 hafter hbefore hvaluesEq hfakesNe hbidsHash

theorem blindAuctionRevealDecodeArrays1806_secretsLengthMismatch_reverts
    {σ : AccountMap} {I : ExecutionEnv}
    {g : Sat256}
    {s0 : State} {k C : Nat}
    {valuesLen fakesLen secretsLen : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1806⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
        UInt256.ofNat I.calldata.size, ⟨413⟩, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hvaluesGt : UInt256.gt (revealValuesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hvaluesStart :
      UInt256.slt ((⟨4⟩ + revealValuesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hvaluesLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealValuesOffsetWord I).toNat 32)
        = valuesLen)
    (hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩)
    (hvaluesEnd :
      UInt256.gt (((⟨4⟩ + revealValuesOffsetWord I) + UInt256.shiftLeft valuesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hfakesGt : UInt256.gt (revealFakesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hfakesStart :
      UInt256.slt ((⟨4⟩ + revealFakesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hfakesLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealFakesOffsetWord I).toNat 32)
        = fakesLen)
    (hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩)
    (hfakesEnd :
      UInt256.gt (((⟨4⟩ + revealFakesOffsetWord I) + UInt256.shiftLeft fakesLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hsecretsGt : UInt256.gt (revealSecretsOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hsecretsStart :
      UInt256.slt ((⟨4⟩ + revealSecretsOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hsecretsLen :
      uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + revealSecretsOffsetWord I).toNat 32)
        = secretsLen)
    (hsecretsLenMax : UInt256.gt secretsLen revealMaxU64 = ⟨0⟩)
    (hsecretsEnd :
      UInt256.gt (((⟨4⟩ + revealSecretsOffsetWord I) + UInt256.shiftLeft secretsLen ⟨5⟩)
        + ⟨32⟩) (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat < (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat < (revealScratchRevealEndWord σ I).toNat)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLen)
    (hfakesEq : revealScratchBidsLengthWord σ I = fakesLen)
    (hsecretsNe : revealScratchBidsLengthWord σ I ≠ secretsLen)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    RDrev fork blindAuctionBytecode g s0 := by
  obtain ⟨_, _, rd887⟩ :=
    blindAuctionRevealDecodeArrays1806_to_887 (ee := I) rd hvaluesGt hvaluesStart
      hvaluesLen hvaluesLenMax hvaluesEnd hfakesGt hfakesStart hfakesLen hfakesLenMax
      hfakesEnd hsecretsGt hsecretsStart hsecretsLen hsecretsLenMax hsecretsEnd
  exact blindAuctionRevealX_from887_secretsLengthMismatch (σ := σ) (I := I)
    (g := g) (s0 := s0) rd887 hafter hbefore hvaluesEq hfakesEq hsecretsNe hbidsHash

open blindAuctionBlocks in
theorem blindAuctionRevealX_from963_lengthsOk_toLoopInit {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd,
        ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLen)
    (hfakesEq : revealScratchBidsLengthWord σ I = fakesLen)
    (hsecretsEq : revealScratchBidsLengthWord σ I = secretsLen)
    (_hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      [⟨0⟩, ⟨0⟩, revealScratchBidsLengthWord σ I,
        revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd,
        ⟨276⟩, blindAuctionSelWord I]
      (revealScratchBidsHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_963_taken (by rd_stack)
    (by rw [revealBidsLength_eq, hvaluesEq]; exact ba_ne_zero_of_eq_one (u256_eq_refl _)) rd
  simp only [rd_block, revealBidsLength_eq] at r1
  have r2 := blindAuction_block_989_taken (by rd_stack)
    (by rw [hfakesEq]; exact ba_ne_zero_of_eq_one (u256_eq_refl _)) r1
  have r3 := blindAuction_block_1000_taken (by rd_stack)
    (by rw [hsecretsEq]; exact ba_ne_zero_of_eq_one (u256_eq_refl _)) r2
  have r4 := blindAuction_block_1011 (by rd_stack) r3
  exact ⟨_, _, r4.baCast rfl rfl (by decide) rfl⟩

open blindAuctionBlocks in
theorem blindAuctionRevealX_from963_lengthsOk_zero_toCall {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesLen valuesEnd fakesLen fakesEnd secretsLen secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd,
        ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hbidsZero : revealScratchBidsLengthWord σ I = ⟨0⟩)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLen)
    (hfakesEq : revealScratchBidsLengthWord σ I = fakesLen)
    (hsecretsEq : revealScratchBidsLengthWord σ I = secretsLen)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    ∃ gasArg k' C', RD fork blindAuctionBytecode I g s0 ⟨1349⟩
      [gasArg, revealScratchSenderWord I, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, revealScratchSenderWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩,
        revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, blindAuctionSelWord I]
      (revealScratchBidsHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ :=
    blindAuctionRevealX_from963_lengthsOk_toLoopInit (σ := σ) (I := I)
      (g := g) (s0 := s0) rd hvaluesEq hfakesEq hsecretsEq hbidsHash
  have r2 := blindAuction_block_1014_taken (by rd_stack) (by rw [hbidsZero]; decide) r1
  have r3 := blindAuction_block_1331 (by rd_stack) r2
  simp only [rd_block, revealBidsHashMem_memLoad64, hbidsZero] at r3
  exact ⟨_, _, _, r3.baCast rfl rfl (by decide) rfl⟩

open blindAuctionBlocks in
theorem blindAuctionRevealX_loopCond_taken {I} {g : Sat256} {s0 : State}
    {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen
      valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      [i, refund, len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen, fakesEnd,
        valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hbound : i.toNat < len.toNat) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1023⟩
      [i, refund, len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen, fakesEnd,
        valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  exact ⟨_, _, blindAuction_block_1014_fallthrough (by rd_stack)
    (by rw [ult_one hbound]; decide) rd⟩

theorem blindAuctionRevealX_from963_empty_toCall {σ I} {g : Sat256}
    {s0 : State} {k C : ℕ} {valuesEnd fakesEnd secretsEnd : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩,
        blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hbidsZero : revealScratchBidsLengthWord σ I = ⟨0⟩)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    ∃ gasArg k' C', RD fork blindAuctionBytecode I g s0 ⟨1349⟩
      [gasArg, revealScratchSenderWord I, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, revealScratchSenderWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩,
        revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I, ⟨0⟩,
        secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩, blindAuctionSelWord I]
      (revealScratchBidsHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  exact blindAuctionRevealX_from963_lengthsOk_zero_toCall rd hbidsZero hbidsZero hbidsZero
    hbidsZero hbidsHash

theorem blindAuctionRevealX_from963_empty_callMade {σ A I} {g : Sat256}
    {k C : ℕ} {valuesEnd fakesEnd secretsEnd : UInt256}
    (hdepth : I.depth.val < 1024)
    (rd : RD fork blindAuctionBytecode I g (initState σ g A I) ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩,
        blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hbidsZero : revealScratchBidsLengthWord σ I = ⟨0⟩)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
          (AccountAddress.ofUInt256 (revealScratchSenderWord I))
          (toExecute fork σ (AccountAddress.ofUInt256 (revealScratchSenderWord I)))
          callGas ⟨0⟩ ⟨0⟩
          ByteArray.empty (I.depth + 1) I.block I.tx I.perm)
      ∧ o.size < UInt256.size
      ∧ RD fork blindAuctionBytecode I g (initState σ g A I) ⟨1350⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩, ⟨0⟩, revealScratchSenderWord I,
            ⟨0⟩, ⟨0⟩, ⟨0⟩, revealScratchRevealEndWord σ I,
            revealScratchBiddingEndWord σ I, ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩,
            valuesEnd, ⟨276⟩, blindAuctionSelWord I]
          (revealScratchBidsHashMem I) (UInt256.ofNat 3) o σ' k' C' := by
  obtain ⟨gasArg, _, _, rd1349⟩ :=
    blindAuctionRevealX_from963_empty_toCall (σ := σ) (I := I) (g := g)
      (s0 := initState σ g A I) rd hbidsZero hbidsHash
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd1350₀, hoSize⟩ :=
    rd1349.callEmptyInOut ba_decode1349 hdepth (by evm_ov)
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  exact ⟨σ', z, o, A_in, callGas, k', C', hΘ, hoSize,
    by simpa [revealScratchSenderWord, haw] using! rd1350₀⟩

theorem blindAuctionRevealX_from963_empty_callDepth {σ A I} {g : Sat256}
    {k C : ℕ} {valuesEnd fakesEnd secretsEnd : UInt256}
    (hdepth : I.depth = 1024)
    (rd : RD fork blindAuctionBytecode I g (initState σ g A I) ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
        ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩,
        blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hbidsZero : revealScratchBidsLengthWord σ I = ⟨0⟩)
    (hbidsHash :
      UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((revealScratchBidsHashMem I).readWithPadding 0 64))) =
          revealScratchBidsLengthSlot I) :
    ∃ k' C', RD fork blindAuctionBytecode I g (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, revealScratchSenderWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩,
        revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I, ⟨0⟩,
        secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩, blindAuctionSelWord I]
      (revealScratchBidsHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨gasArg, _, _, rd1349⟩ :=
    blindAuctionRevealX_from963_empty_toCall (σ := σ) (I := I) (g := g)
      (s0 := initState σ g A I) rd hbidsZero hbidsHash
  obtain ⟨k', C', rd1350₀⟩ :=
    rd1349.callDepthLimitEmptyInOut ba_decode1349 hdepth (by evm_ov)
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  exact ⟨k', C', by simpa [revealScratchSenderWord, haw] using! rd1350₀⟩

open blindAuctionBlocks in
theorem blindAuctionRevealX_postCallEmpty_toRequire {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {k C : ℕ}
    {z senderWord revealEnd biddingEnd valuesEnd fakesEnd secretsEnd : UInt256}
    {sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1350⟩
      [z, ⟨128⟩, ⟨0⟩, senderWord, ⟨0⟩, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd,
        ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩, sel]
      mem aw ByteArray.empty acc k C) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1405⟩
      [z, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd, ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd,
        ⟨0⟩, valuesEnd, ⟨276⟩, sel]
      mem aw ByteArray.empty acc k' C' := by
  exact ⟨_, _, blindAuction_seg_1400_1405 (by rd_stack) (blindAuction_block_1395 (by rd_stack)
    (blindAuction_block_1350_taken (by rd_stack) (by decide) rd))⟩

open blindAuctionBlocks in
theorem blindAuctionRevealX_postCallNonempty_toRequire {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {k C : ℕ} {z senderWord revealEnd biddingEnd valuesEnd fakesEnd secretsEnd sel : UInt256}
    {o : ByteArray}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1350⟩
      [z, ⟨128⟩, ⟨0⟩, senderWord, ⟨0⟩, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd,
        ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩, sel]
      (revealScratchBidsHashMem I) (UInt256.ofNat 3) o acc k C)
    (ho0 : o.size ≠ 0) (hosz : o.size < UInt256.size) :
    ∃ mem' aw' k' C', RD fork blindAuctionBytecode I g s0 ⟨1405⟩
      [z, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd, ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd,
        ⟨0⟩, valuesEnd, ⟨276⟩, sel]
      mem' aw' o acc k' C' := by
  have hsz : (UInt256.ofNat o.size).toNat = o.size := UInt256.toNat_ofNat_of_lt hosz
  have hne : UInt256.ofNat o.size ≠ ⟨0⟩ := by
    intro h
    have hnat : (UInt256.ofNat o.size).toNat = 0 := by rw [h]; rfl
    exact ho0 (by rwa [hsz] at hnat)
  have r1 := blindAuction_block_1363 (by rd_stack)
    (by rw [hsz]; exact Nat.le_of_eq (Nat.zero_add _))
    (blindAuction_block_1350_fallthrough (by rd_stack) (u256_eq_of_ne hne) rd)
  exact ⟨_, _, _, _, blindAuction_seg_1400_1405 (by rd_stack) r1⟩

open blindAuctionBlocks in
theorem blindAuctionRevealX_postCallRequire_success_stop {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {revealEnd biddingEnd valuesEnd fakesEnd secretsEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1405⟩
      [⟨1⟩, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd, ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd,
        ⟨0⟩, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C) :
    RDret fork blindAuctionBytecode g s0 acc ByteArray.empty := by
  exact blindAuction_block_276 (by rd_stack) (blindAuction_block_1413 (by rd_stack)
    (by jump_dest) (blindAuction_seg_1405_1410_taken (by rd_stack) (by decide) rd))

open blindAuctionBlocks in
theorem blindAuctionRevealX_postCallRequire_failure_revert {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {mem rdata : ByteArray} {aw : UInt256} {k C : ℕ}
    {revealEnd biddingEnd valuesEnd fakesEnd secretsEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1405⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd, ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd,
        ⟨0⟩, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C) :
    RDrev fork blindAuctionBytecode g s0 := by
  exact blindAuction_block_1410 (by rd_stack)
    (blindAuction_seg_1405_1410_fallthrough (by rd_stack) rfl rd)

theorem blindAuctionRevealX_postCallEmpty_success_stop {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {k C : ℕ}
    {senderWord revealEnd biddingEnd valuesEnd fakesEnd secretsEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1350⟩
        [⟨1⟩, ⟨128⟩, ⟨0⟩, senderWord, ⟨0⟩, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd,
          ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩, sel]
        mem aw ByteArray.empty acc k C) :
      RDret fork blindAuctionBytecode g s0 acc ByteArray.empty := by
    obtain ⟨_, _, rd1405⟩ := blindAuctionRevealX_postCallEmpty_toRequire rd
    exact blindAuctionRevealX_postCallRequire_success_stop rd1405

theorem blindAuctionRevealX_postCallEmpty_failure_revert {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {k C : ℕ}
    {senderWord revealEnd biddingEnd valuesEnd fakesEnd secretsEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1350⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, senderWord, ⟨0⟩, ⟨0⟩, ⟨0⟩, revealEnd, biddingEnd,
          ⟨0⟩, secretsEnd, ⟨0⟩, fakesEnd, ⟨0⟩, valuesEnd, ⟨276⟩, sel]
        mem aw ByteArray.empty acc k C) :
      RDrev fork blindAuctionBytecode g s0 := by
    obtain ⟨_, _, rd1405⟩ := blindAuctionRevealX_postCallEmpty_toRequire rd
    exact blindAuctionRevealX_postCallRequire_failure_revert rd1405

theorem blindAuctionRevealBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      revealTransition.body .reverted := by
  dsimp [revealTransition]
  exact bodyReverts_nonPayable h

theorem blindAuctionRevealCallvalueRequire_ok {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecStmt fork blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.require (.binary .eq (.env .callvalue) (.intLit 0)))
      (.ok { contract := blindAuctionContract, locals := locals } evm) := by
  exact ExecStmt.requireTrue (evalCallvalueEq_true h)

theorem blindAuctionRevealBody_of_zero_tail {evm : EVM.State} {locals : Store} {result}
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (htail : ExecFuncBody fork blindAuctionConfig
      { contract := blindAuctionContract, locals := locals } evm
      (List.drop 1 revealTransition.body) result) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      revealTransition.body result := by
  dsimp [ExecTransitionBody, revealTransition] at htail ⊢
  have hreq := blindAuctionRevealCallvalueRequire_ok (fork := fork) (locals := locals) h
  cases htail with
  | execBlockOK hblk => exact ExecFuncBody.execBlockOK (ExecBlock.consNormal hreq hblk)
  | execBlockRet hblk => exact ExecFuncBody.execBlockRet (ExecBlock.consNormal hreq hblk)
  | execBlockRevert hblk => exact ExecFuncBody.execBlockRevert (ExecBlock.consNormal hreq hblk)
  | execBlockBreak hblk => exact ExecFuncBody.execBlockBreak (ExecBlock.consNormal hreq hblk)
  | execBlockContinue hblk => exact ExecFuncBody.execBlockContinue (ExecBlock.consNormal hreq hblk)
  | execBlockStatic hblk => exact ExecFuncBody.execBlockStatic (ExecBlock.consNormal hreq hblk)

theorem evalExpr_reveal_biddingEnd (evm : EVM.State) (locals : Store)
    (hbase : locals.get? biddingEndRef.base = none) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.storage biddingEndRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := locals } evm biddingEndRef =
      .ok { base := "biddingEnd", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, biddingEndRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "biddingEnd", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_biddingEnd)]
  erw [storageLocLoad_uint256]

theorem evalExpr_reveal_revealEnd (evm : EVM.State) (locals : Store)
    (hbase : locals.get? revealEndRef.base = none) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.storage revealEndRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)) := by
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := locals } evm revealEndRef =
      .ok { base := "revealEnd", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, revealEndRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? blindAuctionContract.storage
      ({ base := "revealEnd", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase) (her := her)
    (hty := hty) (hloc := blindAuctionConfig_storage_revealEnd)]
  erw [storageLocLoad_uint256]

theorem evalExpr_reveal_afterBiddingEnd_true (evm : EVM.State) (locals : Store)
    (hbase : locals.get? biddingEndRef.base = none)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .gt now (.storage biddingEndRef)) = .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_reveal_biddingEnd evm locals hbase, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_reveal_afterBiddingEnd_false (evm : EVM.State) (locals : Store)
    (hbase : locals.get? biddingEndRef.base = none)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .gt now (.storage biddingEndRef)) = .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_reveal_biddingEnd evm locals hbase, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_reveal_beforeRevealEnd_true (evm : EVM.State) (locals : Store)
    (hbase : locals.get? revealEndRef.base = none)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .lt now (.storage revealEndRef)) = .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_reveal_revealEnd evm locals hbase, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_reveal_beforeRevealEnd_false (evm : EVM.State) (locals : Store)
    (hbase : locals.get? revealEndRef.base = none)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .lt now (.storage revealEndRef)) = .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_reveal_revealEnd evm locals hbase, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem blindAuctionRevealBodyReverts_tooEarly {evm : EVM.State} {locals : Store}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbidding : locals.get? biddingEndRef.base = none)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat ≤
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      revealTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  dsimp [revealTransition]
  exact (ABlock.start
    |>.requireStep (evalCallvalueEq_true hwv)
    |>.requireRevert (evalExpr_reveal_afterBiddingEnd_false evm locals hbidding htime))

theorem blindAuctionRevealBodyReverts_tooLate {evm : EVM.State} {locals : Store}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbidding : locals.get? biddingEndRef.base = none)
    (hreveal : locals.get? revealEndRef.base = none)
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      revealTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  dsimp [revealTransition]
  exact (ABlock.start
    |>.requireStep (evalCallvalueEq_true hwv)
    |>.requireStep (evalExpr_reveal_afterBiddingEnd_true evm locals hbidding hafter)
    |>.requireRevert (evalExpr_reveal_beforeRevealEnd_false evm locals hreveal htime))

/-! ### Source-side base facts for an empty decoded reveal loop -/

def revealEmptyStore : Store :=
  (((∅ : Store).insert "values" (.array [])).insert "fakes" (.array [])).insert "secrets" (.array [])

theorem blindAuctionDecode_reveal_callargs_empty_eq {I : ExecutionEnv} {callargs : Store}
    (hdec : decodeCalldata (revealTransition.params.map Param.name)
      (transitionSignature revealTransition).paramTypes I.calldata = some callargs)
    (hvalues : callargs.get? "values" = some (.array []))
    (hfakes : callargs.get? "fakes" = some (.array []))
    (hsecrets : callargs.get? "secrets" = some (.array [])) :
    callargs = revealEmptyStore := by
  obtain ⟨values, fakes, secrets, rfl⟩ :=
    blindAuctionDecode_reveal_callargs_store_shape hdec
  have hvaluesNil : values = [] := by
    rw [store_get_ne2, store_get_self] at hvalues
    · cases hvalues
      rfl
    · decide
    · decide
  have hfakesNil : fakes = [] := by
    rw [store_get_ne, store_get_self] at hfakes
    · cases hfakes
      rfl
    · decide
  have hsecretsNil : secrets = [] := by
    rw [store_get_self] at hsecrets
    cases hsecrets
    rfl
  simp [revealEmptyStore, hvaluesNil, hfakesNil, hsecretsNil]

def revealLengthStore : Store :=
  revealEmptyStore.insert "length" (.int 0)

def revealRefundStore (refund : UInt256) : Store :=
  revealLengthStore.insert "refund" (.int (Int.ofNat refund.toNat))

def revealLoopStore (refund i : UInt256) : Store :=
  (revealRefundStore refund).insert "i" (.int (Int.ofNat i.toNat))

def revealCallStore (refund i : UInt256) (success : Bool) (out : ByteArray) : Store :=
  (revealLoopStore refund i).insert "success" (.bool success) |>.insert "_data" (.bytes out)

/-- Closes a lookup in one of the concrete reveal stores. -/
macro "reveal_store" : tactic => `(tactic| simp only [revealEmptyStore, revealLengthStore,
  revealRefundStore, revealLoopStore, revealCallStore, biddingEndRef, revealEndRef,
  Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty,
  String.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;> rfl)

theorem revealEmptyStore_values :
    revealEmptyStore.get? "values" = some (.array []) := by
  reveal_store

theorem revealEmptyStore_fakes :
    revealEmptyStore.get? "fakes" = some (.array []) := by
  reveal_store

theorem revealEmptyStore_secrets :
    revealEmptyStore.get? "secrets" = some (.array []) := by
  reveal_store

theorem revealEmptyStore_bids_none :
    revealEmptyStore.get? "bids" = none := by
  reveal_store

theorem evalExpr_reveal_empty_values_length (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := revealEmptyStore } evm
      (.arrayLength .localVar { base := "values" }) = .ok (.int 0) := by
  rw [evalExpr?]
  rw [revealEmptyStore_values]
  simp [readLocalPath?, EvalResult.bind, bind, pure]

theorem evalExpr_reveal_empty_fakes_length (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := revealEmptyStore } evm
      (.arrayLength .localVar { base := "fakes" }) = .ok (.int 0) := by
  rw [evalExpr?]
  rw [revealEmptyStore_fakes]
  simp [readLocalPath?, EvalResult.bind, bind, pure]

theorem evalExpr_reveal_empty_secrets_length (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := revealEmptyStore } evm
      (.arrayLength .localVar { base := "secrets" }) = .ok (.int 0) := by
  rw [evalExpr?]
  rw [revealEmptyStore_secrets]
  simp [readLocalPath?, EvalResult.bind, bind, pure]

theorem evalExpr_reveal_local_empty_array_length (evm : EVM.State) (locals : Store)
    (name : Ident) (h : locals.get? name = some (.array [])) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.arrayLength .localVar { base := name }) = .ok (.int 0) := by
  rw [evalExpr?]
  rw [h]
  simp [readLocalPath?, EvalResult.bind, bind, pure]

theorem evalExpr_reveal_local_array_length (evm : EVM.State) (locals : Store)
    (name : Ident) (xs : List Value) (h : locals.get? name = some (.array xs)) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.arrayLength .localVar { base := name }) = .ok (.int xs.length) := by
  rw [evalExpr?]
  rw [h]
  simp [readLocalPath?, EvalResult.bind, bind, pure]

theorem evalExpr_reveal_var_value (evm : EVM.State) (locals : Store) (name : Ident) (v : Value)
    (h : locals.get? name = some v) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.var name) = .ok v := by
  rw [evalExpr?]
  change EvalResult.ofOption .unboundVariable (locals.get? name) = .ok v
  rw [h]
  rfl

theorem evalExpr_reveal_var_int (evm : EVM.State) (locals : Store) (name : Ident) (n : Int)
    (h : locals.get? name = some (.int n)) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.var name) = .ok (.int n) := by
  exact evalExpr_reveal_var_value evm locals name (.int n) h

theorem evalExpr_reveal_local_empty_length_eq_zero_var (evm : EVM.State) (locals : Store)
    (name : Ident) (harr : locals.get? name = some (.array []))
    (hlen : locals.get? "length" = some (.int 0)) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .eq (.arrayLength .localVar { base := name }) (.var "length")) =
        .ok (.bool true) := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_local_empty_array_length evm locals name harr,
    evalExpr_reveal_var_int evm locals "length" 0 hlen, EvalResult.bind, bind]
  change evalBinaryOp? .eq (.int 0) (.int 0) = .ok (.bool true)
  rw [evalBinaryOp_eq_int_ok]
  rfl
  all_goals decide

theorem evalExpr_reveal_local_array_length_eq_var_false (evm : EVM.State) (locals : Store)
    (name : Ident) (xs : List Value) (len : UInt256)
    (harr : locals.get? name = some (.array xs))
    (hlen : locals.get? "length" = some (.int (Int.ofNat len.toNat)))
    (hne : xs.length ≠ len.toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .eq (.arrayLength .localVar { base := name }) (.var "length")) =
        .ok (.bool false) := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_local_array_length evm locals name xs harr,
    evalExpr_reveal_var_int evm locals "length" (Int.ofNat len.toNat) hlen,
    EvalResult.bind, bind]
  change evalBinaryOp? .eq (.int (Int.ofNat xs.length)) (.int (Int.ofNat len.toNat)) =
    .ok (.bool false)
  rw [evalBinaryOp_eq_int_ok]
  have hint : (Int.ofNat xs.length == Int.ofNat len.toNat) = false := by
    simp [beq_eq_false_iff_ne, hne]
  simpa [hint] using hne
  all_goals decide

theorem evalExpr_reveal_local_array_length_eq_var_true (evm : EVM.State) (locals : Store)
    (name : Ident) (xs : List Value) (len : UInt256)
    (harr : locals.get? name = some (.array xs))
    (hlen : locals.get? "length" = some (.int (Int.ofNat len.toNat)))
    (heq : xs.length = len.toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .eq (.arrayLength .localVar { base := name }) (.var "length")) =
        .ok (.bool true) := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_local_array_length evm locals name xs harr,
    evalExpr_reveal_var_int evm locals "length" (Int.ofNat len.toNat) hlen,
    EvalResult.bind, bind]
  change evalBinaryOp? .eq (.int (Int.ofNat xs.length)) (.int (Int.ofNat len.toNat)) =
    .ok (.bool true)
  rw [evalBinaryOp_eq_int_ok]
  simp [heq]
  all_goals decide

theorem evalExpr_reveal_loop_cond_false (evm : EVM.State) (locals : Store)
    (hi : locals.get? "i" = some (.int 0))
    (hlen : locals.get? "length" = some (.int 0)) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.binary .lt (.var "i") (.var "length")) = .ok (.bool false) := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_var_int evm locals "i" 0 hi,
    evalExpr_reveal_var_int evm locals "length" 0 hlen, EvalResult.bind, bind]
  change evalBinaryOp? .lt (.int 0) (.int 0) = .ok (.bool false)
  rw [evalBinaryOp_lt_int_ok]
  rfl
  all_goals decide

theorem evalExpr_reveal_local_array_index_any (evm : EVM.State) (locals : Store)
    (name : Ident) (xs : List Value) (idx : UInt256) (v : Value)
    (harr : locals.get? name = some (.array xs))
    (hi : locals.get? "i" = some (.int (Int.ofNat idx.toNat)))
    (hbound : idx.toNat < xs.length)
    (hlookup : lookupNth? xs idx.toNat = some v)
    (hnorm : normalizeRawBoolWord? v = .ok v) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.index (.var name) (.var "i")) = .ok v := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_var_value evm locals name (.array xs) harr,
    evalExpr_reveal_var_value evm locals "i" (.int (Int.ofNat idx.toNat)) hi,
    EvalResult.bind, bind]
  unfold evalIndex?
  simp only
  rw [if_pos]
  · simp [hlookup, hnorm]
  · constructor
    · exact Int.natCast_nonneg idx.toNat
    · simpa using hbound

theorem evalExpr_reveal_sender (evm : EVM.State) (locals : Store) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_reveal_refund (evm : EVM.State) (locals : Store) (refund : UInt256)
    (hrefund : locals.get? "refund" = some (.int (Int.ofNat refund.toNat))) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.var "refund") = .ok (.int (Int.ofNat refund.toNat)) := by
  rw [evalExpr?]
  change EvalResult.ofOption .unboundVariable (locals.get? "refund") =
    .ok (.int (Int.ofNat refund.toNat))
  rw [hrefund]
  rfl

theorem evalExpr_reveal_emptyBytes (evm : EVM.State) (locals : Store) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem revealCallStore_success_get (refund i : UInt256) (success : Bool) (out : ByteArray) :
    (revealCallStore refund i success out).get? "success" = some (.bool success) := by
  unfold revealCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem evalExpr_reveal_success (evm : EVM.State) (refund i : UInt256) (success : Bool)
    (out : ByteArray) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := revealCallStore refund i success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  change EvalResult.ofOption .unboundVariable
    ((revealCallStore refund i success out).get? "success") = .ok (.bool success)
  rw [revealCallStore_success_get]
  rfl

theorem evalExpr_reveal_bids_length_zero (evm : EVM.State) (locals : Store)
    (hbids : locals.get? "bids" = none)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.arrayLength .storage (bidsRef sender)) = .ok (.int 0) := by
  let er : EvaledStorageRef :=
    { base := "bids", steps := [.mindex (.address evm.executionEnv.source)] }
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := locals } evm (bidsRef sender) = .ok er := by
    simp [er, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, bidsRef, sender,
      evalExpr?, envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  have hty : storageTypeAt? blindAuctionContract.storage er = some (.dynamicArray bidStructTy) := by
    simp [er, storageTypeAt?, blindAuctionContract, storageDecls, storageTypeStep?, bidStructTy]
  have hres :
      resolveStorageRef? blindAuctionConfig
        { contract := blindAuctionContract, locals := locals } evm (bidsRef sender) =
        .ok (er, .dynamicArray bidStructTy) :=
    resolveStorageRef?_ok hbids her hty
  rw [evalExpr?]
  simp only [hres, bind, EvalResult.bind]
  simp [er, bidsArrayLength, hlen,
    EvalResult.bind, bind, pure]

theorem evalExpr_reveal_bids_length_any (evm : EVM.State) (locals : Store) (len : UInt256)
    (hbids : locals.get? "bids" = none)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = len) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.arrayLength .storage (bidsRef sender)) = .ok (.int (Int.ofNat len.toNat)) := by
  let er : EvaledStorageRef :=
    { base := "bids", steps := [.mindex (.address evm.executionEnv.source)] }
  have her : evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := locals } evm (bidsRef sender) = .ok er := by
    simp [er, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, bidsRef, sender,
      evalExpr?, envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  have hty : storageTypeAt? blindAuctionContract.storage er = some (.dynamicArray bidStructTy) := by
    simp [er, storageTypeAt?, blindAuctionContract, storageDecls, storageTypeStep?, bidStructTy]
  have hres :
      resolveStorageRef? blindAuctionConfig
        { contract := blindAuctionContract, locals := locals } evm (bidsRef sender) =
        .ok (er, .dynamicArray bidStructTy) :=
    resolveStorageRef?_ok hbids her hty
  rw [evalExpr?]
  simp only [hres, bind, EvalResult.bind]
  simp [er, bidsArrayLength, hlen,
    EvalResult.bind, bind, pure]

theorem blindAuctionRevealBodyReturns_empty_callSuccess
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hbefore :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = ⟨0⟩)
    (hcall :
      callViaEVM fork evm (EVM.address evm.executionEnv.source) 0 ByteArray.empty
        (true, evm', out)) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm revealEmptyStore
      revealTransition.body
      (.returned { contract := blindAuctionContract, locals := revealCallStore ⟨0⟩ ⟨0⟩ true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold revealTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_afterBiddingEnd_true evm revealEmptyStore (by reveal_store) hafter)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_beforeRevealEnd_true evm revealEmptyStore (by reveal_store) hbefore)) ?_
  have hlengthEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := revealEmptyStore }
        evm (.arrayLength .storage (bidsRef sender)) = .ok (.int 0) := by
    exact evalExpr_reveal_bids_length_zero evm revealEmptyStore revealEmptyStore_bids_none hlen
  refine ExecBlock.consNormal (ExecStmt.letDecl hlengthEval) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := revealLengthStore } evm
    [ .require (.binary .eq (.arrayLength .localVar { base := "values" }) (.var "length")),
      .require (.binary .eq (.arrayLength .localVar { base := "fakes" }) (.var "length")),
      .require (.binary .eq (.arrayLength .localVar { base := "secrets" }) (.var "length")),
      .letDecl "refund" (some uint256) (.intLit 0),
      .for [ .letDecl "i" (some uint256) (.intLit 0) ]
        (.binary .lt (.var "i") (.var "length"))
        [ .assign .localVar { base := "i" } (.binary .add (.var "i") (.intLit 1)) ]
        [ .letStorage "bidToCheck" (bidElemRef sender (.var "i")),
          .letDecl "value" (some uint256) (.index (.var "values") (.var "i")),
          .letDecl "fake" (some boolTy) (.index (.var "fakes") (.var "i")),
          .letDecl "secret" (some bytes32) (.index (.var "secrets") (.var "i")),
          .ite
            (.binary .ne (.storage (aliasF "bidToCheck" "blindedBid"))
              (.keccak256 (.abiEncodePacked
                [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])))
            [.continue] [],
          .assign .localVar { base := "refund" }
            (u256 (.binary .add (.var "refund") (.storage (aliasF "bidToCheck" "deposit")))),
          .ite
            (.binary .and (.unary .not (.var "fake"))
              (.binary .ge (.storage (aliasF "bidToCheck" "deposit")) (.var "value")))
            [ .internalCall "placeBid" [sender, .var "value"] "ok",
              .ite (.var "ok")
                [ .assign .localVar { base := "refund" }
                    (u256 (.binary .sub (.var "refund") (.var "value"))) ] [] ] [],
          .assign .storage (aliasF "bidToCheck" "blindedBid") (.cast (.intLit 0) bytes32St) ],
      .lowLevelCall sender (.var "refund") (.newBytes (.intLit 0)) "success" "_data",
      .require (.var "success") ]
    (.ok { contract := blindAuctionContract, locals := revealCallStore ⟨0⟩ ⟨0⟩ true out }
      evm')
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_empty_length_eq_zero_var evm revealLengthStore "values"
        (by reveal_store) (by reveal_store))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_empty_length_eq_zero_var evm revealLengthStore "fakes"
        (by reveal_store) (by reveal_store))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_empty_length_eq_zero_var evm revealLengthStore "secrets"
        (by reveal_store) (by reveal_store))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letDecl (value := .int 0) (by simp [evalExpr?, pure])) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := revealRefundStore ⟨0⟩ } evm
    [ .for [ .letDecl "i" (some uint256) (.intLit 0) ]
        (.binary .lt (.var "i") (.var "length"))
        [ .assign .localVar { base := "i" } (.binary .add (.var "i") (.intLit 1)) ]
        [ .letStorage "bidToCheck" (bidElemRef sender (.var "i")),
          .letDecl "value" (some uint256) (.index (.var "values") (.var "i")),
          .letDecl "fake" (some boolTy) (.index (.var "fakes") (.var "i")),
          .letDecl "secret" (some bytes32) (.index (.var "secrets") (.var "i")),
          .ite
            (.binary .ne (.storage (aliasF "bidToCheck" "blindedBid"))
              (.keccak256 (.abiEncodePacked
                [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])))
            [.continue] [],
          .assign .localVar { base := "refund" }
            (u256 (.binary .add (.var "refund") (.storage (aliasF "bidToCheck" "deposit")))),
          .ite
            (.binary .and (.unary .not (.var "fake"))
              (.binary .ge (.storage (aliasF "bidToCheck" "deposit")) (.var "value")))
            [ .internalCall "placeBid" [sender, .var "value"] "ok",
              .ite (.var "ok")
                [ .assign .localVar { base := "refund" }
                    (u256 (.binary .sub (.var "refund") (.var "value"))) ] [] ] [],
          .assign .storage (aliasF "bidToCheck" "blindedBid") (.cast (.intLit 0) bytes32St) ],
      .lowLevelCall sender (.var "refund") (.newBytes (.intLit 0)) "success" "_data",
      .require (.var "success") ]
    (.ok { contract := blindAuctionContract, locals := revealCallStore ⟨0⟩ ⟨0⟩ true out }
      evm')
  have hfor :
      ExecStmt fork blindAuctionConfig
        { contract := blindAuctionContract, locals := revealRefundStore ⟨0⟩ } evm
        (.for [ .letDecl "i" (some uint256) (.intLit 0) ]
          (.binary .lt (.var "i") (.var "length"))
          [ .assign .localVar { base := "i" } (.binary .add (.var "i") (.intLit 1)) ]
          [ .letStorage "bidToCheck" (bidElemRef sender (.var "i")),
            .letDecl "value" (some uint256) (.index (.var "values") (.var "i")),
            .letDecl "fake" (some boolTy) (.index (.var "fakes") (.var "i")),
            .letDecl "secret" (some bytes32) (.index (.var "secrets") (.var "i")),
            .ite
              (.binary .ne (.storage (aliasF "bidToCheck" "blindedBid"))
                (.keccak256 (.abiEncodePacked
                  [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])))
              [.continue] [],
            .assign .localVar { base := "refund" }
              (u256 (.binary .add (.var "refund") (.storage (aliasF "bidToCheck" "deposit")))),
            .ite
              (.binary .and (.unary .not (.var "fake"))
                (.binary .ge (.storage (aliasF "bidToCheck" "deposit")) (.var "value")))
              [ .internalCall "placeBid" [sender, .var "value"] "ok",
                .ite (.var "ok")
                  [ .assign .localVar { base := "refund" }
                      (u256 (.binary .sub (.var "refund") (.var "value"))) ] [] ] [],
            .assign .storage (aliasF "bidToCheck" "blindedBid") (.cast (.intLit 0) bytes32St) ])
        (.ok { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm) := by
    have hinit :
        ExecBlock fork blindAuctionConfig
          { contract := blindAuctionContract, locals := revealRefundStore ⟨0⟩ } evm
          [ .letDecl "i" (some uint256) (.intLit 0) ]
          (.ok { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm) := by
      refine ExecBlock.consNormal
        (ExecStmt.letDecl (value := .int 0) (by simp [evalExpr?, pure])) ?_
      exact ExecBlock.nil
    have hloop :
        ExecForLoop fork blindAuctionConfig
          { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm
          (.binary .lt (.var "i") (.var "length"))
          [ .assign .localVar { base := "i" } (.binary .add (.var "i") (.intLit 1)) ]
          [ .letStorage "bidToCheck" (bidElemRef sender (.var "i")),
            .letDecl "value" (some uint256) (.index (.var "values") (.var "i")),
            .letDecl "fake" (some boolTy) (.index (.var "fakes") (.var "i")),
            .letDecl "secret" (some bytes32) (.index (.var "secrets") (.var "i")),
            .ite
              (.binary .ne (.storage (aliasF "bidToCheck" "blindedBid"))
                (.keccak256 (.abiEncodePacked
                  [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])))
              [.continue] [],
            .assign .localVar { base := "refund" }
              (u256 (.binary .add (.var "refund") (.storage (aliasF "bidToCheck" "deposit")))),
            .ite
              (.binary .and (.unary .not (.var "fake"))
                (.binary .ge (.storage (aliasF "bidToCheck" "deposit")) (.var "value")))
              [ .internalCall "placeBid" [sender, .var "value"] "ok",
                .ite (.var "ok")
                  [ .assign .localVar { base := "refund" }
                      (u256 (.binary .sub (.var "refund") (.var "value"))) ] [] ] [],
            .assign .storage (aliasF "bidToCheck" "blindedBid") (.cast (.intLit 0) bytes32St) ]
          (.ok { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm) := by
      exact ExecForLoop.falseDone
        (evalExpr_reveal_loop_cond_false evm (revealLoopStore ⟨0⟩ ⟨0⟩)
          (by reveal_store) (by reveal_store))
    exact ExecStmt.for hinit hloop
  refine ExecBlock.consNormal hfor ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallSuccess
      (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
      (evalExpr_reveal_sender evm (revealLoopStore ⟨0⟩ ⟨0⟩))
      (evalExpr_reveal_refund evm (revealLoopStore ⟨0⟩ ⟨0⟩) ⟨0⟩ (by reveal_store))
      (evalExpr_reveal_emptyBytes evm (revealLoopStore ⟨0⟩ ⟨0⟩))
      hcall) ?_
  exact ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_reveal_success evm' ⟨0⟩ ⟨0⟩ true out))
    ExecBlock.nil

theorem blindAuctionRevealBodyReverts_empty_callFailure
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hbefore :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = ⟨0⟩)
    (hcall :
      callViaEVM fork evm (EVM.address evm.executionEnv.source) 0 ByteArray.empty
        (false, evm', out)) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm revealEmptyStore
      revealTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold revealTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_afterBiddingEnd_true evm revealEmptyStore (by reveal_store) hafter)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_beforeRevealEnd_true evm revealEmptyStore (by reveal_store) hbefore)) ?_
  have hlengthEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := revealEmptyStore }
        evm (.arrayLength .storage (bidsRef sender)) = .ok (.int 0) := by
    exact evalExpr_reveal_bids_length_zero evm revealEmptyStore revealEmptyStore_bids_none hlen
  refine ExecBlock.consNormal (ExecStmt.letDecl hlengthEval) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := revealLengthStore } evm
    (List.drop 4 revealTransition.body) .reverted
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_empty_length_eq_zero_var evm revealLengthStore "values"
        (by reveal_store) (by reveal_store))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_empty_length_eq_zero_var evm revealLengthStore "fakes"
        (by reveal_store) (by reveal_store))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_empty_length_eq_zero_var evm revealLengthStore "secrets"
        (by reveal_store) (by reveal_store))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letDecl (value := .int 0) (by simp [evalExpr?, pure])) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := revealRefundStore ⟨0⟩ } evm
    (List.drop 8 revealTransition.body) .reverted
  have hfor :
      ExecStmt fork blindAuctionConfig
        { contract := blindAuctionContract, locals := revealRefundStore ⟨0⟩ } evm
        (.for [ .letDecl "i" (some uint256) (.intLit 0) ]
          (.binary .lt (.var "i") (.var "length"))
          [ .assign .localVar { base := "i" } (.binary .add (.var "i") (.intLit 1)) ]
          [ .letStorage "bidToCheck" (bidElemRef sender (.var "i")),
            .letDecl "value" (some uint256) (.index (.var "values") (.var "i")),
            .letDecl "fake" (some boolTy) (.index (.var "fakes") (.var "i")),
            .letDecl "secret" (some bytes32) (.index (.var "secrets") (.var "i")),
            .ite
              (.binary .ne (.storage (aliasF "bidToCheck" "blindedBid"))
                (.keccak256 (.abiEncodePacked
                  [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])))
              [.continue] [],
            .assign .localVar { base := "refund" }
              (u256 (.binary .add (.var "refund") (.storage (aliasF "bidToCheck" "deposit")))),
            .ite
              (.binary .and (.unary .not (.var "fake"))
                (.binary .ge (.storage (aliasF "bidToCheck" "deposit")) (.var "value")))
              [ .internalCall "placeBid" [sender, .var "value"] "ok",
                .ite (.var "ok")
                  [ .assign .localVar { base := "refund" }
                      (u256 (.binary .sub (.var "refund") (.var "value"))) ] [] ] [],
            .assign .storage (aliasF "bidToCheck" "blindedBid") (.cast (.intLit 0) bytes32St) ])
        (.ok { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm) := by
    have hinit :
        ExecBlock fork blindAuctionConfig
          { contract := blindAuctionContract, locals := revealRefundStore ⟨0⟩ } evm
          [ .letDecl "i" (some uint256) (.intLit 0) ]
          (.ok { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm) := by
      refine ExecBlock.consNormal
        (ExecStmt.letDecl (value := .int 0) (by simp [evalExpr?, pure])) ?_
      exact ExecBlock.nil
    have hloop :
        ExecForLoop fork blindAuctionConfig
          { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm
          (.binary .lt (.var "i") (.var "length"))
          [ .assign .localVar { base := "i" } (.binary .add (.var "i") (.intLit 1)) ]
          [ .letStorage "bidToCheck" (bidElemRef sender (.var "i")),
            .letDecl "value" (some uint256) (.index (.var "values") (.var "i")),
            .letDecl "fake" (some boolTy) (.index (.var "fakes") (.var "i")),
            .letDecl "secret" (some bytes32) (.index (.var "secrets") (.var "i")),
            .ite
              (.binary .ne (.storage (aliasF "bidToCheck" "blindedBid"))
                (.keccak256 (.abiEncodePacked
                  [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])))
              [.continue] [],
            .assign .localVar { base := "refund" }
              (u256 (.binary .add (.var "refund") (.storage (aliasF "bidToCheck" "deposit")))),
            .ite
              (.binary .and (.unary .not (.var "fake"))
                (.binary .ge (.storage (aliasF "bidToCheck" "deposit")) (.var "value")))
              [ .internalCall "placeBid" [sender, .var "value"] "ok",
                .ite (.var "ok")
                  [ .assign .localVar { base := "refund" }
                      (u256 (.binary .sub (.var "refund") (.var "value"))) ] [] ] [],
            .assign .storage (aliasF "bidToCheck" "blindedBid") (.cast (.intLit 0) bytes32St) ]
          (.ok { contract := blindAuctionContract, locals := revealLoopStore ⟨0⟩ ⟨0⟩ } evm) := by
      exact ExecForLoop.falseDone
        (evalExpr_reveal_loop_cond_false evm (revealLoopStore ⟨0⟩ ⟨0⟩)
          (by reveal_store) (by reveal_store))
    exact ExecStmt.for hinit hloop
  refine ExecBlock.consNormal hfor ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure
      (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
      (evalExpr_reveal_sender evm (revealLoopStore ⟨0⟩ ⟨0⟩))
      (evalExpr_reveal_refund evm (revealLoopStore ⟨0⟩ ⟨0⟩) ⟨0⟩ (by reveal_store))
      (evalExpr_reveal_emptyBytes evm (revealLoopStore ⟨0⟩ ⟨0⟩))
      hcall) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_reveal_success evm' ⟨0⟩ ⟨0⟩ false out))

theorem blindAuctionRevealBodyReverts_valuesLengthMismatch (evm : EVM.State)
    (callargs : Store) (values : List Value) (len : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbidding : callargs.get? biddingEndRef.base = none)
    (hreveal : callargs.get? revealEndRef.base = none)
    (hbids : callargs.get? "bids" = none)
    (hvalues : callargs.get? "values" = some (.array values))
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hbefore :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = len)
    (hne : values.length ≠ len.toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm callargs
      revealTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold revealTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_afterBiddingEnd_true evm callargs hbidding hafter)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_beforeRevealEnd_true evm callargs hreveal hbefore)) ?_
  have hlengthEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := callargs }
        evm (.arrayLength .storage (bidsRef sender)) = .ok (.int (Int.ofNat len.toNat)) := by
    exact evalExpr_reveal_bids_length_any evm callargs len hbids hlen
  refine ExecBlock.consNormal (ExecStmt.letDecl hlengthEval) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract,
      locals := callargs.insert "length" (.int (Int.ofNat len.toNat)) } evm
    (List.drop 4 revealTransition.body) .reverted
  refine ExecBlock.consRevert ?_
  refine ExecStmt.requireFalse ?_
  apply evalExpr_reveal_local_array_length_eq_var_false
  · rw [store_get_ne]
    · exact hvalues
    · decide
  · rw [store_get_self]
  · exact hne

theorem blindAuctionRevealBodyReverts_fakesLengthMismatch (evm : EVM.State)
    (callargs : Store) (values fakes : List Value) (len : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbidding : callargs.get? biddingEndRef.base = none)
    (hreveal : callargs.get? revealEndRef.base = none)
    (hbids : callargs.get? "bids" = none)
    (hvalues : callargs.get? "values" = some (.array values))
    (hfakes : callargs.get? "fakes" = some (.array fakes))
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hbefore :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = len)
    (hvaluesLen : values.length = len.toNat)
    (hfakesNe : fakes.length ≠ len.toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm callargs
      revealTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold revealTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_afterBiddingEnd_true evm callargs hbidding hafter)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_beforeRevealEnd_true evm callargs hreveal hbefore)) ?_
  have hlengthEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := callargs } evm
        (.arrayLength .storage (bidsRef sender)) = .ok (.int (Int.ofNat len.toNat)) := by
    exact evalExpr_reveal_bids_length_any evm callargs len hbids hlen
  refine ExecBlock.consNormal (ExecStmt.letDecl hlengthEval) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract,
      locals := callargs.insert "length" (.int (Int.ofNat len.toNat)) } evm
    (List.drop 4 revealTransition.body) .reverted
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_array_length_eq_var_true evm
        (callargs.insert "length" (.int (Int.ofNat len.toNat))) "values" values len
        (by
          rw [store_get_ne]
          · exact hvalues
          · decide)
        (by rw [store_get_self]) hvaluesLen)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.requireFalse ?_
  apply evalExpr_reveal_local_array_length_eq_var_false
  · rw [store_get_ne]
    · exact hfakes
    · decide
  · rw [store_get_self]
  · exact hfakesNe

theorem blindAuctionRevealBodyReverts_secretsLengthMismatch (evm : EVM.State)
    (callargs : Store) (values fakes secrets : List Value) (len : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hbidding : callargs.get? biddingEndRef.base = none)
    (hreveal : callargs.get? revealEndRef.base = none)
    (hbids : callargs.get? "bids" = none)
    (hvalues : callargs.get? "values" = some (.array values))
    (hfakes : callargs.get? "fakes" = some (.array fakes))
    (hsecrets : callargs.get? "secrets" = some (.array secrets))
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hbefore :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = len)
    (hvaluesLen : values.length = len.toNat)
    (hfakesLen : fakes.length = len.toNat)
    (hsecretsNe : secrets.length ≠ len.toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm callargs
      revealTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold revealTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_afterBiddingEnd_true evm callargs hbidding hafter)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_beforeRevealEnd_true evm callargs hreveal hbefore)) ?_
  have hlengthEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := callargs } evm
        (.arrayLength .storage (bidsRef sender)) = .ok (.int (Int.ofNat len.toNat)) := by
    exact evalExpr_reveal_bids_length_any evm callargs len hbids hlen
  refine ExecBlock.consNormal (ExecStmt.letDecl hlengthEval) ?_
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract,
      locals := callargs.insert "length" (.int (Int.ofNat len.toNat)) } evm
    (List.drop 4 revealTransition.body) .reverted
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_array_length_eq_var_true evm
        (callargs.insert "length" (.int (Int.ofNat len.toNat))) "values" values len
        (by
          rw [store_get_ne]
          · exact hvalues
          · decide)
        (by rw [store_get_self]) hvaluesLen)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_reveal_local_array_length_eq_var_true evm
        (callargs.insert "length" (.int (Int.ofNat len.toNat))) "fakes" fakes len
        (by
          rw [store_get_ne]
          · exact hfakes
          · decide)
        (by rw [store_get_self]) hfakesLen)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.requireFalse ?_
  apply evalExpr_reveal_local_array_length_eq_var_false
  · rw [store_get_ne]
    · exact hsecrets
    · decide
  · rw [store_get_self]
  · exact hsecretsNe

theorem blindAuctionRevealBodyReverts_decoded_lengthMismatch
    (evm : EVM.State) {I : ExecutionEnv} {callargs : Store} {len : UInt256}
    {values fakes secrets : List Value}
    (hdec : decodeCalldata (revealTransition.params.map Param.name)
      (transitionSignature revealTransition).paramTypes I.calldata = some callargs)
    (hvalues : callargs.get? "values" = some (.array values))
    (hfakes : callargs.get? "fakes" = some (.array fakes))
    (hsecrets : callargs.get? "secrets" = some (.array secrets))
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hafter :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hbefore :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat)
    (hlen :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase (.address evm.executionEnv.source)) = len)
    (hmismatch :
      values.length ≠ len.toNat ∨ fakes.length ≠ len.toNat ∨
        secrets.length ≠ len.toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm callargs
      revealTransition.body .reverted := by
  have hbids : callargs.get? "bids" = none :=
    blindAuctionDecode_reveal_callargs_absent hdec (by decide) (by decide) (by decide)
  have hbidding : callargs.get? biddingEndRef.base = none :=
    blindAuctionDecode_reveal_callargs_absent hdec (by decide) (by decide) (by decide)
  have hreveal : callargs.get? revealEndRef.base = none :=
    blindAuctionDecode_reveal_callargs_absent hdec (by decide) (by decide) (by decide)
  by_cases hvaluesEq : values.length = len.toNat
  · by_cases hfakesEq : fakes.length = len.toNat
    · have hsecretsNe : secrets.length ≠ len.toNat := by
        rcases hmismatch with hvaluesNe | htail
        · exact False.elim (hvaluesNe hvaluesEq)
        · rcases htail with hfakesNe | hsecretsNe
          · exact False.elim (hfakesNe hfakesEq)
          · exact hsecretsNe
      exact blindAuctionRevealBodyReverts_secretsLengthMismatch evm callargs values fakes
        secrets len hwv hbidding hreveal hbids hvalues hfakes hsecrets hafter hbefore hlen
        hvaluesEq hfakesEq hsecretsNe
    · exact blindAuctionRevealBodyReverts_fakesLengthMismatch evm callargs values fakes len
        hwv hbidding hreveal hbids hvalues hfakes hafter hbefore hlen hvaluesEq hfakesEq
  · exact blindAuctionRevealBodyReverts_valuesLengthMismatch evm callargs values len hwv
      hbidding hreveal hbids hvalues hafter hbefore hlen hvaluesEq

end BlindAuction

/-! ### Ported reveal nonempty loop execution helpers -/


namespace BlindAuction

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopExit_toCall {I} {g : Sat256} {s0 : State}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ}
    {i refund len revealEnd biddingEnd valuesLen valuesEnd fakesLen fakesEnd secretsLen
      secretsEnd sel freePtr : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1331⟩
      [i, refund, len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen, fakesEnd,
        valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hfree :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian
          (mem.readWithPadding (⟨64⟩ : UInt256).toNat (⟨32⟩ : UInt256).toNat))) =
        freePtr)
    (hawM :
      UInt256.ofNat
        (MachineState.M aw.toNat (⟨64⟩ : UInt256).toNat (⟨32⟩ : UInt256).toNat) = aw) :
    ∃ gasArg k' C', RD fork blindAuctionBytecode I g s0 ⟨1349⟩
      [gasArg, revealScratchSenderWord I, refund, freePtr, ⟨0⟩, freePtr, ⟨0⟩,
        freePtr, refund, revealScratchSenderWord I, ⟨0⟩, refund, len,
        revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen,
        valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  have hml : memLoad (UInt256.ofNat 64) mem = freePtr := hfree
  have r1 := blindAuction_block_1331 (by rd_stack) rd
  simp only [rd_block, hml] at r1
  exact ⟨_, _, _, r1.baCast rfl rfl hawM rfl⟩

def scratch_revealEvmLoopStack (i refund len revealEnd biddingEnd secretsLen secretsEnd
    fakesLen fakesEnd valuesLen valuesEnd sel : UInt256) : List UInt256 :=
  [i, refund, len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen, fakesEnd,
    valuesLen, valuesEnd, ⟨276⟩, sel]

theorem scratch_revealBidsElemSlot_eq (I : ExecutionEnv) (i : UInt256) :
    uInt256OfByteArray (KEC (UInt256.toByteArray (revealScratchBidsLengthSlot I))) +
        UInt256.mul i ⟨2⟩ =
      bidsElemSlot (.address I.source) (.int (Int.ofNat i.toNat)) := by
  unfold revealScratchBidsLengthSlot bidsElemSlot
  rw [keyValueToWord_uint256]
  apply congrArg (fun x => x + UInt256.ofNat (i.toNat * 2)) rfl

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopCond_exit {I} {g : Sat256} {s0 : State}
    {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen
      valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack i refund len revealEnd biddingEnd secretsLen secretsEnd
        fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata acc k C)
    (hbound : len.toNat ≤ i.toNat) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1331⟩
      (scratch_revealEvmLoopStack i refund len revealEnd biddingEnd secretsLen secretsEnd
        fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata acc k' C' := by
  exact ⟨_, _, blindAuction_block_1014_taken (by rd_stack)
    (by rw [ult_zero hbound]; decide) rd⟩


open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_loads_toFakeDecoder {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen
      valuesEnd sel value : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1069⟩
      [slot, i, refund, len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen,
        fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hvalueBound : i.toNat < valuesLen.toNat)
    (hfakesBound : i.toNat < fakesLen.toNat)
    (hvalueLoad :
      uInt256OfByteArray
          (I.calldata.readBytes (UInt256.mul ⟨32⟩ i + valuesEnd).toNat 32) =
        value) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1987⟩
      [UInt256.mul ⟨32⟩ i + fakesEnd, UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩, ⟨1135⟩,
        value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  have r1 := blindAuction_seg_1069_1082_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ult_one hvalueBound)) rd
  have r2 := blindAuction_block_1089_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ult_one hfakesBound)) r1
  have r3 := blindAuction_block_1114 (by rd_stack) r2
  have hv : uInt256OfByteArray (I.calldata.readBytes
      (UInt256.mul (UInt256.ofNat 32) i + valuesEnd).toNat 32) = value := hvalueLoad
  simp only [rd_block, hv] at r3
  exact ⟨_, _, r3⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_fakeDecoder_zero_toBool {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen
      valuesEnd sel value : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1987⟩
      [UInt256.mul ⟨32⟩ i + fakesEnd, UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩, ⟨1135⟩,
        value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hfakeSlt :
      UInt256.slt
          (UInt256.sub
            (UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩)
            (UInt256.mul ⟨32⟩ i + fakesEnd)) ⟨32⟩ = ⟨0⟩)
    (hfakeLoad :
      uInt256OfByteArray
          (I.calldata.readBytes (UInt256.mul ⟨32⟩ i + fakesEnd).toNat 32) = ⟨0⟩) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1135⟩
      [⟨0⟩, value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  have r1 := blindAuction_block_1987_taken (by rd_stack)
    (by exact ba_isZero_ne_zero hfakeSlt) rd
  have r2 := blindAuction_block_2003_taken (by rd_stack) (by rw [hfakeLoad]; decide) r1
  have r3 := blindAuction_block_2018 (by rd_stack) (by jump_dest) r2
  simp only [rd_block, hfakeLoad] at r3
  exact ⟨_, _, r3⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_fakeDecoder_one_toBool {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen
      valuesEnd sel value : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1987⟩
      [UInt256.mul ⟨32⟩ i + fakesEnd, UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩, ⟨1135⟩,
        value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hfakeSlt :
      UInt256.slt
          (UInt256.sub
            (UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩)
            (UInt256.mul ⟨32⟩ i + fakesEnd)) ⟨32⟩ = ⟨0⟩)
    (hfakeLoad :
      uInt256OfByteArray
          (I.calldata.readBytes (UInt256.mul ⟨32⟩ i + fakesEnd).toNat 32) = ⟨1⟩) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1135⟩
      [⟨1⟩, value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  have r1 := blindAuction_block_1987_taken (by rd_stack)
    (by exact ba_isZero_ne_zero hfakeSlt) rd
  have r2 := blindAuction_block_2003_taken (by rd_stack) (by rw [hfakeLoad]; decide) r1
  have r3 := blindAuction_block_2018 (by rd_stack) (by jump_dest) r2
  simp only [rd_block, hfakeLoad] at r3
  exact ⟨_, _, r3⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_fakeDecoder_invalid_revert {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen
      valuesEnd sel value word : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1987⟩
      [UInt256.mul ⟨32⟩ i + fakesEnd, UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩, ⟨1135⟩,
        value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hfakeSlt :
      UInt256.slt
          (UInt256.sub
            (UInt256.mul ⟨32⟩ i + fakesEnd + ⟨32⟩)
            (UInt256.mul ⟨32⟩ i + fakesEnd)) ⟨32⟩ = ⟨0⟩)
    (hfakeLoad :
      uInt256OfByteArray
          (I.calldata.readBytes (UInt256.mul ⟨32⟩ i + fakesEnd).toNat 32) = word)
    (hzero : word ≠ ⟨0⟩)
    (hone : word ≠ ⟨1⟩) :
    RDrev fork blindAuctionBytecode g s0 := by
  have hboolWord :
      UInt256.eq word (UInt256.isZero (UInt256.isZero word)) = ⟨0⟩ := by
    rw [isZero_eq_zero_of_ne hzero]
    exact u256_eq_of_ne hone
  have r1 := blindAuction_block_1987_taken (by rd_stack)
    (by exact ba_isZero_ne_zero hfakeSlt) rd
  exact blindAuction_block_2015 (by rd_stack)
    (blindAuction_block_2003_fallthrough (by rd_stack) (by rw [hfakeLoad]; exact hboolWord) r1)

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_secret_toPacked {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {fakeWord value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen fakesEnd
      valuesLen valuesEnd sel secret : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1135⟩
      [fakeWord, value, ⟨0⟩, ⟨0⟩, ⟨0⟩, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hsecretsBound : i.toNat < secretsLen.toNat)
    (hsecretLoad :
      uInt256OfByteArray
          (I.calldata.readBytes (UInt256.mul ⟨32⟩ i + secretsEnd).toNat 32) =
        secret) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1167⟩
      [secret, fakeWord, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  have r1 := blindAuction_block_1135_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ult_one hsecretsBound)) rd
  have r2 := blindAuction_seg_1153_1167 (by rd_stack) r1
  have hs : uInt256OfByteArray (I.calldata.readBytes
      (UInt256.mul (UInt256.ofNat 32) i + secretsEnd).toNat 32) = secret := hsecretLoad
  simp only [rd_block, hs] at r2
  exact ⟨_, _, r2⟩


open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_packed_prefix {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {secret fakeWord value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel fp : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1167⟩
      [secret, fakeWord, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C)
    (hfp :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size
       then ⟨0⟩
       else UInt256.ofNat
          (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = fp) :
    ∃ k' C',
      let aw1 := UInt256.ofNat (MachineState.M aw.toNat (⟨64⟩ : UInt256).toNat 32)
      let base := (⟨32⟩ : UInt256) + fp
      let fakeBase := base + ⟨32⟩
      let secretBase := base + ⟨33⟩
      let newFree := (⟨65⟩ : UInt256) + base
      let mem1 := packedUint256BoolBytes32ValueMem mem base value
      let aw2 := UInt256.ofNat (MachineState.M aw1.toNat base.toNat 32)
      let mem2 := packedUint256BoolBytes32BoolMem mem1 fakeBase fakeWord
      let aw3 := UInt256.ofNat (MachineState.M aw2.toNat fakeBase.toNat 32)
      let mem3 := packedUint256BoolBytes32Bytes32Mem mem2 secretBase secret
      let aw4 := UInt256.ofNat (MachineState.M aw3.toNat secretBase.toNat 32)
      RD fork blindAuctionBytecode I g s0 ⟨1207⟩
        [newFree, secret, fakeWord, value, slot, i, refund, len, revealEnd, biddingEnd,
          secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
        mem3 aw4 rdata acc k' C' := by
  have hml : memLoad (UInt256.ofNat 64) mem = fp := hfp
  have r1 := blindAuction_seg_1167_1207 (by rd_stack) rd
  simp only [rd_block, hml] at r1
  exact ⟨_, _, r1⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_loopBody_packed_suffix {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret fakeWord value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel fp hash blinded flag : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1207⟩
      [((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)), secret, fakeWord, value, slot,
        i, refund, len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen,
        fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hfp :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size
       then ⟨0⟩
       else UInt256.ofNat
          (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = fp)
    (hlen :
      let base := (⟨32⟩ : UInt256) + fp
      let newFree := (⟨65⟩ : UInt256) + base
      let packedLen := UInt256.sub (UInt256.sub newFree fp) ⟨32⟩
      let mem4 := packedUint256BoolBytes32LenMem mem fp packedLen
      let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
      (if fp.toNat ≥ mem5.size
       then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian (mem5.readWithPadding fp.toNat 32))) =
        packedLen)
    (hhash :
      let base := (⟨32⟩ : UInt256) + fp
      let newFree := (⟨65⟩ : UInt256) + base
      let packedLen := UInt256.sub (UInt256.sub newFree fp) ⟨32⟩
      let mem4 := packedUint256BoolBytes32LenMem mem fp packedLen
      let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
      UInt256.ofNat
          (fromByteArrayBigEndian (KEC (mem5.readWithPadding base.toNat packedLen.toNat))) =
        hash)
    (hstore :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD ((⟨0⟩ : UInt256) + slot) ⟨0⟩) = blinded)
    (hflag : UInt256.eq blinded hash = flag) :
    ∃ k' C',
      let base := (⟨32⟩ : UInt256) + fp
      let newFree := (⟨65⟩ : UInt256) + base
      let packedLen := UInt256.sub (UInt256.sub newFree fp) ⟨32⟩
      let mem4 := packedUint256BoolBytes32LenMem mem fp packedLen
      let aw1 := UInt256.ofNat (MachineState.M aw.toNat (⟨64⟩ : UInt256).toNat 32)
      let aw2 := UInt256.ofNat (MachineState.M aw1.toNat fp.toNat 32)
      let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
      let aw3 := UInt256.ofNat (MachineState.M aw2.toNat (⟨64⟩ : UInt256).toNat 32)
      let aw4 := UInt256.ofNat (MachineState.M aw3.toNat fp.toNat 32)
      let aw5 := UInt256.ofNat (MachineState.M aw4.toNat base.toNat packedLen.toNat)
      RD fork blindAuctionBytecode I g s0 ⟨1235⟩
        [flag, secret, fakeWord, value, slot, i, refund, len, revealEnd, biddingEnd,
          secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
        mem5 aw5 rdata σ k' C' := by
  have hml : memLoad (UInt256.ofNat 64) mem = fp := hfp
  have hlen' : memLoad fp (((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)).toByteArray.write 0
      ((UInt256.sub (UInt256.sub ((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)) fp) (UInt256.ofNat 32)).toByteArray.write 0 mem
        fp.toNat 32) (UInt256.ofNat 64).toNat 32) =
      UInt256.sub (UInt256.sub ((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)) fp) (UInt256.ofNat 32) := hlen
  have hhash' : keccakWord ((UInt256.ofNat 32) + fp)
      (UInt256.sub (UInt256.sub ((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)) fp) (UInt256.ofNat 32)) (((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)).toByteArray.write 0
      ((UInt256.sub (UInt256.sub ((⟨65⟩ : UInt256) + ((⟨32⟩ : UInt256) + fp)) fp) (UInt256.ofNat 32)).toByteArray.write 0 mem
        fp.toNat 32) (UInt256.ofNat 64).toNat 32) = hash := hhash
  obtain ⟨_, _, r1⟩ := blindAuction_seg_1207_1235 (by rd_stack) rd
  simp only [rd_block, hml] at r1
  rw [hlen', hhash', hstore, hflag] at r1
  exact ⟨_, _, r1⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_zeroBlinded_toNext {I} {g : Sat256} {s0 : State}
    {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret fake value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1315⟩
      [secret, fake, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata (sstoreAccountMap I.codeOwner σ slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    have r1 := blindAuction_seg_1315_1321 (by rd_stack) rd
    exact Or.inr ⟨hpf, r1.sstoreStatic hpf
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 1315) rfl).drop 6 1321 rfl).head
      (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r1⟩ := blindAuction_block_1315 (by rd_stack) hperm rd
  have r2 := blindAuction_block_1323 (by rd_stack) r1
  simp only [rd_block, u256_add_comm (UInt256.ofNat 1) i] at r2
  exact ⟨_, _, r2⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_hashMismatch_toNext {I} {g : Sat256} {s0 : State}
    {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {secret fake value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1239⟩
      [secret, fake, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata acc k' C' := by
  have r1 := blindAuction_block_1323 (by rd_stack) (blindAuction_block_1239 (by rd_stack) rd)
  simp only [rd_block, u256_add_comm (UInt256.ofNat 1) i] at r1
  exact ⟨_, _, r1⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_hashGuard_mismatch_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {secret fake value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1235⟩
      [⟨0⟩, secret, fake, value, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata acc k' C' := by
  exact scratch_blindAuctionRevealX_hashMismatch_toNext
    (blindAuction_seg_1235_1239_fallthrough (by rd_stack) rfl rd)

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_hashGuard_match_to1247 {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {secret fake value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1235⟩
      [⟨1⟩, secret, fake, value, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1247⟩
      [secret, fake, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  exact ⟨_, _, blindAuction_seg_1235_1239_taken (by rd_stack) (by decide) rd⟩


def scratch_revealPackedHashExpr : Expr :=
  .keccak256 (.abiEncodePacked
    [(uint256, .var "value"), (boolTy, .var "fake"), (bytes32, .var "secret")])


/-! ### Ported dynamic decode failure bridge -/

/-- `SLT` is `0` when it is not `1` (kernel-checked twin of `uslt_eq_zero_of_ne_one`). -/
theorem ba_slt_eq_zero_of_ne_one {a b : UInt256}
    (h : ¬ UInt256.slt a b = ⟨1⟩) : UInt256.slt a b = ⟨0⟩ := by
  unfold UInt256.slt UInt256.fromBool Bool.toUInt256 at *
  by_cases hs : UInt256.sltBool a b = true
  · rw [if_pos hs] at h; exact absurd rfl h
  · rw [if_neg hs]; rfl

theorem scratch_word_le_solcMax_of_ugt_zero {w : UInt256}
    (h : UInt256.gt w revealMaxU64 = ⟨0⟩) :
    w.toNat ≤ solcMaxU64 := by
  by_contra hle
  have hgt : UInt256.gt w revealMaxU64 = ⟨1⟩ := by
    apply ugt_one
    rw [show revealMaxU64.toNat = solcMaxU64 from rfl]
    omega
  rw [h] at hgt
  have hnat := congrArg UInt256.toNat hgt
  change (0 : Nat) = 1 at hnat
  omega

theorem scratch_not_solcMax_lt_of_ugt_zero {w : UInt256}
    (h : UInt256.gt w revealMaxU64 = ⟨0⟩) :
    ¬ solcMaxU64 < w.toNat := by
  have hle := scratch_word_le_solcMax_of_ugt_zero h
  omega


theorem scratch_blindAuctionDecode_reveal_some_of_guards {I : ExecutionEnv}
    {valuesLen fakesLen secretsLen : UInt256}
    (hheadSize : 100 ≤ I.calldata.size)
    (hcalldataSign : I.calldata.size < 2 ^ 255)
    (hvaluesGt : UInt256.gt (revealValuesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hvaluesStart :
      UInt256.slt (((⟨4⟩ : UInt256) + revealValuesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hvaluesLen :
      uInt256OfByteArray
        (I.calldata.readBytes (((⟨4⟩ : UInt256) + revealValuesOffsetWord I).toNat) 32) =
        valuesLen)
    (hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩)
    (hvaluesEnd :
      UInt256.gt
        ((((⟨4⟩ : UInt256) + revealValuesOffsetWord I) +
          UInt256.shiftLeft valuesLen ⟨5⟩) + ⟨32⟩)
        (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hfakesGt : UInt256.gt (revealFakesOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hfakesStart :
      UInt256.slt (((⟨4⟩ : UInt256) + revealFakesOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hfakesLen :
      uInt256OfByteArray
        (I.calldata.readBytes (((⟨4⟩ : UInt256) + revealFakesOffsetWord I).toNat) 32) =
        fakesLen)
    (hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩)
    (hfakesEnd :
      UInt256.gt
        ((((⟨4⟩ : UInt256) + revealFakesOffsetWord I) +
          UInt256.shiftLeft fakesLen ⟨5⟩) + ⟨32⟩)
        (UInt256.ofNat I.calldata.size) = ⟨0⟩)
    (hsecretsGt : UInt256.gt (revealSecretsOffsetWord I) revealMaxU64 = ⟨0⟩)
    (hsecretsStart :
      UInt256.slt (((⟨4⟩ : UInt256) + revealSecretsOffsetWord I) + ⟨31⟩)
        (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hsecretsLen :
      uInt256OfByteArray
        (I.calldata.readBytes (((⟨4⟩ : UInt256) + revealSecretsOffsetWord I).toNat) 32) =
        secretsLen)
    (hsecretsLenMax : UInt256.gt secretsLen revealMaxU64 = ⟨0⟩)
    (hsecretsEnd :
      UInt256.gt
        ((((⟨4⟩ : UInt256) + revealSecretsOffsetWord I) +
          UInt256.shiftLeft secretsLen ⟨5⟩) + ⟨32⟩)
        (UInt256.ofNat I.calldata.size) = ⟨0⟩) :
    ∃ callargs,
      decodeCalldata (revealTransition.params.map Param.name)
        (transitionSignature revealTransition).paramTypes I.calldata = some callargs := by
  let args := List.drop 4 I.calldata.toList
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hargsLen : args.length = I.calldata.size - 4 := by
    dsimp [args]
    rw [List.length_drop, htlen]
  have hsize256 : I.calldata.size < UInt256.size := lt_size_of_lt_sign hcalldataSign
  have hvaluesOffLe := scratch_word_le_solcMax_of_ugt_zero hvaluesGt
  have hfakesOffLe := scratch_word_le_solcMax_of_ugt_zero hfakesGt
  have hsecretsOffLe := scratch_word_le_solcMax_of_ugt_zero hsecretsGt
  have hvaluesLenLe := scratch_word_le_solcMax_of_ugt_zero hvaluesLenMax
  have hfakesLenLe := scratch_word_le_solcMax_of_ugt_zero hfakesLenMax
  have hsecretsLenLe := scratch_word_le_solcMax_of_ugt_zero hsecretsLenMax
  have hvaluesStartBound :
      4 + (revealValuesOffsetWord I).toNat + 32 ≤ I.calldata.size := by
    have h := start_bound_of_slt_one
      (I := I) (off := revealValuesOffsetWord I) hcalldataSign hvaluesOffLe hvaluesStart
    omega
  have hfakesStartBound :
      4 + (revealFakesOffsetWord I).toNat + 32 ≤ I.calldata.size := by
    have h := start_bound_of_slt_one
      (I := I) (off := revealFakesOffsetWord I) hcalldataSign hfakesOffLe hfakesStart
    omega
  have hsecretsStartBound :
      4 + (revealSecretsOffsetWord I).toNat + 32 ≤ I.calldata.size := by
    have h := start_bound_of_slt_one
      (I := I) (off := revealSecretsOffsetWord I) hcalldataSign hsecretsOffLe
        hsecretsStart
    omega
  have hvaluesHead :
      readNat? args 0 = some (revealValuesOffsetWord I).toNat := by
    dsimp [args]
    simpa [revealValuesOffsetWord] using
      (readNat_drop4_eq_calldataWord (I := I) (headOff := 0) (by omega))
  have hfakesHead :
      readNat? args 32 = some (revealFakesOffsetWord I).toNat := by
    dsimp [args]
    simpa [revealFakesOffsetWord, Nat.add_assoc] using
      (readNat_drop4_eq_calldataWord (I := I) (headOff := 32) (by omega))
  have hsecretsHead :
      readNat? args 64 = some (revealSecretsOffsetWord I).toNat := by
    dsimp [args]
    simpa [revealSecretsOffsetWord, Nat.add_assoc] using
      (readNat_drop4_eq_calldataWord (I := I) (headOff := 64) (by omega))
  have hvaluesLenRead :
      readNat? args (revealValuesOffsetWord I).toNat = some valuesLen.toNat := by
    dsimp [args]
    exact readNat_drop4_array_len_eq
      (I := I) (off := revealValuesOffsetWord I) (len := valuesLen)
      hvaluesOffLe hvaluesStartBound hvaluesLen
  have hfakesLenRead :
      readNat? args (revealFakesOffsetWord I).toNat = some fakesLen.toNat := by
    dsimp [args]
    exact readNat_drop4_array_len_eq
      (I := I) (off := revealFakesOffsetWord I) (len := fakesLen)
      hfakesOffLe hfakesStartBound hfakesLen
  have hsecretsLenRead :
      readNat? args (revealSecretsOffsetWord I).toNat = some secretsLen.toNat := by
    dsimp [args]
    exact readNat_drop4_array_len_eq
      (I := I) (off := revealSecretsOffsetWord I) (len := secretsLen)
      hsecretsOffLe hsecretsStartBound hsecretsLen
  have hvaluesEndBound :
      (revealValuesOffsetWord I).toNat + 32 + 32 * valuesLen.toNat ≤ args.length := by
    have h := array_end_bound_of_ugt_zero
      (I := I) (off := revealValuesOffsetWord I) (len := valuesLen)
      hvaluesOffLe hvaluesLenLe hvaluesEnd hsize256
    rw [hargsLen]
    omega
  have hfakesEndBound :
      (revealFakesOffsetWord I).toNat + 32 + 32 * fakesLen.toNat ≤ args.length := by
    have h := array_end_bound_of_ugt_zero
      (I := I) (off := revealFakesOffsetWord I) (len := fakesLen)
      hfakesOffLe hfakesLenLe hfakesEnd hsize256
    rw [hargsLen]
    omega
  have hsecretsEndBound :
      (revealSecretsOffsetWord I).toNat + 32 + 32 * secretsLen.toNat ≤ args.length := by
    have h := array_end_bound_of_ugt_zero
      (I := I) (off := revealSecretsOffsetWord I) (len := secretsLen)
      hsecretsOffLe hsecretsLenLe hsecretsEnd hsize256
    rw [hargsLen]
    omega
  obtain ⟨values, hvaluesDecode, _hvaluesLength⟩ :=
    decodeABIValue_dynamicArray_uint256_exists
      (bytes := args) (start := (revealValuesOffsetWord I).toNat)
      (len := valuesLen.toNat) hvaluesLenRead
      (scratch_not_solcMax_lt_of_ugt_zero hvaluesLenMax) hvaluesEndBound
  obtain ⟨fakes, hfakesDecode, _hfakesLength⟩ :=
    decodeABIValue_dynamicArray_bool_exists
      (bytes := args) (start := (revealFakesOffsetWord I).toNat)
      (len := fakesLen.toNat) hfakesLenRead
      (scratch_not_solcMax_lt_of_ugt_zero hfakesLenMax) hfakesEndBound
  obtain ⟨secrets, hsecretsDecode, _hsecretsLength⟩ :=
    decodeABIValue_dynamicArray_bytes32_exists
      (bytes := args) (start := (revealSecretsOffsetWord I).toNat)
      (len := secretsLen.toNat) hsecretsLenRead
      (scratch_not_solcMax_lt_of_ugt_zero hsecretsLenMax) hsecretsEndBound
  change decodeABIValue? (.dynamicArray uint256) args (revealValuesOffsetWord I).toNat = _
    at hvaluesDecode
  change decodeABIValue? (.dynamicArray boolTy) args (revealFakesOffsetWord I).toNat = _
    at hfakesDecode
  change decodeABIValue? (.dynamicArray bytes32) args (revealSecretsOffsetWord I).toNat = _
    at hsecretsDecode
  let callargs : Store :=
    (((∅ : Store).insert "values" (.array values)).insert "fakes" (.array fakes)).insert
      "secrets" (.array secrets)
  refine ⟨callargs, ?_⟩
  change decodeCalldata ["values", "fakes", "secrets"]
    [.dynamicArray uint256, .dynamicArray boolTy, .dynamicArray bytes32] I.calldata =
      some callargs
  have hnotHugeFull :
      ¬([ABIType.dynamicArray uint256, ABIType.dynamicArray boolTy,
            ABIType.dynamicArray bytes32].any isDynamicABIType = true ∧
          2 ^ 255 ≤ I.calldata.toList.length) := by
    intro hhuge
    rcases hhuge with ⟨_, hhuge⟩
    rw [htlen] at hhuge
    omega
  have hnotHugeArgs :
      ¬([ABIType.dynamicArray uint256, ABIType.dynamicArray boolTy,
            ABIType.dynamicArray bytes32].isEmpty = false ∧
          2 ^ 255 ≤ (List.drop 4 I.calldata.toList).length) := by
    intro hhuge
    rcases hhuge with ⟨_, hhuge⟩
    rw [List.length_drop, htlen] at hhuge
    omega
  have hnotArgsShort : ¬ (List.drop 4 I.calldata.toList).length < 96 := by
    rw [List.length_drop, htlen]
    omega
  have hnotArgsShortSub : ¬ I.calldata.toList.length - 4 < 96 := by
    rw [htlen]
    omega
  unfold decodeCalldata
  rw [if_neg (by rw [htlen]; omega : ¬ I.calldata.toList.length < 4)]
  rw [if_neg hnotHugeFull]
  rw [if_neg hnotHugeArgs]
  rw [if_neg (by simp [solcTotalSizeDynamicGuard])]
  simp [decodeCalldata.decodeArgs, decodeABIValues?, abiTupleHeadSize?,
    isDynamicABIType, Option.bind, bind, args, hvaluesHead,
    scratch_not_solcMax_lt_of_ugt_zero hvaluesGt, hvaluesDecode, hfakesHead,
    scratch_not_solcMax_lt_of_ugt_zero hfakesGt, hfakesDecode, hsecretsHead,
    scratch_not_solcMax_lt_of_ugt_zero hsecretsGt, hsecretsDecode,
    decodeCalldata.insertValues, callargs, hnotArgsShortSub]

theorem scratch_blindAuctionRevealDecode1806_none_reverts
    {σ A I} {g : Sat256} {k C : Nat}
    (rd : RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨1806⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
        UInt256.ofNat I.calldata.size, ⟨413⟩, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hheadSize : 100 ≤ I.calldata.size)
    (hcalldataSign : I.calldata.size < 2 ^ 255)
    (hdecNone :
      decodeCalldata (revealTransition.params.map Param.name)
        (transitionSignature revealTransition).paramTypes I.calldata = none) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  by_cases hvaluesGt : UInt256.gt (revealValuesOffsetWord I) revealMaxU64 = ⟨1⟩
  · exact blindAuctionRevealX_decode_valuesOffset_revert
      (σ := σ) (A := A)
      (I := I) (g := g) hvaluesGt ⟨k, C, rd⟩
  · have hvaluesGt0 :
        UInt256.gt (revealValuesOffsetWord I) revealMaxU64 = ⟨0⟩ :=
      ugt_eq_zero_of_ne_one hvaluesGt
    obtain ⟨_, _, rd1713v⟩ :=
      blindAuctionRevealDecodeValuesCall1806_to_1713 rd hvaluesGt0
    by_cases hvaluesStart :
        UInt256.slt (((⟨4⟩ : UInt256) + revealValuesOffsetWord I) + ⟨31⟩)
          (UInt256.ofNat I.calldata.size) = ⟨1⟩
    · let valuesLen : UInt256 :=
        uInt256OfByteArray
          (I.calldata.readBytes (((⟨4⟩ : UInt256) + revealValuesOffsetWord I).toNat) 32)
      have hvaluesLen :
          uInt256OfByteArray
            (I.calldata.readBytes (((⟨4⟩ : UInt256) + revealValuesOffsetWord I).toNat) 32) =
            valuesLen := rfl
      by_cases hvaluesLenMax : UInt256.gt valuesLen revealMaxU64 = ⟨1⟩
      · exact RD.blindAuctionRevealDecodeArray1713_lengthRevert
          rd1713v hvaluesStart hvaluesLen hvaluesLenMax (by simp)
      · have hvaluesLenMax0 : UInt256.gt valuesLen revealMaxU64 = ⟨0⟩ :=
          ugt_eq_zero_of_ne_one hvaluesLenMax
        by_cases hvaluesEnd :
            UInt256.gt
              ((((⟨4⟩ : UInt256) + revealValuesOffsetWord I) +
                UInt256.shiftLeft valuesLen ⟨5⟩) + ⟨32⟩)
              (UInt256.ofNat I.calldata.size) = ⟨1⟩
        · exact RD.blindAuctionRevealDecodeArray1713_endRevert
            rd1713v hvaluesStart hvaluesLen hvaluesLenMax0 hvaluesEnd (by simp)
        · have hvaluesEnd0 :
              UInt256.gt
                ((((⟨4⟩ : UInt256) + revealValuesOffsetWord I) +
                  UInt256.shiftLeft valuesLen ⟨5⟩) + ⟨32⟩)
                (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
            ugt_eq_zero_of_ne_one hvaluesEnd
          obtain ⟨_, _, rd1840⟩ :=
            RD.blindAuctionRevealDecodeArray1713 rd1713v hvaluesStart hvaluesLen
              hvaluesLenMax0 hvaluesEnd0 (by jump_dest) (by simp)
          by_cases hfakesGt : UInt256.gt (revealFakesOffsetWord I) revealMaxU64 = ⟨1⟩
          · exact blindAuctionRevealDecodeFakesOffset1840_reverts rd1840 hfakesGt
          · have hfakesGt0 :
                UInt256.gt (revealFakesOffsetWord I) revealMaxU64 = ⟨0⟩ :=
              ugt_eq_zero_of_ne_one hfakesGt
            obtain ⟨_, _, rd1713f⟩ :=
              blindAuctionRevealDecodeFakesCall1840_to_1713 rd1840 hfakesGt0
            by_cases hfakesStart :
                UInt256.slt (((⟨4⟩ : UInt256) + revealFakesOffsetWord I) + ⟨31⟩)
                  (UInt256.ofNat I.calldata.size) = ⟨1⟩
            · let fakesLen : UInt256 :=
                uInt256OfByteArray
                  (I.calldata.readBytes
                    (((⟨4⟩ : UInt256) + revealFakesOffsetWord I).toNat) 32)
              have hfakesLen :
                  uInt256OfByteArray
                    (I.calldata.readBytes
                      (((⟨4⟩ : UInt256) + revealFakesOffsetWord I).toNat) 32) =
                    fakesLen := rfl
              by_cases hfakesLenMax : UInt256.gt fakesLen revealMaxU64 = ⟨1⟩
              · exact RD.blindAuctionRevealDecodeArray1713_lengthRevert
                  rd1713f hfakesStart hfakesLen hfakesLenMax (by simp)
              · have hfakesLenMax0 : UInt256.gt fakesLen revealMaxU64 = ⟨0⟩ :=
                  ugt_eq_zero_of_ne_one hfakesLenMax
                by_cases hfakesEnd :
                    UInt256.gt
                      ((((⟨4⟩ : UInt256) + revealFakesOffsetWord I) +
                        UInt256.shiftLeft fakesLen ⟨5⟩) + ⟨32⟩)
                      (UInt256.ofNat I.calldata.size) = ⟨1⟩
                · exact RD.blindAuctionRevealDecodeArray1713_endRevert
                    rd1713f hfakesStart hfakesLen hfakesLenMax0 hfakesEnd (by simp)
                · have hfakesEnd0 :
                      UInt256.gt
                        ((((⟨4⟩ : UInt256) + revealFakesOffsetWord I) +
                          UInt256.shiftLeft fakesLen ⟨5⟩) + ⟨32⟩)
                        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
                    ugt_eq_zero_of_ne_one hfakesEnd
                  obtain ⟨_, _, rd1883⟩ :=
                    RD.blindAuctionRevealDecodeArray1713 rd1713f hfakesStart hfakesLen
                      hfakesLenMax0 hfakesEnd0 (by jump_dest) (by simp)
                  by_cases hsecretsGt :
                      UInt256.gt (revealSecretsOffsetWord I) revealMaxU64 = ⟨1⟩
                  · exact blindAuctionRevealDecodeSecretsOffset1883_reverts rd1883 hsecretsGt
                  · have hsecretsGt0 :
                        UInt256.gt (revealSecretsOffsetWord I) revealMaxU64 = ⟨0⟩ :=
                      ugt_eq_zero_of_ne_one hsecretsGt
                    obtain ⟨_, _, rd1713s⟩ :=
                      blindAuctionRevealDecodeSecretsCall1883_to_1713 rd1883 hsecretsGt0
                    by_cases hsecretsStart :
                        UInt256.slt
                          (((⟨4⟩ : UInt256) + revealSecretsOffsetWord I) + ⟨31⟩)
                          (UInt256.ofNat I.calldata.size) = ⟨1⟩
                    · let secretsLen : UInt256 :=
                        uInt256OfByteArray
                          (I.calldata.readBytes
                            (((⟨4⟩ : UInt256) + revealSecretsOffsetWord I).toNat) 32)
                      have hsecretsLen :
                          uInt256OfByteArray
                            (I.calldata.readBytes
                              (((⟨4⟩ : UInt256) + revealSecretsOffsetWord I).toNat) 32) =
                            secretsLen := rfl
                      by_cases hsecretsLenMax :
                          UInt256.gt secretsLen revealMaxU64 = ⟨1⟩
                      · exact RD.blindAuctionRevealDecodeArray1713_lengthRevert
                          rd1713s hsecretsStart hsecretsLen hsecretsLenMax (by simp)
                      · have hsecretsLenMax0 :
                            UInt256.gt secretsLen revealMaxU64 = ⟨0⟩ :=
                          ugt_eq_zero_of_ne_one hsecretsLenMax
                        by_cases hsecretsEnd :
                            UInt256.gt
                              ((((⟨4⟩ : UInt256) + revealSecretsOffsetWord I) +
                                UInt256.shiftLeft secretsLen ⟨5⟩) + ⟨32⟩)
                              (UInt256.ofNat I.calldata.size) = ⟨1⟩
                        · exact RD.blindAuctionRevealDecodeArray1713_endRevert
                            rd1713s hsecretsStart hsecretsLen hsecretsLenMax0 hsecretsEnd
                            (by simp)
                        · have hsecretsEnd0 :
                              UInt256.gt
                                ((((⟨4⟩ : UInt256) + revealSecretsOffsetWord I) +
                                  UInt256.shiftLeft secretsLen ⟨5⟩) + ⟨32⟩)
                                (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
                            ugt_eq_zero_of_ne_one hsecretsEnd
                          obtain ⟨callargs, hdecSome⟩ :=
                            scratch_blindAuctionDecode_reveal_some_of_guards
                              (I := I) (valuesLen := valuesLen) (fakesLen := fakesLen)
                              (secretsLen := secretsLen)
                              hheadSize hcalldataSign hvaluesGt0 hvaluesStart hvaluesLen
                              hvaluesLenMax0 hvaluesEnd0 hfakesGt0 hfakesStart hfakesLen
                              hfakesLenMax0 hfakesEnd0 hsecretsGt0 hsecretsStart hsecretsLen
                              hsecretsLenMax0 hsecretsEnd0
                          have hbad : (none : Option Store) = some callargs :=
                            hdecNone.symm.trans hdecSome
                          cases hbad
                    · have hsecretsStart0 :
                          UInt256.slt
                            (((⟨4⟩ : UInt256) + revealSecretsOffsetWord I) + ⟨31⟩)
                            (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
                        ba_slt_eq_zero_of_ne_one hsecretsStart
                      exact RD.blindAuctionRevealDecodeArray1713_startRevert rd1713s
                        hsecretsStart0 (by simp)
            · have hfakesStart0 :
                  UInt256.slt (((⟨4⟩ : UInt256) + revealFakesOffsetWord I) + ⟨31⟩)
                    (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
                ba_slt_eq_zero_of_ne_one hfakesStart
              exact RD.blindAuctionRevealDecodeArray1713_startRevert rd1713f hfakesStart0
                (by simp)
    · have hvaluesStart0 :
          UInt256.slt (((⟨4⟩ : UInt256) + revealValuesOffsetWord I) + ⟨31⟩)
            (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
        ba_slt_eq_zero_of_ne_one hvaluesStart
      exact RD.blindAuctionRevealDecodeArray1713_startRevert rd1713v hvaluesStart0 (by simp)

/-! ### Scratch placeBid source-side routine -/


end BlindAuction
