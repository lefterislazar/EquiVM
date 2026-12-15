import Reasoning.ABIViews
import Reasoning.Storage
import Reasoning.WordArithmetic
import Examples.BlindAuction.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}


open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace BlindAuction

end BlindAuction

end

namespace BlindAuction

/-! ## `bids(address,uint256)` calldata, storage, and source-body facts -/

abbrev bidsAddressWord (I : ExecutionEnv) : UInt256 := calldataWord I.calldata 4

abbrev bidsIndexWord (I : ExecutionEnv) : UInt256 := calldataWord I.calldata 36

abbrev bidsAddressValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (bidsAddressWord I).toNat)

abbrev bidsIndexValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (bidsIndexWord I).toNat)

abbrev bidsStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "a" (bidsAddressValue I)).insert "i" (bidsIndexValue I)

def bidsAddressKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (bidsAddressWord I).toNat)

def bidsIndexKey (I : ExecutionEnv) : KeyValue :=
  .int (Int.ofNat (bidsIndexWord I).toNat)

def bidsLengthSlot (I : ExecutionEnv) : UInt256 :=
  bidsBase (bidsAddressKey I)

def bidsElementSlot (I : ExecutionEnv) : UInt256 :=
  bidsElemSlot (bidsAddressKey I) (bidsIndexKey I)

def bidsDepositSlot (I : ExecutionEnv) : UInt256 :=
  bidsElementSlot I + ⟨1⟩

def bidsLengthWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (bidsLengthSlot I) ⟨0⟩)

def bidsBlindedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (bidsElementSlot I) ⟨0⟩)

def bidsDepositWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (bidsDepositSlot I) ⟨0⟩)

def bidsLengthCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (bidsLengthSlot I)

def bidsBlindedCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (bidsElementSlot I)

def bidsDepositCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (bidsDepositSlot I)

def bidsEvaledRef (I : ExecutionEnv) (field : Ident) : EvaledStorageRef :=
  { base := "bids",
    steps := [.mindex (bidsAddressKey I), .aindex (bidsIndexKey I), .field field] }


theorem bidsLengthSlot_spec (I : ExecutionEnv)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus) :
    bidsLengthSlot I =
      blindAuctionMappingSlot (bidsAddressWord I) ⟨4⟩ := by
  unfold bidsLengthSlot bidsBase bidsAddressKey blindAuctionMappingSlot
  rw [keyValueToWord_address_of_canonical (bidsAddressWord I) hcanon]

theorem bidsElementSlot_spec (I : ExecutionEnv)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus) :
    bidsElementSlot I =
      uInt256OfByteArray (KEC (UInt256.toByteArray (bidsLengthSlot I))) +
        UInt256.mul (bidsIndexWord I) ⟨2⟩ := by
  unfold bidsElementSlot bidsElemSlot bidsIndexKey
  rw [keyValueToWord_uint256, bidsLengthSlot]
  rw [show UInt256.ofNat ((bidsIndexWord I).toNat * 2) =
      UInt256.mul (bidsIndexWord I) ⟨2⟩ from by
        apply u256_inj
        show (Fin.ofNat UInt256.size ((bidsIndexWord I).toNat * 2)).val =
          ((bidsIndexWord I).val * (⟨2⟩ : UInt256).val).val
        rw [Fin.val_mul]
        rfl]

theorem bidsArrayLength (evm : EVM.State) (a : KeyValue) :
    blindAuctionConfig.storageBackend.length
      { base := "bids", steps := [.mindex a] }
      (.dynamicArray bidStructTy) evm =
      .ok (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (bidsBase a)).toNat := by
  change solidityStorageLength? blindAuctionStorageLayout
    { base := "bids", steps := [.mindex a] }
    (.dynamicArray bidStructTy) evm = _
  have hanchor : blindAuctionStorageLayout
      { base := "bids", steps := [.mindex a] } =
      some (.anchor (bidsBase a)) :=
    blindAuctionConfig_storage_bids_length a
  have hloc : solidityLengthLoc? blindAuctionStorageLayout
      { base := "bids", steps := [.mindex a] } =
      some (uint256Loc (bidsBase a)) := by
    simp [solidityLengthLoc?, solidityAnchor?, hanchor, solidityAnchorWordLoc, uint256Loc]
  simp only [solidityStorageLength?, solidityDynamicLength?, hloc,
    EvalResult.ofOption, EvalResult.bind, bind]
  rw [storageLocLoad_uint256]
  simp

theorem bidsArrayIndexInBounds_ok (evm : EVM.State) (I : ExecutionEnv)
    (hbound : (bidsIndexWord I).toNat < (bidsLengthCurrent evm I).toNat) :
    arrayIndexInBounds? blindAuctionConfig evm blindAuctionContract.storage "bids"
      [.mindex (bidsAddressKey I)] (bidsIndexKey I) = .ok () := by
  have hboundStorage :
      (bidsIndexWord I).toNat <
        UInt256.toNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (bidsBase (KeyValue.address (AccountAddress.ofNat (bidsAddressWord I).toNat)))) := by
    simpa [bidsLengthCurrent, bidsLengthSlot, bidsAddressKey] using hbound
  simp [arrayIndexInBounds?, storageTypeAt?, storageTypeStep?, blindAuctionContract,
    storageDecls, bidsIndexKey]
  rw [bidsArrayLength evm (bidsAddressKey I)]
  simp [bidsAddressKey, hboundStorage]

theorem bidsArrayIndexInBounds_revert (evm : EVM.State) (I : ExecutionEnv)
    (hbound : ¬ (bidsIndexWord I).toNat < (bidsLengthCurrent evm I).toNat) :
    arrayIndexInBounds? blindAuctionConfig evm blindAuctionContract.storage "bids"
      [.mindex (bidsAddressKey I)] (bidsIndexKey I) = .revert := by
  have hboundStorage :
      ¬ (bidsIndexWord I).toNat <
        UInt256.toNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (bidsBase (KeyValue.address (AccountAddress.ofNat (bidsAddressWord I).toNat)))) := by
    simpa [bidsLengthCurrent, bidsLengthSlot, bidsAddressKey] using hbound
  have hleStorage :
      UInt256.toNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (bidsBase (KeyValue.address (AccountAddress.ofNat (bidsAddressWord I).toNat)))) ≤
        (bidsIndexWord I).toNat :=
    Nat.le_of_not_gt hboundStorage
  simp [arrayIndexInBounds?, storageTypeAt?, storageTypeStep?, blindAuctionContract,
    storageDecls, bidsIndexKey]
  rw [bidsArrayLength evm (bidsAddressKey I)]
  simp [bidsAddressKey, hboundStorage]

theorem evalStorageRef_bidsField_ok (evm : EVM.State) (I : ExecutionEnv) (field : Ident)
    (hbound : (bidsIndexWord I).toNat < (bidsLengthCurrent evm I).toNat) :
    evalStorageRef blindAuctionConfig { contract := blindAuctionContract, locals := bidsStore I } evm
      (bidF (.var "a") (.var "i") field) = .ok (bidsEvaledRef I field) := by
  have hboundsOk := bidsArrayIndexInBounds_ok evm I hbound
  have hboundsOk' :
      arrayIndexInBounds? blindAuctionConfig evm blindAuctionContract.storage "bids"
        [EvaledStorageRefStep.mindex
          (KeyValue.address (AccountAddress.ofNat (bidsAddressWord I).toNat))]
        (KeyValue.int (Int.ofNat (bidsIndexWord I).toNat)) = .ok () := by
    simpa [bidsAddressKey, bidsIndexKey] using hboundsOk
  have ha :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := bidsStore I } evm
        (.var "a") = .ok (bidsAddressValue I) := by
    rw [evalExpr?]
    simp only [bidsStore, EvalResult.ofOption]
    rw [store_get_ne _ (bidsIndexValue I) (by decide), store_get_self]
  have hi :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := bidsStore I } evm
        (.var "i") = .ok (bidsIndexValue I) := by
    rw [evalExpr?]
    simp only [bidsStore, EvalResult.ofOption]
    rw [store_get_self]
  simp only [bidF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    ha, hi, bidsAddressValue, bidsIndexValue, bidsAddressKey, bidsIndexKey, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hboundsOk']
  simp [bidsEvaledRef, bidsAddressKey, bidsIndexKey]

theorem evalStorageRef_bidsField_oob (evm : EVM.State) (I : ExecutionEnv) (field : Ident)
    (hbound : ¬ (bidsIndexWord I).toNat < (bidsLengthCurrent evm I).toNat) :
    evalStorageRef blindAuctionConfig { contract := blindAuctionContract, locals := bidsStore I } evm
      (bidF (.var "a") (.var "i") field) = .revert := by
  have hboundsRevert := bidsArrayIndexInBounds_revert evm I hbound
  have hboundsRevert' :
      arrayIndexInBounds? blindAuctionConfig evm blindAuctionContract.storage "bids"
        [EvaledStorageRefStep.mindex
          (KeyValue.address (AccountAddress.ofNat (bidsAddressWord I).toNat))]
        (KeyValue.int (Int.ofNat (bidsIndexWord I).toNat)) = .revert := by
    simpa [bidsAddressKey, bidsIndexKey] using hboundsRevert
  have ha :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := bidsStore I } evm
        (.var "a") = .ok (bidsAddressValue I) := by
    rw [evalExpr?]
    simp only [bidsStore, EvalResult.ofOption]
    rw [store_get_ne _ (bidsIndexValue I) (by decide), store_get_self]
  have hi :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := bidsStore I } evm
        (.var "i") = .ok (bidsIndexValue I) := by
    rw [evalExpr?]
    simp only [bidsStore, EvalResult.ofOption]
    rw [store_get_self]
  simp only [bidF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    ha, hi, bidsAddressValue, bidsIndexValue, bidsAddressKey, bidsIndexKey, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hboundsRevert']

theorem blindAuctionBidsBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound : (bidsIndexWord I).toNat < (bidsLengthCurrent evm I).toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm (bidsStore I) bidsGetter.body
      (.returned { contract := blindAuctionContract, locals := bidsStore I } evm
        (some  [
          .fixedBytes ⟨31, by decide⟩
            (EVM.Word.toBytesBE (bidsBlindedCurrent evm I)),
          .int (Int.ofNat (bidsDepositCurrent evm I).toNat)])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).run <|
      ExecBlock.consReturn <| ExecStmt.return (by
      have hbaseBlinded :
          (bidsStore I).get? (bidF (.var "a") (.var "i") "blindedBid").base = none := by
        simp [bidsStore, bidF]
      have hbaseDeposit :
          (bidsStore I).get? (bidF (.var "a") (.var "i") "deposit").base = none := by
        simp [bidsStore, bidF]
      have htyBlinded :
          storageTypeAt? blindAuctionContract.storage (bidsEvaledRef I "blindedBid") =
            some (.elem (.bytes ⟨31, by decide⟩)) := by
        simp [storageTypeAt?, storageTypeStep?, bidsEvaledRef, blindAuctionContract,
          storageDecls, bidStructTy, bytes32St]
      have htyDeposit :
          storageTypeAt? blindAuctionContract.storage (bidsEvaledRef I "deposit") =
            some (.elem (.int uint256Int)) := by
        simp [storageTypeAt?, storageTypeStep?, bidsEvaledRef, blindAuctionContract,
          storageDecls, bidStructTy, uint256St]
      have hlocBlinded :
          blindAuctionConfig.storageBackend.locate? (bidsEvaledRef I "blindedBid") =
            some (.leaf (blindAuctionBytes32Loc (bidsElementSlot I))) := by
        simp [bidsEvaledRef, bidsElementSlot]
      have hlocDeposit :
          blindAuctionConfig.storageBackend.locate? (bidsEvaledRef I "deposit") =
            some (.leaf (blindAuctionUint256Loc (bidsDepositSlot I))) := by
        simp [bidsEvaledRef, bidsDepositSlot, bidsElementSlot]
      have hloadBlinded :
          storageLocLoad evm (blindAuctionBytes32Loc (bidsElementSlot I)) =
            .fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE (bidsBlindedCurrent evm I)) := by
        simpa [bidsBlindedCurrent] using!
          storageLocLoad_bytes32 evm (bidsElementSlot I)
      have hloadDeposit :
          storageLocLoad evm (blindAuctionUint256Loc (bidsDepositSlot I)) =
            .int (Int.ofNat (bidsDepositCurrent evm I).toNat) := by
        simpa [bidsDepositCurrent, show blindAuctionUint256Loc = uint256Loc from rfl] using
          storageLocLoad_uint256 evm (bidsDepositSlot I)
      simp only [Stele.evalExprs?.eq_def,
        evalExpr_storage_scalar (hbackend := rfl) (t := .bytes ⟨31, by decide⟩) (hbase := hbaseBlinded)
          (her := evalStorageRef_bidsField_ok evm I "blindedBid" hbound)
          (hty := htyBlinded) (hloc := hlocBlinded),
        evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbaseDeposit)
          (her := evalStorageRef_bidsField_ok evm I "deposit" hbound)
          (hty := htyDeposit) (hloc := hlocDeposit),
        EvalResult.bind, bind, pure, hloadBlinded, hloadDeposit,
        bidsBlindedCurrent, bidsDepositCurrent])

theorem blindAuctionBidsBodyReverts_oob (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound : ¬ (bidsIndexWord I).toNat < (bidsLengthCurrent evm I).toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm (bidsStore I) bidsGetter.body
      .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).run
      (ExecBlock.consRevert (ExecStmt.returnRevert (by
        have hbaseGet :
            (bidsStore I)[(bidF (.var "a") (.var "i") "blindedBid").base]? = none := by
          simp [bidsStore, bidF]
        have herBlindedRevert :
            evalStorageRef blindAuctionConfig
              { contract := blindAuctionContract, locals := bidsStore I } evm
              (bidF (.var "a") (.var "i") "blindedBid") = .revert :=
          evalStorageRef_bidsField_oob evm I "blindedBid" hbound
        simp [evalExpr?, Stele.evalExprs?.eq_def, resolveStorageRef?, hbaseGet, herBlindedRevert,
          EvalResult.bind, bind])))


/-! ## EVM scratch memory for the two-key getter -/

def bidsBaseSlotMem : ByteArray :=
  (UInt256.toByteArray (⟨4⟩ : UInt256)).write 0 solcFreePtrMem 32 32

def bidsHashMem (a : UInt256) : ByteArray :=
  (UInt256.toByteArray a).write 0 bidsBaseSlotMem 0 32

def bidsArrayDataMem (a base : UInt256) : ByteArray :=
  (UInt256.toByteArray base).write 0 (bidsHashMem a) 0 32

def bidsReturnBlindedMem (a base blinded : UInt256) : ByteArray :=
  (UInt256.toByteArray blinded).write 0 (bidsArrayDataMem a base) 128 32

def bidsReturnMem (a base blinded deposit : UInt256) : ByteArray :=
  (UInt256.toByteArray deposit).write 0 (bidsReturnBlindedMem a base blinded) 160 32

theorem bidsBaseSlotMem_size : bidsBaseSlotMem.size = 96 := by
  unfold bidsBaseSlotMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem bidsHashMem_size (a : UInt256) : (bidsHashMem a).size = 96 := by
  unfold bidsHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [bidsBaseSlotMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, bidsBaseSlotMem_size, toByteArray_size]
  omega

theorem bidsArrayDataMem_size (a base : UInt256) : (bidsArrayDataMem a base).size = 96 := by
  unfold bidsArrayDataMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [bidsHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, bidsHashMem_size, toByteArray_size]
  omega

theorem bidsBaseSlotMem_read32 :
    bidsBaseSlotMem.readWithPadding 32 32 = UInt256.toByteArray (⟨4⟩ : UInt256) := by
  unfold bidsBaseSlotMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    show (UInt256.toByteArray (⟨4⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨4⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (⟨4⟩ : UInt256)).size ≤ 32
          rw [toByteArray_size])]

theorem bidsBaseSlotMem_read64 :
    bidsBaseSlotMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold bidsBaseSlotMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega) (by omega)
      (by rw [solcFreePtrMem_size]),
    solcFreePtrMem_read64]

theorem bidsHashMem_read64 (a : UInt256) :
    (bidsHashMem a).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold bidsHashMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [bidsBaseSlotMem_size]; omega) (by omega)
      (by rw [bidsBaseSlotMem_size]),
    bidsBaseSlotMem_read64]

theorem bidsHashMem_read0_64 (a : UInt256) :
    (bidsHashMem a).readWithPadding 0 64 =
      UInt256.toByteArray a ++ UInt256.toByteArray (⟨4⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
    (by rw [bidsHashMem_size]; omega)]
  unfold bidsHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size])
      (by rw [bidsBaseSlotMem_size]; omega)]
  have hempty : bidsBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have hkeyFull : (UInt256.toByteArray a).extract 0 32 = UInt256.toByteArray a := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray a).size ≤ 32
      rw [toByteArray_size])
  rw [hempty, empty_append, hkeyFull]
  rw [extract_append_span (UInt256.toByteArray a)
      (bidsBaseSlotMem.extract 32 bidsBaseSlotMem.size) 0 64
      (by omega) (by rw [toByteArray_size]; omega)]
  rw [show (UInt256.toByteArray a).extract 0 (UInt256.toByteArray a).size =
      UInt256.toByteArray a by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      show (UInt256.toByteArray a).data.size ≤ (UInt256.toByteArray a).size
      rfl)]
  have htail :
      (bidsBaseSlotMem.extract 32 bidsBaseSlotMem.size).extract 0
          (64 - (UInt256.toByteArray a).size) =
        UInt256.toByteArray (⟨4⟩ : UInt256) := by
    rw [toByteArray_size]
    rw [extract_extract_BA]
    rw [show 32 + 0 = 32 by norm_num]
    rw [show min (32 + 32) bidsBaseSlotMem.size = 64 by
      rw [bidsBaseSlotMem_size]; norm_num]
    rw [← readWithPadding_eq_extract bidsBaseSlotMem 32
      (by rw [bidsBaseSlotMem_size]; omega)]
    exact bidsBaseSlotMem_read32
  rw [htail]

theorem bidsMappingBaseKeccak (I : ExecutionEnv)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((bidsHashMem (bidsAddressWord I)).readWithPadding 0 64)))
      = bidsLengthSlot I := by
  rw [bidsHashMem_read0_64, bidsLengthSlot_spec I hcanon]
  exact keccakSlot_eq _

theorem bidsArrayDataMem_read0 (a base : UInt256) :
    (bidsArrayDataMem a base).readWithPadding 0 32 = UInt256.toByteArray base := by
  unfold bidsArrayDataMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray base).extract 0 32 = UInt256.toByteArray base from by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray base).size ≤ 32
        rw [toByteArray_size])]

theorem bidsArrayDataMem_read64 (a base : UInt256) :
    (bidsArrayDataMem a base).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold bidsArrayDataMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [bidsHashMem_size]; omega) (by omega)
      (by rw [bidsHashMem_size]),
    bidsHashMem_read64]

theorem bidsArrayDataMem_mload64 (a base : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (bidsArrayDataMem a base).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((bidsArrayDataMem a base).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [bidsArrayDataMem_size]; decide)
    (bidsArrayDataMem_read64 a base)

theorem bidsArrayDataKeccak (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((bidsArrayDataMem (bidsAddressWord I) (bidsLengthSlot I)).readWithPadding 0 32)))
      = uInt256OfByteArray (KEC (UInt256.toByteArray (bidsLengthSlot I))) := by
  rw [bidsArrayDataMem_read0]
  exact keccakSlot_eq _

theorem bidsReturnBlindedMem_size (a base blinded : UInt256) :
    (bidsReturnBlindedMem a base blinded).size = 160 := by
  unfold bidsReturnBlindedMem
  rw [toByteArray_write_eq _ _ _ (by rw [bidsArrayDataMem_size]; omega)
      (by rw [bidsArrayDataMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, bidsArrayDataMem_size, ByteArray_zeroes_size,
    show 128 - 96 = 32 from by norm_num,
    toByteArray_size]

theorem bidsReturnMem_size (a base blinded deposit : UInt256) :
    (bidsReturnMem a base blinded deposit).size = 192 := by
  unfold bidsReturnMem
  rw [toByteArray_write_eq _ _ _ (by rw [bidsReturnBlindedMem_size])
      (by rw [bidsReturnBlindedMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, bidsReturnBlindedMem_size,
    ByteArray_zeroes_size,
    show 160 - 160 = 0 from by norm_num,
    toByteArray_size]

theorem bidsReturnBlindedMem_read64 (a base blinded : UInt256) :
    (bidsReturnBlindedMem a base blinded).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold bidsReturnBlindedMem
  rw [toByteArray_write_eq _ _ _ (by rw [bidsArrayDataMem_size]; omega)
      (by rw [bidsArrayDataMem_size]; exact lt_usize _ (by norm_num))]
  rw [ByteArray.append_assoc]
  rw [readWithPadding_eq_extract' _ 64 32 (by norm_num) (by norm_num) (by
    rw [ByteArray.size_append, bidsArrayDataMem_size, ByteArray.size_append,
      ByteArray_zeroes_size,
      show 128 - 96 = 32 from by norm_num,
      toByteArray_size]
    omega)]
  rw [extract_append_left (bidsArrayDataMem a base)
      (ByteArray.zeroes (128 - (bidsArrayDataMem a base).size) ++
        UInt256.toByteArray blinded)
      64 96 (by rw [bidsArrayDataMem_size])]
  rw [← readWithPadding_eq_extract' (bidsArrayDataMem a base) 64 32
      (by norm_num) (by norm_num) (by rw [bidsArrayDataMem_size])]
  exact bidsArrayDataMem_read64 a base

theorem bidsReturnMem_read64 (a base blinded deposit : UInt256) :
    (bidsReturnMem a base blinded deposit).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold bidsReturnMem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
      (by rw [bidsReturnBlindedMem_size]) (by omega)]
  exact bidsReturnBlindedMem_read64 a base blinded

theorem bidsReturnMem_mload64 (a base blinded deposit : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (bidsReturnMem a base blinded deposit).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((bidsReturnMem a base blinded deposit).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [bidsReturnMem_size]; decide)
    (bidsReturnMem_read64 a base blinded deposit)

theorem bidsReturnMem_read128_64 (a base blinded deposit : UInt256) :
    (bidsReturnMem a base blinded deposit).readWithPadding 128 64 =
      UInt256.toByteArray blinded ++ UInt256.toByteArray deposit := by
  rw [readWithPadding_eq_extract' _ 128 64 (by norm_num) (by norm_num)
      (by rw [bidsReturnMem_size])]
  unfold bidsReturnMem
  rw [toByteArray_write_eq _ _ _ (by rw [bidsReturnBlindedMem_size])
      (by rw [bidsReturnBlindedMem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_span
      (bidsReturnBlindedMem a base blinded ++
        ByteArray.zeroes (160 - (bidsReturnBlindedMem a base blinded).size))
      (UInt256.toByteArray deposit) 128 192 (by
        rw [ByteArray.size_append, bidsReturnBlindedMem_size, ByteArray_zeroes_size,
          show 160 - 160 = 0 from by norm_num]
        omega) (by
        rw [ByteArray.size_append, bidsReturnBlindedMem_size, ByteArray_zeroes_size,
          show 160 - 160 = 0 from by norm_num]
        omega)]
  rw [ByteArray.size_append, bidsReturnBlindedMem_size, ByteArray_zeroes_size,
    show 160 - 160 = 0 from by norm_num]
  rw [show ByteArray.zeroes 0 = ByteArray.empty by
      exact zeroes_zero (n := 0) (by rfl)]
  rw [ByteArray.append_empty]
  unfold bidsReturnBlindedMem
  rw [toByteArray_write_eq _ _ _ (by rw [bidsArrayDataMem_size]; omega)
      (by rw [bidsArrayDataMem_size]; exact lt_usize _ (by norm_num))]
  rw [show ByteArray.zeroes (128 - (bidsArrayDataMem a base).size) =
      ByteArray.zeroes 32 by rw [bidsArrayDataMem_size]]
  rw [extract_append_right_window
      (bidsArrayDataMem a base ++ ByteArray.zeroes 32)
      (UInt256.toByteArray blinded) 128 160 (by
        rw [ByteArray.size_append, bidsArrayDataMem_size, ByteArray_zeroes_size,
          show 32 = 32 from by norm_num])]
  rw [ByteArray.size_append, bidsArrayDataMem_size, ByteArray_zeroes_size,
    show 128 - 96 = 32 from by norm_num]
  norm_num
  have hblindedFull : (UInt256.toByteArray blinded).extract 0 32 =
      UInt256.toByteArray blinded := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray blinded).size ≤ 32
      rw [toByteArray_size])
  have hdepositFull : (UInt256.toByteArray deposit).extract 0 32 =
      UInt256.toByteArray deposit := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray deposit).size ≤ 32
      rw [toByteArray_size])
  rw [hblindedFull, hdepositFull]


/-! ## EVM trace and ABI dispatch/decode bridge -/

theorem blindAuctionBidsSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x01, 0x49, 0x5c, 0x1c]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x01, 0x49, 0x5c, 0x1c]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_bids {cd : ByteArray}
    (hsel : ((⟨#[0x01, 0x49, 0x5c, 0x1c]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some bidsGetter := by
  have hcd : cd.extract 0 4 = (⟨#[0x01, 0x49, 0x5c, 0x1c]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition, withdrawTransition, auctionEndTransition,
      beneficiaryGetter, biddingEndGetter, revealEndGetter, endedGetter,
      highestBidderGetter, highestBidGetter])
    (post := []) rfl rfl ?_ (by rw [selectorOf, blindAuctionBidsSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionWithdrawSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionAuctionEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionBeneficiarySelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionBiddingEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionEndedSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionHighestBidderSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionHighestBidSelectorBytes, hcd]; decide

theorem blindAuctionDecode_bids_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus) :
    decodeCalldata (bidsGetter.params.map Param.name)
      (transitionSignature bidsGetter).paramTypes I.calldata = some (bidsStore I) := by
  show decodeCalldata ["a", "i"] [addr, uint256] I.calldata = some (bidsStore I)
  simpa [bidsStore, bidsAddressValue, bidsIndexValue, bidsAddressWord, bidsIndexWord, addr,
    uint256, abiUInt256, calldataWord] using!
    decodeCalldata_addr_uint256_ok (cd := I.calldata) (x := "a") (y := "i")
      hsz68 hbig hcanon

theorem blindAuctionDecode_bids_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (bidsGetter.params.map Param.name)
      (transitionSignature bidsGetter).paramTypes I.calldata = none := by
  show decodeCalldata ["a", "i"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256] using!
    decodeCalldata_addr_uint256_none_short (cd := I.calldata) (x := "a") (y := "i")
      hsz4 hshort

theorem blindAuctionDecode_bids_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (bidsAddressWord I).toNat < EVM.addressModulus) :
    decodeCalldata (bidsGetter.params.map Param.name)
      (transitionSignature bidsGetter).paramTypes I.calldata = none := by
  show decodeCalldata ["a", "i"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, bidsAddressWord, calldataWord] using!
    decodeCalldata_addr_uint256_none_noncanon (cd := I.calldata) (x := "a") (y := "i")
      hsz68 hbig hnc

theorem blindAuctionDecode_bids_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (bidsGetter.params.map Param.name)
      (transitionSignature bidsGetter).paramTypes I.calldata = none := by
  show decodeCalldata ["a", "i"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256] using!
    decodeCalldata_addr_uint256_none_huge (cd := I.calldata) (x := "a") (y := "i") hbig

open blindAuctionBlocks in
theorem blindAuctionBidsX_callvalue_ne {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact blindAuction_block_166 (by rd_stack)
    (blindAuction_block_158_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

open blindAuctionBlocks in
theorem blindAuctionBidsX_toDecoder {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork blindAuctionBytecode I g (initState σ g A I) ⟨1660⟩
      [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨184⟩, ⟨189⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := blindAuction_block_158_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact ⟨_, _, blindAuction_block_169 (by rd_stack) r1⟩

open blindAuctionBlocks in
theorem blindAuctionBidsX_decoded {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩) (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork blindAuctionBytecode I g (initState σ g A I) ⟨510⟩
      [bidsIndexWord I, bidsAddressWord I, ⟨189⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  have hclean : UInt256.eq (bidsAddressWord I) (UInt256.land (bidsAddressWord I) solcAddrMask) =
      ⟨1⟩ :=
    solcAddrCanon_eq hcanon
  have hclean' : UInt256.eq
        (uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ : UInt256).toNat 32))
        (UInt256.land
          (uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ : UInt256).toNat 32))
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)) = ⟨1⟩ := by
    simpa [bidsAddressWord, calldataWord, solcAddrMask] using! hclean
  obtain ⟨_, _, r0⟩ := blindAuctionBidsX_toDecoder (σ := σ) (A := A) (g := g) hwv hreach
  have r1 := blindAuction_block_1660_taken (by rd_stack) (by erw [hslt]; decide) r0
  have r2 := blindAuction_block_1677_taken (by rd_stack) (by erw [hclean']; decide) r1
  have r3 := blindAuction_block_184 (by rd_stack) (blindAuction_block_1699 (by rd_stack)
    (by jump_dest) r2)
  exact ⟨_, _, r3.baCast (by simp only [rd_block]; rfl) rfl rfl rfl⟩

open blindAuctionBlocks in
theorem blindAuctionBidsX_decodeRevert_short {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩) (hsz4 : 4 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size) (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_64 hsz4 hshort hsize
  obtain ⟨_, _, r0⟩ := blindAuctionBidsX_toDecoder (σ := σ) (A := A) (g := g) hwv hreach
  exact blindAuction_block_1674 (by rd_stack)
    (blindAuction_block_1660_fallthrough (by rd_stack) (by erw [hslt]; decide) r0)

open blindAuctionBlocks in
theorem blindAuctionBidsX_decodeRevert_huge {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_64 hbig hsize
  obtain ⟨_, _, r0⟩ := blindAuctionBidsX_toDecoder (σ := σ) (A := A) (g := g) hwv hreach
  exact blindAuction_block_1674 (by rd_stack)
    (blindAuction_block_1660_fallthrough (by rd_stack) (by erw [hslt]; decide) r0)

open blindAuctionBlocks in
theorem blindAuctionBidsX_decodeRevert_noncanon {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩) (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (bidsAddressWord I) (UInt256.land (bidsAddressWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  have hnc' : UInt256.eq
        (uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ : UInt256).toNat 32))
        (UInt256.land
          (uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ : UInt256).toNat 32))
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)) = ⟨0⟩ := by
    simpa [bidsAddressWord, calldataWord, solcAddrMask] using! hnc
  obtain ⟨_, _, r0⟩ := blindAuctionBidsX_toDecoder (σ := σ) (A := A) (g := g) hwv hreach
  have r1 := blindAuction_block_1660_taken (by rd_stack) (by erw [hslt]; decide) r0
  exact blindAuction_block_1696 (by rd_stack)
    (blindAuction_block_1677_fallthrough (by rd_stack) (by erw [hnc']; rfl) r1)

theorem bidsHashKeccak (I : ExecutionEnv)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus) :
    keccakWord ⟨0⟩ (UInt256.ofNat 64) ((bidsAddressWord I).toByteArray.write 0
      ((UInt256.ofNat 4).toByteArray.write 0 solcFreePtrMem (UInt256.ofNat 32).toNat 32)
      (⟨0⟩ : UInt256).toNat 32) = bidsLengthSlot I :=
  bidsMappingBaseKeccak I hcanon

theorem bidsLengthWord_lt (σ : AccountMap) (I : ExecutionEnv) (v : UInt256)
    (h : UInt256.lt (bidsIndexWord I) (bidsLengthWord σ I) = v) :
    UInt256.lt (bidsIndexWord I)
      (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun ac => ac.storage.getD (bidsLengthSlot I) (⟨0⟩ : UInt256))) = v := h

theorem memLoad64_bidsArrayDataMem (a base : UInt256) :
    memLoad (UInt256.ofNat 64) (bidsArrayDataMem a base) = ⟨128⟩ :=
  bidsArrayDataMem_mload64 a base

theorem memLoad64_bidsReturnMem (a base blinded deposit : UInt256) :
    memLoad (UInt256.ofNat 64) (bidsReturnMem a base blinded deposit) = ⟨128⟩ :=
  bidsReturnMem_mload64 a base blinded deposit

set_option maxHeartbeats 700000 in
open blindAuctionBlocks in
theorem blindAuctionBidsX_ok {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩) (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus)
    (hbound : (bidsIndexWord I).toNat < (bidsLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork blindAuctionBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (bidsBlindedWord σ I) ++ UInt256.toByteArray (bidsDepositWord σ I)) := by
  obtain ⟨_, _, r0⟩ := blindAuctionBidsX_decoded
    (σ := σ) (A := A) (g := g) hwv hsz68 hsize hszhi hcanon hreach
  have hk := bidsHashKeccak I hcanon
  have hdata : keccakWord ⟨0⟩ (UInt256.ofNat 32) ((bidsLengthSlot I).toByteArray.write 0
      ((bidsAddressWord I).toByteArray.write 0
        ((UInt256.ofNat 4).toByteArray.write 0 solcFreePtrMem (UInt256.ofNat 32).toNat 32)
        (⟨0⟩ : UInt256).toNat 32) (⟨0⟩ : UInt256).toNat 32) =
      uInt256OfByteArray (KEC (UInt256.toByteArray (bidsLengthSlot I))) := bidsArrayDataKeccak I
  have hElemSlotR :
      UInt256.mul (bidsIndexWord I) (UInt256.ofNat 2) +
        uInt256OfByteArray (KEC (UInt256.toByteArray (bidsLengthSlot I))) =
        bidsElementSlot I := by
    rw [u256_add_comm, bidsElementSlot_spec I hcanon]; rfl
  obtain ⟨_, _, r1⟩ := blindAuction_block_510_taken (by rd_stack)
    (by rw [hk, bidsLengthWord_lt σ I _ (ult_one hbound)]; decide) r0
  simp only [rd_block, hk] at r1
  obtain ⟨_, _, r2⟩ := blindAuction_block_535 (by rd_stack) (by jump_dest) r1
  have r2 := r2.baCast (stk' := [bidsDepositWord σ I, bidsBlindedWord σ I, ⟨189⟩,
      blindAuctionSelWord I])
    (mem' := bidsArrayDataMem (bidsAddressWord I) (bidsLengthSlot I))
    (by simp only [rd_block]; rw [hdata, hElemSlotR]; rfl) rfl rfl rfl
  have r3 := blindAuction_block_189 (by rd_stack) r2
  simp only [rd_block, memLoad64_bidsArrayDataMem] at r3
  have r3 := r3.baCast (stk' := [UInt256.ofNat 64 + ⟨128⟩, ⟨189⟩, blindAuctionSelWord I])
    (mem' := bidsReturnMem (bidsAddressWord I) (bidsLengthSlot I) (bidsBlindedWord σ I)
      (bidsDepositWord σ I)) rfl rfl rfl rfl
  have r4 := blindAuction_block_206 (by rd_stack) r3
  rwa [memLoad64_bidsReturnMem, show (⟨128⟩ : UInt256).toNat = 128 from rfl,
    show (UInt256.sub (UInt256.ofNat 64 + ⟨128⟩) ⟨128⟩).toNat = 64 from by decide,
    bidsReturnMem_read128_64] at r4

open blindAuctionBlocks in
theorem blindAuctionBidsX_oob {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩) (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (bidsAddressWord I).toNat < EVM.addressModulus)
    (hbound : ¬ (bidsIndexWord I).toNat < (bidsLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ g A I) ⟨158⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := blindAuctionBidsX_decoded
    (σ := σ) (A := A) (g := g) hwv hsz68 hsize hszhi hcanon hreach
  have hk := bidsHashKeccak I hcanon
  obtain ⟨_, _, r1⟩ := blindAuction_block_510_fallthrough (by rd_stack)
    (by rw [hk]; exact bidsLengthWord_lt σ I _ (ult_zero (by omega))) r0
  exact blindAuction_block_532 (by rd_stack) r1

/-- `bids(address,uint256)` getter body (pc 158) refines its transition. -/
theorem blindAuctionBidsBodyCore {σ A I} {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x01, 0x49, 0x5c, 0x1c]⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨158⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C)
 :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by

  have hsz4 := blindAuctionBidsSelector_size hsel
  have hd := blindAuctionDispatch_bids (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (bidsAddressWord I).toNat < EVM.addressModulus
      · have hdec := blindAuctionDecode_bids_ok (I := I) hsz68 hbig hcanon
        by_cases hwv : I.weiValue = ⟨0⟩
        · have hlen :
              bidsLengthCurrent
                  (initState σ (Sat256.ofUInt256 g) A I) I =
                bidsLengthWord σ I := by
            simp [bidsLengthCurrent, bidsLengthWord, initState, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]
          by_cases hbound : (bidsIndexWord I).toNat < (bidsLengthWord σ I).toNat
          · have hbody := blindAuctionBidsBodyReturns (fork := fork)
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
              (by rw [hlen]; exact hbound)
            exact (blindAuctionBidsX_ok (g := Sat256.ofUInt256 g) hwv hsz68 hsize hbig
                hcanon hbound hreach)
              |>.reEquivExecutionGen hcode hd hdec hbody
                (by rfl)
                (returnEquiv.returned rfl
                  (bytes32Uint256ReturnEncoding' (bidsBlindedWord σ I)
                    (bidsDepositWord σ I)))
          · have hbody := blindAuctionBidsBodyReverts_oob (fork := fork)
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
              (by rw [hlen]; exact hbound)
            exact (blindAuctionBidsX_oob (g := Sat256.ofUInt256 g) hwv hsz68 hsize hbig
                hcanon hbound hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hbody :
              ExecTransitionBody fork blindAuctionConfig blindAuctionContract
                (initState σ (Sat256.ofUInt256 g) A I) (bidsStore I)
                bidsGetter.body .reverted := by
            simpa [bidsGetter, initState] using
              (bodyReverts_nonPayable (cfg := blindAuctionConfig) (contract := blindAuctionContract)
                (evm := initState σ (Sat256.ofUInt256 g) A I)
                (locals := bidsStore I)
                (rest := [.return  [
                  .storage (bidF (.var "a") (.var "i") "blindedBid"),
                  .storage (bidF (.var "a") (.var "i") "deposit")]])
                (by simp only [initState]; exact hwv))
          exact (blindAuctionBidsX_callvalue_ne (g := Sat256.ofUInt256 g) hreach hwv)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := blindAuctionDecode_bids_none_noncanon (I := I) hsz68 hbig hcanon
        by_cases hwv : I.weiValue = ⟨0⟩
        · have hnc :
              UInt256.eq (bidsAddressWord I)
                  (UInt256.land (bidsAddressWord I) solcAddrMask) = ⟨0⟩ := by
            exact uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
          exact (blindAuctionBidsX_decodeRevert_noncanon (g := Sat256.ofUInt256 g)
              hwv hsz68 hsize hbig hnc hreach)
            |>.reEquivDecodingFailed hcode hd hdec
        · exact (blindAuctionBidsX_callvalue_ne (g := Sat256.ofUInt256 g) hreach hwv)
            |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := blindAuctionDecode_bids_none_huge (I := I) hbigge
      by_cases hwv : I.weiValue = ⟨0⟩
      · exact (blindAuctionBidsX_decodeRevert_huge (g := Sat256.ofUInt256 g) hwv hsize
            hbigge hreach)
          |>.reEquivDecodingFailed hcode hd hdec
      · exact (blindAuctionBidsX_callvalue_ne (g := Sat256.ofUInt256 g) hreach hwv)
          |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := blindAuctionDecode_bids_none_short (I := I) hsz4 hshort
    by_cases hwv : I.weiValue = ⟨0⟩
    · exact (blindAuctionBidsX_decodeRevert_short (g := Sat256.ofUInt256 g) hwv hsz4 hsize
          hshort hreach)
        |>.reEquivDecodingFailed hcode hd hdec
    · exact (blindAuctionBidsX_callvalue_ne (g := Sat256.ofUInt256 g) hreach hwv)
        |>.reEquivDecodingFailed hcode hd hdec

end BlindAuction
