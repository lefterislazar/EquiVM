import Reasoning.Storage
import Reasoning.WordArithmetic
import Examples.Ballot.Common
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}


open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Ballot

/-! ## `voters(address)` getter -/

abbrev votersArgWord (I : ExecutionEnv) : UInt256 := calldataWord I.calldata 4

abbrev votersArgValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (votersArgWord I).toNat)

abbrev votersStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "a" (votersArgValue I)

def votersEvaledRef (I : ExecutionEnv) (field : Ident) : EvaledStorageRef :=
  { base := "voters",
    steps := [.mindex (.address (AccountAddress.ofNat (votersArgWord I).toNat)), .field field] }

theorem evalStorageRef_votersField (evm : EVM.State) (I : ExecutionEnv) (field : Ident) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := votersStore I } evm
      (voterF (.var "a") field) = .ok (votersEvaledRef I field) := by
  simp [evalStorageRef, evalStorageRefStep, voterF, votersEvaledRef, votersStore,
    votersArgValue, valueToKey?, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr?]

def votersBaseSlot (I : ExecutionEnv) : UInt256 :=
  voterBase (.address (AccountAddress.ofNat (votersArgWord I).toNat))

def votersPackedSlot (I : ExecutionEnv) : UInt256 := votersBaseSlot I + ⟨1⟩

def votersVoteSlot (I : ExecutionEnv) : UInt256 := votersBaseSlot I + ⟨2⟩

def votersWeightWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (votersBaseSlot I) ⟨0⟩)

def votersPackedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (votersPackedSlot I) ⟨0⟩)

def votersVoteWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (votersVoteSlot I) ⟨0⟩)

def votersVotedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (votersPackedWord σ I) ⟨255⟩

def votersDelegateWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (UInt256.div (votersPackedWord σ I) ⟨256⟩) solcAddrMask


abbrev votersBoolWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.isZero (UInt256.isZero (votersVotedWord σ I))

theorem votersBaseSlot_spec (I : ExecutionEnv)
    (hcanon : (votersArgWord I).toNat < EVM.addressModulus) :
    votersBaseSlot I =
      uInt256OfByteArray (KEC (UInt256.toByteArray (votersArgWord I) ++
        UInt256.toByteArray (⟨1⟩ : UInt256))) := by
  unfold votersBaseSlot voterBase mapSlot
  rw [keyValueToWord_address_of_canonical (votersArgWord I) hcanon]


theorem ballotVotersBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (howner : evm.executionEnv.codeOwner = I.codeOwner)
    (_hcanon : (votersArgWord I).toNat < EVM.addressModulus) :
    ExecTransitionBody fork ballotConfig ballotContract evm (votersStore I) votersGetter.body
      (.returned { contract := ballotContract, locals := votersStore I } evm
        (some  [
          .int (Int.ofNat (votersWeightWord evm.accountMap I).toNat),
          wordToElem .bool (votersVotedWord evm.accountMap I),
          .address (AccountAddress.ofNat (votersDelegateWord evm.accountMap I).toNat),
          .int (Int.ofNat (votersVoteWord evm.accountMap I).toNat)])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).run <|
      ExecBlock.consReturn <| ExecStmt.return (by
      have hweight :
          evalExpr? ballotConfig { contract := ballotContract, locals := votersStore I } evm
            (.storage (voterF (.var "a") "weight")) =
              .ok (.int (Int.ofNat (votersWeightWord evm.accountMap I).toNat)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
          (hbase := by simp [votersStore, voterF])
          (her := evalStorageRef_votersField evm I "weight")
          (hty := by simp [storageTypeAt?, votersEvaledRef, ballotContract, ballotStorageDecls,
            voterStructTy, uint256St, storageTypeStep?])
          (hloc := by simpa only [votersEvaledRef, votersBaseSlot] using
            (ballotStorageLayout_voterWeight (.address (AccountAddress.ofNat (votersArgWord I).toNat)))),
          show wordLoc = uint256Loc from rfl, storageLocLoad_uint256]
        simp [votersWeightWord, votersBaseSlot, howner, Stele.EVM.storageLoad,
          State.lookupAccount, Account.lookupStorage]
      have hvoted :
          evalExpr? ballotConfig { contract := ballotContract, locals := votersStore I } evm
            (.storage (voterF (.var "a") "voted")) =
              .ok (wordToElem .bool (votersVotedWord evm.accountMap I)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
          (hbase := by simp [votersStore, voterF])
          (her := evalStorageRef_votersField evm I "voted")
          (hty := by simp [storageTypeAt?, votersEvaledRef, ballotContract, ballotStorageDecls,
            voterStructTy, boolSt, storageTypeStep?])
          (hloc := by simpa only [votersEvaledRef, votersPackedSlot, votersBaseSlot] using
            (ballotStorageLayout_voterVoted (.address (AccountAddress.ofNat (votersArgWord I).toNat))))]
        erw [storageLocLoad_bool_offset0']
        simp [votersVotedWord, votersPackedWord, votersPackedSlot, votersBaseSlot, howner,
          Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]
      have hdelegate :
          evalExpr? ballotConfig { contract := ballotContract, locals := votersStore I } evm
            (.storage (voterF (.var "a") "delegate")) =
              .ok (.address (AccountAddress.ofNat (votersDelegateWord evm.accountMap I).toNat)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address)
          (hbase := by simp [votersStore, voterF])
          (her := evalStorageRef_votersField evm I "delegate")
          (hty := by simp [storageTypeAt?, votersEvaledRef, ballotContract, ballotStorageDecls,
            voterStructTy, addrSt, storageTypeStep?])
          (hloc := by simpa only [votersEvaledRef, votersPackedSlot, votersBaseSlot] using
            (ballotStorageLayout_voterDelegate (.address (AccountAddress.ofNat (votersArgWord I).toNat)))),
          storageLocLoad_address_offset1]
        simp [votersDelegateWord, votersPackedWord, votersPackedSlot, votersBaseSlot, howner,
          Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]
      have hvote :
          evalExpr? ballotConfig { contract := ballotContract, locals := votersStore I } evm
            (.storage (voterF (.var "a") "vote")) =
              .ok (.int (Int.ofNat (votersVoteWord evm.accountMap I).toNat)) := by
        rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
          (hbase := by simp [votersStore, voterF])
          (her := evalStorageRef_votersField evm I "vote")
          (hty := by simp [storageTypeAt?, votersEvaledRef, ballotContract, ballotStorageDecls,
            voterStructTy, uint256St, storageTypeStep?])
          (hloc := by simpa only [votersEvaledRef, votersVoteSlot, votersBaseSlot] using
            (ballotStorageLayout_voterVote (.address (AccountAddress.ofNat (votersArgWord I).toNat)))),
          show wordLoc = uint256Loc from rfl, storageLocLoad_uint256]
        simp [votersVoteWord, votersVoteSlot, votersBaseSlot, howner, Stele.EVM.storageLoad,
          State.lookupAccount, Account.lookupStorage]
      simp only [Stele.evalExprs?.eq_def, EvalResult.bind, bind, pure,
        hweight, hvoted, hdelegate, hvote])

/-! ## Memory used by the voter getter -/

def votersBaseSlotMem : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 solcFreePtrMem 32 32

def votersHashMem (a : UInt256) : ByteArray :=
  (UInt256.toByteArray a).write 0 votersBaseSlotMem 0 32

def votersReturnWeightMem (scratch weight : UInt256) : ByteArray :=
  (UInt256.toByteArray weight).write 0 (votersHashMem scratch) 128 32

def votersReturnVotedMem (scratch weight voted : UInt256) : ByteArray :=
  (UInt256.toByteArray voted).write 0 (votersReturnWeightMem scratch weight) 160 32

def votersReturnDelegateMem (scratch weight voted delegate : UInt256) : ByteArray :=
  (UInt256.toByteArray delegate).write 0 (votersReturnVotedMem scratch weight voted) 192 32

def votersReturnMem (scratch weight voted delegate vote : UInt256) : ByteArray :=
  (UInt256.toByteArray vote).write 0 (votersReturnDelegateMem scratch weight voted delegate) 224 32

theorem votersBaseSlotMem_size : votersBaseSlotMem.size = 96 := by
  unfold votersBaseSlotMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem votersHashMem_size (a : UInt256) : (votersHashMem a).size = 96 := by
  unfold votersHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [votersBaseSlotMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, votersBaseSlotMem_size, toByteArray_size]
  omega

theorem votersBaseSlotMem_read32 :
    votersBaseSlotMem.readWithPadding 32 32 = UInt256.toByteArray (⟨1⟩ : UInt256) := by
  unfold votersBaseSlotMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    show (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨1⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
          rw [toByteArray_size])]

theorem votersBaseSlotMem_read64 :
    votersBaseSlotMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold votersBaseSlotMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega) (by omega)
      (by rw [solcFreePtrMem_size]),
    solcFreePtrMem_read64]

theorem votersHashMem_read64 (a : UInt256) :
    (votersHashMem a).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold votersHashMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [votersBaseSlotMem_size]; omega) (by omega)
      (by rw [votersBaseSlotMem_size]),
    votersBaseSlotMem_read64]

theorem votersHashMem_mload64 (a : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (votersHashMem a).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((votersHashMem a).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [votersHashMem_size]; decide)
    (votersHashMem_read64 a)

theorem votersKeccakSlot' (I : ExecutionEnv)
    (hcanon : (votersArgWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((votersHashMem (votersArgWord I)).readWithPadding 0 64)))
      = votersBaseSlot I := by
  have hread :
      (votersHashMem (votersArgWord I)).readWithPadding 0 64 =
        UInt256.toByteArray (votersArgWord I) ++ UInt256.toByteArray (⟨1⟩ : UInt256) := by
    rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [votersHashMem_size]; omega)]
    unfold votersHashMem
    rw [write32_eq _ _ _ (by rw [toByteArray_size])
        (by rw [votersBaseSlotMem_size]; omega)]
    have hempty : votersBaseSlotMem.extract 0 0 = ByteArray.empty := by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_empty_of_le (by omega)
    have hkeyFull : (UInt256.toByteArray (votersArgWord I)).extract 0 32 =
        UInt256.toByteArray (votersArgWord I) := by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray (votersArgWord I)).size ≤ 32
        rw [toByteArray_size])
    rw [hempty, empty_append, hkeyFull]
    rw [extract_append_span (UInt256.toByteArray (votersArgWord I))
        (votersBaseSlotMem.extract 32 votersBaseSlotMem.size) 0 64
        (by omega) (by rw [toByteArray_size]; omega)]
    rw [show (UInt256.toByteArray (votersArgWord I)).extract 0
        (UInt256.toByteArray (votersArgWord I)).size =
          UInt256.toByteArray (votersArgWord I) by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        show (UInt256.toByteArray (votersArgWord I)).data.size ≤
          (UInt256.toByteArray (votersArgWord I)).size
        rfl)]
    have htail :
        (votersBaseSlotMem.extract 32 votersBaseSlotMem.size).extract 0
            (64 - (UInt256.toByteArray (votersArgWord I)).size) =
          UInt256.toByteArray (⟨1⟩ : UInt256) := by
      rw [toByteArray_size]
      rw [extract_extract_BA]
      rw [show 32 + 0 = 32 by norm_num]
      rw [show min (32 + 32) votersBaseSlotMem.size = 64 by
        rw [votersBaseSlotMem_size]; norm_num]
      rw [← readWithPadding_eq_extract votersBaseSlotMem 32
        (by rw [votersBaseSlotMem_size]; omega)]
      exact votersBaseSlotMem_read32
    rw [htail]
  rw [hread, votersBaseSlot_spec I hcanon]
  exact keccakSlot_eq _

theorem votersReturnWeightMem_size (scratch weight : UInt256) :
    (votersReturnWeightMem scratch weight).size = 160 := by
  unfold votersReturnWeightMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersHashMem_size]; omega)
      (by rw [votersHashMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, votersHashMem_size, ByteArray_zeroes_size,
    show 128 - 96 = 32 from by norm_num,
    toByteArray_size]

theorem votersReturnWeightMem_read64 (scratch weight : UInt256) :
    (votersReturnWeightMem scratch weight).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold votersReturnWeightMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersHashMem_size]; omega)
      (by rw [votersHashMem_size]; exact lt_usize _ (by norm_num))]
  rw [ByteArray.append_assoc]
  rw [readWithPadding_eq_extract' _ 64 32 (by norm_num) (by norm_num) (by
    rw [ByteArray.size_append, votersHashMem_size, ByteArray.size_append,
      ByteArray_zeroes_size,
      show 128 - 96 = 32 from by norm_num,
      toByteArray_size]
    omega)]
  rw [extract_append_left (votersHashMem scratch)
      (ByteArray.zeroes (128 - (votersHashMem scratch).size) ++
        UInt256.toByteArray weight)
      64 96 (by rw [votersHashMem_size])]
  rw [← readWithPadding_eq_extract' (votersHashMem scratch) 64 32
      (by norm_num) (by norm_num) (by rw [votersHashMem_size])]
  exact votersHashMem_read64 scratch

theorem votersReturnVotedMem_size (scratch weight voted : UInt256) :
    (votersReturnVotedMem scratch weight voted).size = 192 := by
  unfold votersReturnVotedMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersReturnWeightMem_size])
      (by rw [votersReturnWeightMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, votersReturnWeightMem_size, ByteArray_zeroes_size,
    show 160 - 160 = 0 from by norm_num,
    toByteArray_size]

theorem votersReturnDelegateMem_size (scratch weight voted delegate : UInt256) :
    (votersReturnDelegateMem scratch weight voted delegate).size = 224 := by
  unfold votersReturnDelegateMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersReturnVotedMem_size])
      (by rw [votersReturnVotedMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, votersReturnVotedMem_size,
    ByteArray_zeroes_size,
    show 192 - 192 = 0 from by norm_num,
    toByteArray_size]

theorem votersReturnMem_size (scratch weight voted delegate vote : UInt256) :
    (votersReturnMem scratch weight voted delegate vote).size = 256 := by
  unfold votersReturnMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersReturnDelegateMem_size])
      (by rw [votersReturnDelegateMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, votersReturnDelegateMem_size,
    ByteArray_zeroes_size,
    show 224 - 224 = 0 from by norm_num,
    toByteArray_size]

theorem votersReturnMem_read64 (scratch weight voted delegate vote : UInt256) :
    (votersReturnMem scratch weight voted delegate vote).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold votersReturnMem
  rw [write32_read_below _ _ 224 64 (by rw [toByteArray_size])
      (by rw [votersReturnDelegateMem_size]) (by omega)]
  unfold votersReturnDelegateMem
  rw [write32_read_below _ _ 192 64 (by rw [toByteArray_size])
      (by rw [votersReturnVotedMem_size]) (by omega)]
  unfold votersReturnVotedMem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
      (by rw [votersReturnWeightMem_size]) (by omega)]
  exact votersReturnWeightMem_read64 scratch weight

theorem votersReturnMem_mload64 (scratch weight voted delegate vote : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (votersReturnMem scratch weight voted delegate vote).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((votersReturnMem scratch weight voted delegate vote).readWithPadding
          (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [votersReturnMem_size]; decide)
    (votersReturnMem_read64 scratch weight voted delegate vote)

theorem votersReturnMem_read128_128 (scratch weight voted delegate vote : UInt256) :
    (votersReturnMem scratch weight voted delegate vote).readWithPadding 128 128 =
      UInt256.toByteArray weight ++ UInt256.toByteArray voted ++
        UInt256.toByteArray delegate ++ UInt256.toByteArray vote := by
  rw [readWithPadding_eq_extract' _ 128 128 (by norm_num) (by norm_num)
      (by rw [votersReturnMem_size])]
  unfold votersReturnMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersReturnDelegateMem_size])
      (by rw [votersReturnDelegateMem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_span
      (votersReturnDelegateMem scratch weight voted delegate ++
        ByteArray.zeroes
          (224 - (votersReturnDelegateMem scratch weight voted delegate).size))
      (UInt256.toByteArray vote) 128 256 (by
        rw [ByteArray.size_append, votersReturnDelegateMem_size, ByteArray_zeroes_size,
          show 224 - 224 = 0 from by norm_num]
        omega) (by
        rw [ByteArray.size_append, votersReturnDelegateMem_size, ByteArray_zeroes_size,
          show 224 - 224 = 0 from by norm_num]
        omega)]
  rw [ByteArray.size_append, votersReturnDelegateMem_size, ByteArray_zeroes_size,
    show 224 - 224 = 0 from by norm_num]
  rw [show ByteArray.zeroes (224 - 224) =
      ByteArray.empty by
        exact zeroes_zero (n := 0) (by rfl)]
  simp
  unfold votersReturnDelegateMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersReturnVotedMem_size])
      (by rw [votersReturnVotedMem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_span
      (votersReturnVotedMem scratch weight voted ++
        ByteArray.zeroes
          (192 - (votersReturnVotedMem scratch weight voted).size))
      (UInt256.toByteArray delegate) 128 224 (by
        rw [ByteArray.size_append, votersReturnVotedMem_size, ByteArray_zeroes_size,
          show 192 - 192 = 0 from by norm_num]
        omega) (by
        rw [ByteArray.size_append, votersReturnVotedMem_size, ByteArray_zeroes_size,
          show 192 - 192 = 0 from by norm_num]
        omega)]
  rw [ByteArray.size_append, votersReturnVotedMem_size, ByteArray_zeroes_size,
    show 192 - 192 = 0 from by norm_num]
  rw [show ByteArray.zeroes (192 - 192) =
      ByteArray.empty by
        exact zeroes_zero (n := 0) (by rfl)]
  simp
  unfold votersReturnVotedMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersReturnWeightMem_size])
      (by rw [votersReturnWeightMem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_span
      (votersReturnWeightMem scratch weight ++
        ByteArray.zeroes (160 - (votersReturnWeightMem scratch weight).size))
      (UInt256.toByteArray voted) 128 192 (by
        rw [ByteArray.size_append, votersReturnWeightMem_size, ByteArray_zeroes_size,
          show 160 - 160 = 0 from by norm_num]
        omega) (by
        rw [ByteArray.size_append, votersReturnWeightMem_size, ByteArray_zeroes_size,
          show 160 - 160 = 0 from by norm_num]
        omega)]
  rw [ByteArray.size_append, votersReturnWeightMem_size, ByteArray_zeroes_size,
    show 160 - 160 = 0 from by norm_num]
  rw [show ByteArray.zeroes (160 - 160) =
      ByteArray.empty by
        exact zeroes_zero (n := 0) (by rfl)]
  simp
  unfold votersReturnWeightMem
  rw [toByteArray_write_eq _ _ _ (by rw [votersHashMem_size]; omega)
      (by rw [votersHashMem_size]; exact lt_usize _ (by norm_num))]
  rw [extract_append_right_window
      (votersHashMem scratch ++ ByteArray.zeroes (128 - (votersHashMem scratch).size))
      (UInt256.toByteArray weight) 128 160 (by
        rw [ByteArray.size_append, votersHashMem_size, ByteArray_zeroes_size,
          show 128 - 96 = 32 from by norm_num])]
  rw [ByteArray.size_append, votersHashMem_size, ByteArray_zeroes_size,
    show 128 - 96 = 32 from by norm_num]
  norm_num
  repeat'
    first
    | rw [show (UInt256.toByteArray weight).extract 0 32 = UInt256.toByteArray weight from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray weight).size ≤ 32
          rw [toByteArray_size])]
    | rw [show (UInt256.toByteArray voted).extract 0 32 = UInt256.toByteArray voted from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray voted).size ≤ 32
          rw [toByteArray_size])]
    | rw [show (UInt256.toByteArray delegate).extract 0 32 = UInt256.toByteArray delegate from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray delegate).size ≤ 32
          rw [toByteArray_size])]
    | rw [show (UInt256.toByteArray vote).extract 0 32 = UInt256.toByteArray vote from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray vote).size ≤ 32
          rw [toByteArray_size])]


theorem ballotBoolWordEncoding (w : UInt256) :
    encodeABIValue? boolTy (wordToElem .bool (UInt256.land w ⟨255⟩)) =
      some (EVM.Word.toBytesBE (UInt256.isZero (UInt256.isZero (UInt256.land w ⟨255⟩)))) := by
  by_cases hval : (UInt256.land w ⟨255⟩).val = 0
  · have hz : UInt256.land w ⟨255⟩ = ⟨0⟩ := by
      apply u256_inj
      exact congrArg Fin.val hval
    have hnorm : UInt256.isZero (UInt256.isZero (⟨0⟩ : UInt256)) = ⟨0⟩ := by decide
    simp [boolTy, wordToElem, hz, hnorm, encodeABIValue?, encodeABIWord?,
      Bool.toUInt256_false]
    rw [show UInt256.ofNat 0 = (⟨0⟩ : UInt256) from rfl]
  · have hz : UInt256.land w ⟨255⟩ ≠ ⟨0⟩ := by
      intro hx
      apply hval
      rw [hx]
    have hiz : UInt256.isZero (UInt256.land w ⟨255⟩) = ⟨0⟩ := isZero_eq_zero_of_ne hz
    have hnorm : UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ := by decide
    simp [boolTy, wordToElem, hval, hiz, hnorm, encodeABIValue?, encodeABIWord?,
      Bool.toUInt256_true]
    rw [show UInt256.ofNat 1 = (⟨1⟩ : UInt256) from rfl]

theorem ballotVotersReturnEncoding (weight packed vote : UInt256) :
    encodeReturnValues? [uint256, boolTy, addr, uint256]
      [.int (Int.ofNat weight.toNat),
        wordToElem .bool (UInt256.land packed ⟨255⟩),
        .address (AccountAddress.ofNat
          (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask).toNat),
        .int (Int.ofNat vote.toNat)] =
      some (UInt256.toByteArray weight ++
        UInt256.toByteArray (UInt256.isZero (UInt256.isZero (UInt256.land packed ⟨255⟩))) ++
        UInt256.toByteArray (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask) ++
        UInt256.toByteArray vote) := by
  have hweight : EVM.word weight.toNat = weight := u256_ofNat_toNat weight
  have hvote : EVM.word vote.toNat = vote := u256_ofNat_toNat vote
  have hdelegateCanon := solcAddrMask_result_canonical (UInt256.div packed ⟨256⟩)
  have hdelegateMod :
      (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask).toNat % AccountAddress.size =
        (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask).toNat := by
    apply Nat.mod_eq_of_lt
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hdelegateCanon
  have hdelegateWord :
      EVM.word (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask).toNat =
        UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask :=
    u256_ofNat_toNat _
  have hweightLt : weight.toNat < EVM.twoPow 256 := by
    change weight.val.val < EVM.twoPow 256
    exact weight.val.isLt
  have hvoteLt : vote.toNat < EVM.twoPow 256 := by
    change vote.val.val < EVM.twoPow 256
    exact vote.val.isLt
  have hencWeight :
      encodeABIValue? uint256 (.int (Int.ofNat weight.toNat)) =
        some (EVM.Word.toBytesBE weight) := by
    simp [uint256, uint256Int, encodeABIValue?, encodeABIWord?, hweight, hweightLt]
  have hencBool :
      encodeABIValue? boolTy (wordToElem .bool (UInt256.land packed ⟨255⟩)) =
        some (EVM.Word.toBytesBE
          (UInt256.isZero (UInt256.isZero (UInt256.land packed ⟨255⟩)))) := by
    simpa [toByteArray_eq_toBytesBE] using ballotBoolWordEncoding packed
  have hencDelegate :
      encodeABIValue? addr (.address (AccountAddress.ofNat
        (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask).toNat)) =
        some (EVM.Word.toBytesBE (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask)) := by
    simp [addr, encodeABIValue?, encodeABIWord?, AccountAddress.ofNat, hdelegateMod,
      hdelegateWord]
  have hencVote :
      encodeABIValue? uint256 (.int (Int.ofNat vote.toNat)) =
        some (EVM.Word.toBytesBE vote) := by
    simp [uint256, uint256Int, encodeABIValue?, encodeABIWord?, hvote, hvoteLt]
  have hhead :
      abiTupleHeadSize? [uint256, boolTy, addr, uint256] = some 128 := by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, uint256, boolTy, addr]
  have hdynUint : isDynamicABIType uint256 = false := by decide
  have hdynBool : isDynamicABIType boolTy = false := by decide
  have hdynAddr : isDynamicABIType addr = false := by decide
  rw [toByteArray_eq_toBytesBE weight,
    toByteArray_eq_toBytesBE (UInt256.isZero (UInt256.isZero (UInt256.land packed ⟨255⟩))),
    toByteArray_eq_toBytesBE (UInt256.land (UInt256.div packed ⟨256⟩) solcAddrMask),
    toByteArray_eq_toBytesBE vote]
  simp only [encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
    hhead, hencWeight, hencBool, hencDelegate, hencVote, hdynUint, hdynBool,
    hdynAddr, bind, Option.bind, Bool.false_eq_true, if_false,
    List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

end Ballot

namespace Reasoning.Reach

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory ballotBlocks

/-- Ballot's shared solc one-address decoder at pc 1770, success branch. -/
theorem RD.ballotDecodeAddressOk1770 {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork ballotBytecode ee g s0 ⟨1770⟩
        (⟨4⟩ :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata acc k C)
    (hsltval : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩)
    (hcanon : (calldataWord ee.calldata 4).toNat < EVM.addressModulus)
    (hret : (D_J ballotBytecode 0).contains ret = true) (hov : R.length + 12 ≤ 1024) :
    ∃ k' C', RD fork ballotBytecode ee g s0 ret (calldataWord ee.calldata 4 :: R)
      mem aw rdata acc k' C' := by
  have hclean : UInt256.eq (calldataWord ee.calldata 4)
      (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨1⟩ :=
    solcAddrCanon_eq hcanon
  have r1 := ballot_block_1770_taken (by rd_stack) (by erw [hsltval]; decide) h
  have r2 := ballot_block_1786_taken (by rd_stack)
    (by erw [ballot_addrMask, hclean]; decide) r1
  exact ⟨_, _, ballot_block_1808 (by rd_stack) hret r2⟩

theorem RD.ballotDecodeAddressLenRevert1770 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork ballotBytecode ee g s0 ⟨1770⟩
        (⟨4⟩ :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata acc k C)
    (hsltval : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩)
    (hov : R.length + 10 ≤ 1024) :
    RDrev fork ballotBytecode g s0 :=
  ballot_block_1783 (by rd_stack)
    (ballot_block_1770_fallthrough (by rd_stack) (by erw [hsltval]; decide) h)

theorem RD.ballotDecodeAddressNoncanonRevert1770 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork ballotBytecode ee g s0 ⟨1770⟩
        (⟨4⟩ :: UInt256.ofNat ee.calldata.size :: ret :: R) mem aw rdata acc k C)
    (hsltval : UInt256.slt (UInt256.sub (UInt256.ofNat ee.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩)
    (hnc : UInt256.eq (calldataWord ee.calldata 4)
        (UInt256.land (calldataWord ee.calldata 4) solcAddrMask) = ⟨0⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork ballotBytecode g s0 := by
  have r1 := ballot_block_1770_taken (by rd_stack) (by erw [hsltval]; decide) h
  exact ballot_block_1805 (by rd_stack)
    (ballot_block_1786_fallthrough (by rd_stack) (by erw [ballot_addrMask, hnc]; rfl) r1)

end Reasoning.Reach

namespace Ballot

/-! ## EVM trace -/

open ballotBlocks in
theorem ballotVotersX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1770⟩
      [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨319⟩, ⟨370⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd305⟩ := hreach
  exact ⟨_, _, ballot_block_305 (by rd_stack) rd305⟩

theorem ballotVotersX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (votersArgWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨319⟩
      [votersArgWord I, ⟨370⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1770⟩ := ballotVotersX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddressOk1770 (R := [⟨370⟩, sel]) rd1770 hslt hcanon (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem ballotVotersX_decodeRevert_short {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
  obtain ⟨_, _, rd1770⟩ := ballotVotersX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddressLenRevert1770 (R := [⟨370⟩, sel]) rd1770 hslt
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem ballotVotersX_decodeRevert_huge {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  obtain ⟨_, _, rd1770⟩ := ballotVotersX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddressLenRevert1770 (R := [⟨370⟩, sel]) rd1770 hslt
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem ballotVotersX_decodeRevert_noncanon {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (votersArgWord I) (UInt256.land (votersArgWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1770⟩ := ballotVotersX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddressNoncanonRevert1770 (R := [⟨370⟩, sel]) rd1770 hslt
    hnc (by simp only [List.length_cons, List.length_nil]; omega)

open ballotBlocks in
theorem ballotX_voters_ok {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (votersArgWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork ballotBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (votersWeightWord σ I) ++
        UInt256.toByteArray (votersBoolWord σ I) ++
        UInt256.toByteArray (votersDelegateWord σ I) ++
        UInt256.toByteArray (votersVoteWord σ I)) := by
  obtain ⟨_, _, rd319⟩ := ballotVotersX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hreach
  obtain ⟨_, _, r1⟩ := ballot_block_319 (by rd_stack) (by jump_dest) rd319
  have hhash : (votersArgWord I).toByteArray.write 0
      ((UInt256.ofNat 1).toByteArray.write 0 solcFreePtrMem (UInt256.ofNat 32).toNat 32)
      (⟨0⟩ : UInt256).toNat 32 = votersHashMem (votersArgWord I) := rfl
  have hslot : keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (votersHashMem (votersArgWord I)) =
      votersBaseSlot I := votersKeccakSlot' I hcanon
  simp only [rd_block, hhash, hslot, ballot_addrMask] at r1
  have r2 := ballot_block_370 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad (UInt256.ofNat 64) (votersHashMem (votersArgWord I)) = ⟨128⟩ from
    votersHashMem_mload64 _] at r2
  have r3 := r2.ballotCast (mem' := votersReturnMem (votersArgWord I) (votersWeightWord σ I)
      (votersBoolWord σ I) (votersDelegateWord σ I) (votersVoteWord σ I)) rfl
    (by
      unfold votersReturnMem votersReturnDelegateMem votersDelegateWord
      rw [← addressMask_div256_doubleMask]
      rfl) rfl rfl
  have r4 := ballot_block_194 (by rd_stack) r3
  rw [show memLoad (UInt256.ofNat 64) (votersReturnMem (votersArgWord I) (votersWeightWord σ I)
      (votersBoolWord σ I) (votersDelegateWord σ I) (votersVoteWord σ I)) = ⟨128⟩ from
      votersReturnMem_mload64 _ _ _ _ _,
    show (UInt256.sub (UInt256.ofNat 128 + ⟨128⟩) ⟨128⟩).toNat = 128 from by decide,
    show (⟨128⟩ : UInt256).toNat = 128 from rfl,
    votersReturnMem_read128_128] at r4
  exact r4

/-! ## Dispatch/decode bridge -/

theorem ballotVotersSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xa3, 0xec, 0x13, 0x8d]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa3, 0xec, 0x13, 0x8d]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ballotDispatch_voters {cd : ByteArray}
    (hsel : ((⟨#[0xa3, 0xec, 0x13, 0x8d]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some votersGetter := by
  have hcd : cd.extract 0 4 = (⟨#[0xa3, 0xec, 0x13, 0x8d]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [voteTransition, proposalsGetter, chairpersonGetter, delegateTransition,
      winningProposalTransition, giveRightToVoteTransition])
    (post := [winnerNameTransition])
    rfl rfl ?_ (by rw [selectorOf, ballotVotersSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, ballotVoteSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotProposalsSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotChairpersonSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotDelegateSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotWinningProposalSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotGiveRightToVoteSelectorBytes, hcd]; decide

theorem ballotDecode_voters_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (votersArgWord I).toNat < EVM.addressModulus) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes I.calldata = some (votersStore I) := by
  show decodeCalldata ["a"] [addr] I.calldata = some (votersStore I)
  simpa [votersStore, votersArgValue, votersArgWord, calldataWord]
    using! decodeCalldata_address_ok (cd := I.calldata) (x := "a") hsz36 hbig hcanon

theorem ballotDecode_voters_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes I.calldata = none := by
  show decodeCalldata ["a"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_short (cd := I.calldata) (x := "a") hsz4 hshort

theorem ballotDecode_voters_none_noncanon {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (votersArgWord I).toNat < EVM.addressModulus) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes I.calldata = none := by
  show decodeCalldata ["a"] [addr] I.calldata = none
  simpa [addr, votersArgWord, calldataWord]
    using decodeCalldata_address_none_noncanon (cd := I.calldata) (x := "a") hsz36 hbig hnc

theorem ballotDecode_voters_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (votersGetter.params.map Param.name)
      (transitionSignature votersGetter).paramTypes I.calldata = none := by
  show decodeCalldata ["a"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_huge (cd := I.calldata) (x := "a") hbig

theorem ballotVotersBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0xa3, 0xec, 0x13, 0x8d]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨305⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hsz4 := ballotVotersSelector_size hsel
  have hd := ballotDispatch_voters (cd := I.calldata) hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (votersArgWord I).toNat < EVM.addressModulus
      · have hdec := ballotDecode_voters_ok (I := I) hsz36 hbig hcanon
        have hbody :
            ExecTransitionBody fork ballotConfig ballotContract
              (initState σ (Sat256.ofUInt256 g) A I) (votersStore I)
              votersGetter.body
              (.returned { contract := ballotContract, locals := votersStore I }
                (initState σ (Sat256.ofUInt256 g) A I)
                (some  [
                  .int (Int.ofNat (votersWeightWord σ I).toNat),
                  wordToElem .bool (votersVotedWord σ I),
                  .address (AccountAddress.ofNat (votersDelegateWord σ I).toNat),
                  .int (Int.ofNat (votersVoteWord σ I).toNat)])) := by
          simpa [initState] using ballotVotersBodyReturns
            (initState σ (Sat256.ofUInt256 g) A I) I
            (by simp only [initState]; exact hwv) (by simp [initState]) hcanon
        exact (ballotX_voters_ok (g := Sat256.ofUInt256 g) hsz36 hsize hbig hcanon hreach)
          |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
            (returnEquiv.returned rfl
              (ballotVotersReturnEncoding (votersWeightWord σ I)
                (votersPackedWord σ I) (votersVoteWord σ I)))
      · have hdec := ballotDecode_voters_none_noncanon (I := I) hsz36 hbig hcanon
        have hnc : UInt256.eq (votersArgWord I)
            (UInt256.land (votersArgWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
        exact (ballotVotersX_decodeRevert_noncanon (g := Sat256.ofUInt256 g)
            hsz36 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := ballotDecode_voters_none_huge (I := I) hbigge
      exact (ballotVotersX_decodeRevert_huge (g := Sat256.ofUInt256 g) hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec := ballotDecode_voters_none_short (I := I) hsz4 hshort
    exact (ballotVotersX_decodeRevert_short (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end Ballot
