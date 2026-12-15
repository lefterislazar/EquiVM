import Examples.ERC20.Common
import Reasoning.Storage

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace ERC20

/-! ## ABI decode and source-level body for `allowance(address,address)` -/

/-- The raw ABI word for `allowance`'s `owner` argument. -/
abbrev allowanceOwnerWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `allowance`'s `spender` argument. -/
abbrev allowanceSpenderWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

abbrev allowanceOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)

abbrev allowanceSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)

abbrev allowanceStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "owner" (allowanceOwnerValue I)).insert "spender" (allowanceSpenderValue I)

def allowanceSlot (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot
    (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat))
    (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))

def allowanceWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (allowanceSlot I) ⟨0⟩)

theorem erc20Decode_allowance_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = some (allowanceStore I) := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = _
  simpa [allowanceStore, allowanceOwnerValue, allowanceSpenderValue, allowanceOwnerWord,
    allowanceSpenderWord, calldataWord]
    using! decodeCalldata_address_address_ok (cd := I.calldata) (x := "owner") (y := "spender")
      hsz68 hbig hcanonOwner hcanonSpender

theorem erc20Decode_allowance_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_address_none_short
    (cd := I.calldata) (x := "owner") (y := "spender") hsz4 hshort

theorem erc20Decode_allowance_none_noncanon_owner {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncOwner : ¬ (allowanceOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr, allowanceOwnerWord, calldataWord]
    using decodeCalldata_address_address_none_noncanon0
      (cd := I.calldata) (x := "owner") (y := "spender") hsz68 hbig hncOwner

theorem erc20Decode_allowance_none_noncanon_spender {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hncSpender : ¬ (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr, allowanceOwnerWord, allowanceSpenderWord, calldataWord]
    using decodeCalldata_address_address_none_noncanon1
      (cd := I.calldata) (x := "owner") (y := "spender")
      hsz68 hbig hcanonOwner hncSpender

theorem erc20Decode_allowance_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_address_none_huge
    (cd := I.calldata) (x := "owner") (y := "spender") hbig

theorem allowanceStore_owner (I : ExecutionEnv) :
    (allowanceStore I).get? "owner" = some (allowanceOwnerValue I) := by
  rw [allowanceStore, store_get_ne _ _ (by decide), store_get_self]

theorem allowanceStore_spender (I : ExecutionEnv) :
    (allowanceStore I).get? "spender" = some (allowanceSpenderValue I) := by
  rw [allowanceStore, store_get_self]

theorem allowanceStore_owner_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["owner"]? = some (allowanceOwnerValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_owner]

theorem allowanceStore_spender_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["spender"]? = some (allowanceSpenderValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_spender]

theorem evalExpr_allowance_owner (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := allowanceStore I } evm
      (.var "owner") = .ok (allowanceOwnerValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [allowanceStore_owner]

theorem evalExpr_allowance_spender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := allowanceStore I } evm
      (.var "spender") = .ok (allowanceSpenderValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [allowanceStore_spender]

theorem evalExpr_allowance_storage (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := allowanceStore I } evm
      (.storage (allowanceRef (.var "owner") (.var "spender"))) =
        .ok (.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (allowanceSlot I)).toNat)) := by
  have hgowner := allowanceStore_owner_getElem? I
  have hgspender := allowanceStore_spender_getElem? I
  have her : evalStorageRef erc20Config { contract := erc20Contract, locals := allowanceStore I }
      evm (allowanceRef (.var "owner") (.var "spender")) =
      .ok { base := "allowance",
            steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                      .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))] } := by
    simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef, evalExpr?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, valueToKey?,
      Std.HashMap.get?_eq_getElem?, hgowner, hgspender,
      allowanceOwnerValue, allowanceSpenderValue]
  have hty : storageTypeAt? erc20Contract.storage
      { base := "allowance",
        steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))] } =
      some (.elem (.int uint256Int)) := by
    simp [storageTypeAt?, erc20Contract, erc20StorageDecls, uint256Storage,
          List.find?, List.foldlM, storageTypeStep?]
  have hloc : erc20Config.storageBackend.locate?
      { base := "allowance",
        steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))] } =
      some (.leaf (erc20Uint256Loc (allowanceSlot I))) := by
    simp [allowanceSlot, erc20Config_storage_allowance, allowanceOwnerValue, allowanceSpenderValue,
          erc20AllowanceSlot]
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (hbase := by rw [allowanceStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)];
                 simp)
    (her := her) (hty := hty) (hloc := hloc)]
  congr 1
  exact storageLocLoad_uint256 evm (allowanceSlot I)

theorem erc20AllowanceBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork erc20Config erc20Contract evm (allowanceStore I) allowanceTransition.body
      (.returned { contract := erc20Contract, locals := allowanceStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (allowanceSlot I)).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      simpa [allowanceRef] using evalExpr_allowance_storage evm I)

/-! ## EVM scratch memory for the `allowance` nested mapping access -/

/-- Memory after `allowance` stores the outer mapping base slot `1` at scratch offset `0x20`. -/
def allowanceInnerBaseMem : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 solcFreePtrMem 32 32

/-- Memory after `allowance` stores the `owner` key at scratch offset `0x00`. -/
def allowanceInnerHashMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray owner).write 0 allowanceInnerBaseMem 0 32

/-- The first keccak slot, Solidity's base for `allowance[owner]`. -/
def allowanceInnerSlot (owner : UInt256) : UInt256 :=
  UInt256.ofNat (fromByteArrayBigEndian
    (Ethereum.KEC ((allowanceInnerHashMem owner).readWithPadding 0 64)))

/-- Memory after `allowance` stores the inner mapping slot at scratch offset `0x20`. -/
def allowanceOuterBaseMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray (allowanceInnerSlot owner)).write 0 (allowanceInnerHashMem owner) 32 32

/-- Memory after `allowance` stores the `spender` key at scratch offset `0x00`. -/
def allowanceOuterHashMem (owner spender : UInt256) : ByteArray :=
  (UInt256.toByteArray spender).write 0 (allowanceOuterBaseMem owner) 0 32

theorem allowanceInnerBaseMem_size : allowanceInnerBaseMem.size = 96 := by
  unfold allowanceInnerBaseMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem allowanceInnerHashMem_size (owner : UInt256) :
    (allowanceInnerHashMem owner).size = 96 := by
  unfold allowanceInnerHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [allowanceInnerBaseMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, allowanceInnerBaseMem_size, toByteArray_size]
  omega

theorem allowanceOuterBaseMem_size (owner : UInt256) :
    (allowanceOuterBaseMem owner).size = 96 := by
  unfold allowanceOuterBaseMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [allowanceInnerHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, allowanceInnerHashMem_size, toByteArray_size]
  omega

theorem allowanceOuterHashMem_size (owner spender : UInt256) :
    (allowanceOuterHashMem owner spender).size = 96 := by
  unfold allowanceOuterHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [allowanceOuterBaseMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, allowanceOuterBaseMem_size, toByteArray_size]
  omega

theorem allowanceInnerBaseMem_read32 :
    allowanceInnerBaseMem.readWithPadding 32 32 = UInt256.toByteArray (⟨1⟩ : UInt256) := by
  unfold allowanceInnerBaseMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    show (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨1⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
          rw [toByteArray_size])]

theorem allowanceInnerBaseMem_read64 :
    allowanceInnerBaseMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold allowanceInnerBaseMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega) (by omega)
      (by rw [solcFreePtrMem_size]),
    solcFreePtrMem_read64]

theorem allowanceInnerHashMem_read0 (owner : UInt256) :
    (allowanceInnerHashMem owner).readWithPadding 0 32 = UInt256.toByteArray owner := by
  unfold allowanceInnerHashMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner from by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray owner).size ≤ 32
        rw [toByteArray_size])]

theorem allowanceInnerHashMem_read32 (owner : UInt256) :
    (allowanceInnerHashMem owner).readWithPadding 32 32 =
      UInt256.toByteArray (⟨1⟩ : UInt256) := by
  unfold allowanceInnerHashMem
  rw [write32_read_above _ _ 0 32 (by rw [toByteArray_size]) (by omega)
      (by omega) (by rw [allowanceInnerBaseMem_size]; omega),
    allowanceInnerBaseMem_read32]

theorem allowanceInnerHashMem_read64 (owner : UInt256) :
    (allowanceInnerHashMem owner).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold allowanceInnerHashMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size]) (by omega)
      (by omega) (by rw [allowanceInnerBaseMem_size]),
    allowanceInnerBaseMem_read64]

theorem allowanceInnerHashMem_read0_64 (owner : UInt256) :
    (allowanceInnerHashMem owner).readWithPadding 0 64 =
      UInt256.toByteArray owner ++ UInt256.toByteArray (⟨1⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [allowanceInnerHashMem_size]; omega)]
  unfold allowanceInnerHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega)]
  have hownerFull :
      (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase32 :
      (allowanceInnerBaseMem.extract 32 allowanceInnerBaseMem.size).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    rw [extract_extract_BA, show 32 + 0 = 32 from rfl,
      show min (32 + 32) allowanceInnerBaseMem.size = 64 from by
        rw [allowanceInnerBaseMem_size]; rfl]
    have hread := allowanceInnerBaseMem_read32
    rw [readWithPadding_eq_extract _ 32 (by rw [allowanceInnerBaseMem_size]; omega)] at hread
    exact hread
  have hleft0 : allowanceInnerBaseMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    show allowanceInnerBaseMem.data.extract 0 0 = #[]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hleft0, ByteArray.empty_append, hownerFull]
  rw [extract_append_span (UInt256.toByteArray owner)
      (allowanceInnerBaseMem.extract 32 allowanceInnerBaseMem.size) 0 64
      (by omega) (by rw [toByteArray_size]; omega)]
  rw [show (UInt256.toByteArray owner).size = 32 from toByteArray_size owner]
  rw [show 64 - 32 = 32 from rfl]
  rw [hownerFull, hbase32]

theorem allowanceInnerKeccakSlot (I : ExecutionEnv)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus) :
    allowanceInnerSlot (allowanceOwnerWord I) =
      erc20AllowanceOwnerSlot
        (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)) := by
  unfold allowanceInnerSlot
  rw [allowanceInnerHashMem_read0_64]
  unfold erc20AllowanceOwnerSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanonOwner]
  exact mappingSlot_single (allowanceOwnerWord I) ⟨1⟩

theorem allowanceOuterBaseMem_read32 (owner : UInt256) :
    (allowanceOuterBaseMem owner).readWithPadding 32 32 =
      UInt256.toByteArray (allowanceInnerSlot owner) := by
  unfold allowanceOuterBaseMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [allowanceInnerHashMem_size]; omega),
    show (UInt256.toByteArray (allowanceInnerSlot owner)).extract 0 32 =
      UInt256.toByteArray (allowanceInnerSlot owner) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (allowanceInnerSlot owner)).size ≤ 32
          rw [toByteArray_size])]

theorem allowanceOuterBaseMem_read64 (owner : UInt256) :
    (allowanceOuterBaseMem owner).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold allowanceOuterBaseMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [allowanceInnerHashMem_size]; omega) (by omega)
      (by rw [allowanceInnerHashMem_size]),
    allowanceInnerHashMem_read64]

theorem allowanceOuterHashMem_read0 (owner spender : UInt256) :
    (allowanceOuterHashMem owner spender).readWithPadding 0 32 =
      UInt256.toByteArray spender := by
  unfold allowanceOuterHashMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray spender).extract 0 32 = UInt256.toByteArray spender from by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray spender).size ≤ 32
        rw [toByteArray_size])]

theorem allowanceOuterHashMem_read32 (owner spender : UInt256) :
    (allowanceOuterHashMem owner spender).readWithPadding 32 32 =
      UInt256.toByteArray (allowanceInnerSlot owner) := by
  unfold allowanceOuterHashMem
  rw [write32_read_above _ _ 0 32 (by rw [toByteArray_size]) (by omega)
      (by omega) (by rw [allowanceOuterBaseMem_size]; omega),
    allowanceOuterBaseMem_read32]

theorem allowanceOuterHashMem_read64 (owner spender : UInt256) :
    (allowanceOuterHashMem owner spender).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold allowanceOuterHashMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size]) (by omega)
      (by omega) (by rw [allowanceOuterBaseMem_size]),
    allowanceOuterBaseMem_read64]

theorem allowanceOuterHashMem_read0_64 (owner spender : UInt256) :
    (allowanceOuterHashMem owner spender).readWithPadding 0 64 =
      UInt256.toByteArray spender ++ UInt256.toByteArray (allowanceInnerSlot owner) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [allowanceOuterHashMem_size]; omega)]
  unfold allowanceOuterHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega)]
  have hspenderFull :
      (UInt256.toByteArray spender).extract 0 32 = UInt256.toByteArray spender := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray spender).size ≤ 32
      rw [toByteArray_size])
  have hbase32 :
      ((allowanceOuterBaseMem owner).extract 32 (allowanceOuterBaseMem owner).size).extract 0 32 =
        UInt256.toByteArray (allowanceInnerSlot owner) := by
    rw [extract_extract_BA, show 32 + 0 = 32 from rfl,
      show min (32 + 32) (allowanceOuterBaseMem owner).size = 64 from by
        rw [allowanceOuterBaseMem_size]; rfl]
    have hread := allowanceOuterBaseMem_read32 owner
    rw [readWithPadding_eq_extract _ 32 (by rw [allowanceOuterBaseMem_size]; omega)] at hread
    exact hread
  have hleft0 : (allowanceOuterBaseMem owner).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    show (allowanceOuterBaseMem owner).data.extract 0 0 = #[]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hleft0, ByteArray.empty_append, hspenderFull]
  rw [extract_append_span (UInt256.toByteArray spender)
      ((allowanceOuterBaseMem owner).extract 32 (allowanceOuterBaseMem owner).size) 0 64
      (by omega) (by rw [toByteArray_size]; omega)]
  rw [show (UInt256.toByteArray spender).size = 32 from toByteArray_size spender]
  rw [show 64 - 32 = 32 from rfl]
  rw [hspenderFull, hbase32]

theorem allowanceOuterKeccakSlot (I : ExecutionEnv)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((allowanceOuterHashMem (allowanceOwnerWord I) (allowanceSpenderWord I))
          |>.readWithPadding 0 64)))
      = allowanceSlot I := by
  rw [allowanceOuterHashMem_read0_64, allowanceInnerKeccakSlot I hcanonOwner]
  unfold allowanceSlot erc20AllowanceSlot erc20AllowanceOwnerSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanonOwner,
    keyValueToWord_address_of_canonical _ hcanonSpender]
  exact mappingSlot_single (allowanceSpenderWord I)
    (erc20MappingSlot (allowanceOwnerWord I) ⟨1⟩)

/-! ## EVM trace for `allowance(address,address)` -/

/-- Wrapper pc 322 sets up calldata bounds for `allowance(address,address)` and jumps to the
    two-address tuple decoder at pc 2221. -/
theorem erc20AllowanceX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2221⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨343⟩, ⟨348⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := hreach
  have rd' := erc20Blocks.erc20_block_322 (by rd_stack) rd
  simp only [rd_block] at rd'
  rw [uadd_word_usub_ofNat_word (c := UInt256.ofNat 4)
    (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hsz4) hsize] at rd'
  exact ⟨_, _, rd'⟩

/-- The two-address tuple decoder accepts two static words and jumps to the address decoder for
    the `owner` argument. -/
theorem erc20AllowanceX_dec1874_owner {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨0⟩, UInt256.ofNat I.calldata.size, ⟨2256⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨343⟩, ⟨348⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) (by omega) hsize hreach
  exact ⟨_, _, erc20Blocks.erc20_block_2243 (by rd_stack)
    (erc20Blocks.erc20_block_2221_taken (by rd_stack) (by erw [hslt]; decide) rd)⟩

/-- The `owner` address decode (success): one application of the shared `RD.erc20DecodeAddrOk`
    routine. -/
theorem erc20AllowanceX_dec2256 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2256⟩
        [allowanceOwnerWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨343⟩, ⟨348⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_dec1874_owner
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrOk rd hcanonOwner (by jump_dest) (by evm_ov)

/-- After the first address has been decoded, the tuple decoder jumps to the address decoder for
    the `spender` argument. -/
theorem erc20AllowanceX_dec1874_spender {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨32⟩, UInt256.ofNat I.calldata.size, ⟨2273⟩, ⟨32⟩, ⟨0⟩,
          allowanceOwnerWord I, ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨343⟩, ⟨348⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_dec2256
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hcanonOwner hreach
  exact ⟨_, _, erc20Blocks.erc20_block_2256 (by rd_stack) rd⟩

/-- The `spender` address decode (success): a second application of the shared
    `RD.erc20DecodeAddrOk` routine. -/
theorem erc20AllowanceX_dec2273 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2273⟩
        [allowanceSpenderWord I, ⟨32⟩, ⟨0⟩, allowanceOwnerWord I, ⟨4⟩,
          UInt256.ofNat I.calldata.size, ⟨343⟩, ⟨348⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_dec1874_spender
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hcanonOwner hreach
  exact RD.erc20DecodeAddrOk rd hcanonSpender (by jump_dest) (by evm_ov)

/-- The two-address tuple decoder returns to the external wrapper, which jumps to the internal
    `allowance` body at pc 1768. -/
theorem erc20AllowanceX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1768⟩
        [allowanceSpenderWord I, allowanceOwnerWord I, ⟨348⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_dec2273
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonOwner hcanonSpender hreach
  exact ⟨_, _, erc20Blocks.erc20_block_343 (by rd_stack)
    (erc20Blocks.erc20_block_2273 (by rd_stack) (by jump_dest) rd)⟩

open erc20Blocks in
/-- The EVM `allowance(address,address)` path loads the explicit nested mapping slot and returns
    it as a single ABI word. -/
theorem erc20X_allowance {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc20Bytecode g (initState σ g A I) σ
      (UInt256.toByteArray (allowanceWord σ I)) := by
  obtain ⟨k, C, r0⟩ := erc20AllowanceX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonOwner hcanonSpender hreach
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64)
      (allowanceOuterHashMem (allowanceOwnerWord I) (allowanceSpenderWord I))
      = allowanceSlot I := allowanceOuterKeccakSlot I hcanonOwner hcanonSpender
  obtain ⟨_, _, r1⟩ := erc20_block_1768 (by rd_stack) (by jump_dest) r0
  have r1 := r1.erc20Cast (stk' := [allowanceWord σ I, ⟨348⟩, sel])
    (mem' := allowanceOuterHashMem (allowanceOwnerWord I) (allowanceSpenderWord I))
    (by simp only [rd_block, allowanceWord]; rw [← hk]; rfl) rfl rfl
  have r2 := erc20_block_348 (by rd_stack) r1
  obtain ⟨_, _, _, r3⟩ := erc20EncodeUint256 r2 (by jump_dest) (by simp)
  have r4 := erc20_block_361 (by rd_stack) r3
  rw [memLoad64_of_read (by rw [allowanceOuterHashMem_size]; decide)
      (allowanceOuterHashMem_read64 _ _),
    erc20ReturnRead _ _ (by decide) (allowanceOuterHashMem_size _ _)
      (allowanceOuterHashMem_read64 _ _)] at r4
  exact r4

/-! ## Decode-failure traces and top-level body theorem -/

theorem erc20AllowanceX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_64 hsz4 hshort hsize
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_2235 (by rd_stack)
    (erc20Blocks.erc20_block_2221_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20AllowanceX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_64 hbig hsize
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_2235 (by rd_stack)
    (erc20Blocks.erc20_block_2221_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20AllowanceX_noncanon_owner {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (allowanceOwnerWord I)
      (UInt256.land (allowanceOwnerWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_dec1874_owner
    (σ := σ) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20AllowanceX_noncanon_spender {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (allowanceSpenderWord I)
      (UInt256.land (allowanceSpenderWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20AllowanceX_dec1874_spender
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonOwner hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20AllowanceSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_allowance {cd : ByteArray}
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some allowanceTransition := by
  have hcd := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [transferTransition, approveTransition, transferFromTransition, balanceOfTransition])
    (post := [totalSupplyTransition])
    rfl rfl ?_ (by rw [selectorOf, erc20AllowanceSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, erc20TransferSelectorBytes, hcd]; decide
  · rw [selectorOf, erc20ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, erc20TransferFromSelectorBytes, hcd]; decide
  · rw [selectorOf, erc20BalanceOfSelectorBytes, hcd]; decide

theorem erc20AllowanceBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc20Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork erc20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨322⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork erc20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20AllowanceSelector_size hsel
  have hd := erc20Dispatch_allowance (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus
      · by_cases hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus
        · have hdec := erc20Decode_allowance_ok (I := I) hsz68 hbig hcanonOwner hcanonSpender
          have hbody :
              ExecTransitionBody fork erc20Config erc20Contract
                (initState σ (Sat256.ofUInt256 g) A I)
                (allowanceStore I)
                allowanceTransition.body
                (.returned { contract := erc20Contract, locals := allowanceStore I }
                  (initState σ (Sat256.ofUInt256 g) A I)
                  (some [(.int (Int.ofNat (allowanceWord σ I).toNat))])) := by
            simpa [allowanceWord, allowanceSlot, initState, Stele.EVM.storageLoad,
              State.lookupAccount] using! erc20AllowanceBodyReturns
                (initState σ (Sat256.ofUInt256 g) A I) I
                (by simp only [initState]; exact hwv)
          exact (erc20X_allowance (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonOwner hcanonSpender hreach)
            |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
              (returnEquiv_of_encode (uint256ReturnEncoding (allowanceWord σ I)))
        · have hdec := erc20Decode_allowance_none_noncanon_spender
            (I := I) hsz68 hbig hcanonOwner hcanonSpender
          have hnc : UInt256.eq (allowanceSpenderWord I)
              (UInt256.land (allowanceSpenderWord I) erc20AddrMask) = ⟨0⟩ :=
            uInt256_eq_zero_of_ne (fun he => hcanonSpender (solcAddrCanonical_of_clean he))
          exact (erc20AllowanceX_noncanon_spender (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonOwner hnc hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      · have hdec := erc20Decode_allowance_none_noncanon_owner (I := I) hsz68 hbig hcanonOwner
        have hnc : UInt256.eq (allowanceOwnerWord I)
            (UInt256.land (allowanceOwnerWord I) erc20AddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonOwner (solcAddrCanonical_of_clean he))
        exact (erc20AllowanceX_noncanon_owner (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc20Decode_allowance_none_huge (I := I) hbigge
      exact (erc20AllowanceX_hugearg (g := Sat256.ofUInt256 g) hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc20Decode_allowance_none_short (I := I) hsz4 hshort
    exact (erc20AllowanceX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end ERC20
