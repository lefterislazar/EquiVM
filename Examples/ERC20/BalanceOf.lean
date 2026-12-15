import Examples.ERC20.Common
import Reasoning.Storage

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace ERC20

/-! ## ABI decode and source-level body for `balanceOf(address)` -/

/-- The raw ABI word for `balanceOf`'s `owner` argument. -/
abbrev balanceOfOwnerWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

abbrev balanceOfOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)

abbrev balanceOfStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "owner" (balanceOfOwnerValue I)

def balanceOfSlot (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat))

def balanceOfWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (balanceOfSlot I) ⟨0⟩)

theorem erc20Decode_balanceOf_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = some (balanceOfStore I) := by
  show decodeCalldata ["owner"] [addr] I.calldata = _
  simpa [balanceOfStore, balanceOfOwnerValue, balanceOfOwnerWord, calldataWord]
    using! decodeCalldata_address_ok (cd := I.calldata) (x := "owner") hsz36 hbig hcanon

theorem erc20Decode_balanceOf_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_short (cd := I.calldata) (x := "owner") hsz4 hshort

theorem erc20Decode_balanceOf_none_noncanon {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner"] [addr] I.calldata = none
  simpa [addr, balanceOfOwnerWord, calldataWord]
    using decodeCalldata_address_none_noncanon (cd := I.calldata) (x := "owner") hsz36 hbig hnc

theorem erc20Decode_balanceOf_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_huge (cd := I.calldata) (x := "owner") hbig

theorem balanceOfStore_owner (I : ExecutionEnv) :
    (balanceOfStore I).get? "owner" = some (balanceOfOwnerValue I) := by
  simp [balanceOfStore, balanceOfOwnerValue]

theorem erc20BalanceOfBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork erc20Config erc20Contract evm (balanceOfStore I) balanceOfTransition.body
      (.returned { contract := erc20Contract, locals := balanceOfStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (balanceOfSlot I)).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
        (hbase := by simp [balanceOfStore, balanceOfRef])
        (her := by
          simp [evalStorageRef, evalStorageRefStep, balanceOfRef, balanceOfStore,
            balanceOfOwnerValue, valueToKey?, EvalResult.seqList, EvalResult.bind,
            EvalResult.ofOption, bind, pure, evalExpr?])
        (hty := by simp [storageTypeAt?, erc20Contract, erc20StorageDecls, uint256Storage,
          storageTypeStep?])
        (hloc := erc20Config_storage_balanceOf
          (.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)))]
      simp [show erc20Uint256Loc = uint256Loc from rfl,
        balanceOfSlot, storageLocLoad_uint256])

/-! ## EVM scratch memory for the `balanceOf` mapping access -/

/-- Memory after `balanceOf` stores base slot `0` at scratch offset `0x20`. -/
def balanceOfBaseSlotMem : ByteArray :=
  (UInt256.toByteArray (⟨0⟩ : UInt256)).write 0 solcFreePtrMem 32 32

/-- Memory after `balanceOf` stores the owner key at scratch offset `0x00`. -/
def balanceOfHashMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray owner).write 0 balanceOfBaseSlotMem 0 32

theorem balanceOfBaseSlotMem_size : balanceOfBaseSlotMem.size = 96 := by
  unfold balanceOfBaseSlotMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem balanceOfHashMem_size (owner : UInt256) : (balanceOfHashMem owner).size = 96 := by
  unfold balanceOfHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [balanceOfBaseSlotMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, balanceOfBaseSlotMem_size, toByteArray_size]
  omega

theorem balanceOfBaseSlotMem_read32 :
    balanceOfBaseSlotMem.readWithPadding 32 32 = UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold balanceOfBaseSlotMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    show (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
          rw [toByteArray_size])]

theorem balanceOfBaseSlotMem_read64 :
    balanceOfBaseSlotMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold balanceOfBaseSlotMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega) (by omega)
      (by rw [solcFreePtrMem_size]),
    solcFreePtrMem_read64]

theorem balanceOfHashMem_read0 (owner : UInt256) :
    (balanceOfHashMem owner).readWithPadding 0 32 = UInt256.toByteArray owner := by
  unfold balanceOfHashMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner from by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray owner).size ≤ 32
        rw [toByteArray_size])]

theorem balanceOfHashMem_read32 (owner : UInt256) :
    (balanceOfHashMem owner).readWithPadding 32 32 = UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold balanceOfHashMem
  rw [write32_read_above _ _ 0 32 (by rw [toByteArray_size]) (by omega)
      (by omega) (by rw [balanceOfBaseSlotMem_size]; omega),
    balanceOfBaseSlotMem_read32]

theorem balanceOfHashMem_read64 (owner : UInt256) :
    (balanceOfHashMem owner).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold balanceOfHashMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size]) (by omega)
      (by omega) (by rw [balanceOfBaseSlotMem_size]),
    balanceOfBaseSlotMem_read64]

theorem balanceOfHashMem_read0_64 (owner : UInt256) :
    (balanceOfHashMem owner).readWithPadding 0 64 =
      UInt256.toByteArray owner ++ UInt256.toByteArray (⟨0⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [balanceOfHashMem_size]; omega)]
  unfold balanceOfHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega)]
  have hownerFull :
      (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase32 :
      (balanceOfBaseSlotMem.extract 32 (balanceOfBaseSlotMem.size)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    rw [extract_extract_BA, show 32 + 0 = 32 from rfl,
      show min (32 + 32) balanceOfBaseSlotMem.size = 64 from by
        rw [balanceOfBaseSlotMem_size]; rfl]
    have hread := balanceOfBaseSlotMem_read32
    rw [readWithPadding_eq_extract _ 32 (by rw [balanceOfBaseSlotMem_size]; omega)] at hread
    exact hread
  have hleft0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    show balanceOfBaseSlotMem.data.extract 0 0 = #[]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hleft0, ByteArray.empty_append, hownerFull]
  rw [extract_append_span (UInt256.toByteArray owner)
      (balanceOfBaseSlotMem.extract 32 balanceOfBaseSlotMem.size) 0 64
      (by omega) (by rw [toByteArray_size]; omega)]
  rw [show (UInt256.toByteArray owner).size = 32 from toByteArray_size owner]
  rw [show 64 - 32 = 32 from rfl]
  rw [hownerFull, hbase32]

theorem balanceOfKeccakSlot (I : ExecutionEnv)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (balanceOfOwnerWord I)).readWithPadding 0 64)))
      = balanceOfSlot I := by
  rw [balanceOfHashMem_read0_64]
  unfold balanceOfSlot erc20BalanceOfSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanon]
  exact mappingSlot_single (balanceOfOwnerWord I) ⟨0⟩

/-! ## EVM trace for `balanceOf(address)` -/

/-- Wrapper pc 226 sets up calldata bounds for `balanceOf(address)` and jumps to the
    one-address tuple decoder at pc 2178. -/
theorem erc20BalanceOfX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2178⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨247⟩, ⟨252⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := hreach
  have rd' := erc20Blocks.erc20_block_226 (by rd_stack) rd
  simp only [rd_block] at rd'
  rw [uadd_word_usub_ofNat_word (c := UInt256.ofNat 4)
    (by rw [show (UInt256.ofNat 4).toNat = 4 from rfl]; exact hsz4) hsize] at rd'
  exact ⟨_, _, rd'⟩

/-- The one-address tuple decoder accepts calldata with at least one static word and jumps to the
    address element decoder at pc 1874. -/
theorem erc20BalanceOfX_dec1874 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨0⟩, UInt256.ofNat I.calldata.size, ⟨2212⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩,
          UInt256.ofNat I.calldata.size, ⟨247⟩, ⟨252⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨k, C, rd⟩ := erc20BalanceOfX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) (by omega) hsize hreach
  exact ⟨_, _, erc20Blocks.erc20_block_2199 (by rd_stack)
    (erc20Blocks.erc20_block_2178_taken (by rd_stack) (by erw [hslt]; decide) rd)⟩

/-- The `owner` address decode (success): one application of the shared `RD.erc20DecodeAddrOk`
    routine. -/
theorem erc20BalanceOfX_dec2212 {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨2212⟩
        [balanceOfOwnerWord I, ⟨0⟩, ⟨0⟩, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨247⟩, ⟨252⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20BalanceOfX_dec1874
    (σ := σ) (A := A) (g := g) (sel := sel) hsz36 hsize hszhi hreach
  exact RD.erc20DecodeAddrOk rd hcanon (by jump_dest) (by evm_ov)

/-- The one-address tuple decoder returns to the external wrapper, which jumps to the internal
    `balanceOf` body at pc 1345. -/
theorem erc20BalanceOfX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨1345⟩
        [balanceOfOwnerWord I, ⟨252⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20BalanceOfX_dec2212
    (σ := σ) (A := A) (g := g) (sel := sel) hsz36 hsize hszhi hcanon hreach
  exact ⟨_, _, erc20Blocks.erc20_block_247 (by rd_stack)
    (erc20Blocks.erc20_block_2212 (by rd_stack) (by jump_dest) rd)⟩

open erc20Blocks in
/-- The EVM `balanceOf(address)` path loads the explicit mapping slot and returns it as a single
    ABI word. -/
theorem erc20X_balanceOf {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc20Bytecode g (initState σ g A I) σ
      (UInt256.toByteArray (balanceOfWord σ I)) := by
  obtain ⟨k, C, r0⟩ := erc20BalanceOfX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel) hsz36 hsize hszhi hcanon hreach
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64) (balanceOfHashMem (balanceOfOwnerWord I))
      = balanceOfSlot I := balanceOfKeccakSlot I hcanon
  obtain ⟨_, _, r1⟩ := erc20_block_1345 (by rd_stack) (by jump_dest) r0
  have r1 := r1.erc20Cast (stk' := [balanceOfWord σ I, ⟨252⟩, sel])
    (mem' := balanceOfHashMem (balanceOfOwnerWord I))
    (by simp only [rd_block, balanceOfWord]; rw [← hk]; rfl) rfl rfl
  have r2 := erc20_block_252 (by rd_stack) r1
  obtain ⟨_, _, _, r3⟩ := erc20EncodeUint256 r2 (by jump_dest) (by simp)
  have r4 := erc20_block_265 (by rd_stack) r3
  rw [memLoad64_of_read (by rw [balanceOfHashMem_size]; decide)
      (balanceOfHashMem_read64 (balanceOfOwnerWord I)),
    erc20ReturnRead _ _ (by decide) (balanceOfHashMem_size _) (balanceOfHashMem_read64 _)] at r4
  exact r4

/-! ## Decode-failure traces and top-level body theorem -/

theorem erc20BalanceOfX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
  obtain ⟨k, C, rd⟩ := erc20BalanceOfX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_2191 (by rd_stack)
    (erc20Blocks.erc20_block_2178_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20BalanceOfX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  obtain ⟨k, C, rd⟩ := erc20BalanceOfX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact erc20Blocks.erc20_block_1800 (by rd_stack) (erc20Blocks.erc20_block_2191 (by rd_stack)
    (erc20Blocks.erc20_block_2178_fallthrough (by rd_stack) (by erw [hslt]; decide) rd))

theorem erc20BalanceOfX_noncanon {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (balanceOfOwnerWord I)
      (UInt256.land (balanceOfOwnerWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc20Bytecode I g (initState σ g A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc20Bytecode g (initState σ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20BalanceOfX_dec1874
    (σ := σ) (A := A) (g := g) (sel := sel) hsz36 hsize hszhi hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20BalanceOfSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_balanceOf {cd : ByteArray}
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some balanceOfTransition := by
  have hcd := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [transferTransition, approveTransition, transferFromTransition])
    (post := [allowanceTransition, totalSupplyTransition])
    rfl rfl ?_ (by rw [selectorOf, erc20BalanceOfSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, erc20TransferSelectorBytes, hcd]; decide
  · rw [selectorOf, erc20ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, erc20TransferFromSelectorBytes, hcd]; decide

theorem erc20BalanceOfBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc20Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork erc20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨226⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork erc20Config erc20Contract
      σ g A I := by
  have hsz4 := erc20BalanceOfSelector_size hsel
  have hd := erc20Dispatch_balanceOf (cd := I.calldata) hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_balanceOf_ok (I := I) hsz36 hbig hcanon
        have hbody :
            ExecTransitionBody fork erc20Config erc20Contract
              (initState σ (Sat256.ofUInt256 g) A I)
              (balanceOfStore I)
              balanceOfTransition.body
              (.returned { contract := erc20Contract, locals := balanceOfStore I }
                (initState σ (Sat256.ofUInt256 g) A I)
                (some [(.int (Int.ofNat (balanceOfWord σ I).toNat))])) := by
          simpa [balanceOfWord, balanceOfSlot, initState, Stele.EVM.storageLoad,
            State.lookupAccount] using! erc20BalanceOfBodyReturns
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
        exact (erc20X_balanceOf (g := Sat256.ofUInt256 g) hsz36 hsize hbig hcanon hreach)
          |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
            (returnEquiv_of_encode (uint256ReturnEncoding (balanceOfWord σ I)))
      · have hdec := erc20Decode_balanceOf_none_noncanon (I := I) hsz36 hbig hcanon
        have hnc : UInt256.eq (balanceOfOwnerWord I)
            (UInt256.land (balanceOfOwnerWord I) erc20AddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
        exact (erc20BalanceOfX_noncanon (g := Sat256.ofUInt256 g) hsz36 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc20Decode_balanceOf_none_huge (I := I) hbigge
      exact (erc20BalanceOfX_hugearg (g := Sat256.ofUInt256 g) hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec := erc20Decode_balanceOf_none_short (I := I) hsz4 hshort
    exact (erc20BalanceOfX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end ERC20
