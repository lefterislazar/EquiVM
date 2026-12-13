import Examples.ERC20.Common

/-! # ERC20 — `allowance(address,address)`

The bytecode run is 322 → the `(address,address)` decoder (2221) → 343 → 1768 (hash
`owner ++ 1`, then `spender ++ that`, `SLOAD`) → 348 → the `uint256` encoder → 361 `RETURN`, all
generated block summaries; a short, oversized or non-canonical argument reverts in the decoder. -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The raw ABI word of `allowance`'s `owner` argument. -/
abbrev allowanceOwnerWord (cd : ByteArray) : U256 := calldataWord cd 4

/-- The raw ABI word of `allowance`'s `spender` argument. -/
abbrev allowanceSpenderWord (cd : ByteArray) : U256 := calldataWord cd 36

abbrev allowanceOwnerValue (cd : ByteArray) : Value :=
  .address (toAddressMasked (allowanceOwnerWord cd))

abbrev allowanceSpenderValue (cd : ByteArray) : Value :=
  .address (toAddressMasked (allowanceSpenderWord cd))

abbrev allowanceStore (cd : ByteArray) : Store :=
  ((∅ : Store).insert "owner" (allowanceOwnerValue cd)).insert "spender" (allowanceSpenderValue cd)

/-- The slot of `allowance[owner][spender]`. -/
def allowanceSlot (cd : ByteArray) : U256 :=
  erc20AllowanceSlot (.address (toAddressMasked (allowanceOwnerWord cd)))
    (.address (toAddressMasked (allowanceSpenderWord cd)))

/-- The word `allowance(owner, spender)` returns. -/
abbrev allowanceWord (state : TransactionState) (msg : Message fork) : U256 :=
  solcSlotWord state msg (allowanceSlot msg.data)

theorem erc20Decode_allowance_ok {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon0 : (allowanceOwnerWord cd).toNat < 2 ^ 160)
    (hcanon1 : (allowanceSpenderWord cd).toNat < 2 ^ 160) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes cd = some (allowanceStore cd) := by
  show decodeCalldata ["owner", "spender"] [.elem .address, .elem .address] cd = _
  rw [decodeCalldata_address_address_ok hsz68 hbig (addressModulus_eq ▸ hcanon0)
    (addressModulus_eq ▸ hcanon1), toBE_twenty_eq_toAddressMasked, toBE_twenty_eq_toAddressMasked]

theorem erc20Decode_allowance_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 68) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes cd = none :=
  decodeCalldata_address_address_none_short hsz4 hshort

theorem erc20Decode_allowance_none_noncanon_owner {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (allowanceOwnerWord cd).toNat < 2 ^ 160) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes cd = none :=
  decodeCalldata_address_address_none_noncanon0 hsz68 hbig (addressModulus_eq ▸ hnc)

theorem erc20Decode_allowance_none_noncanon_spender {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon0 : (allowanceOwnerWord cd).toNat < 2 ^ 160)
    (hnc : ¬ (allowanceSpenderWord cd).toNat < 2 ^ 160) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes cd = none :=
  decodeCalldata_address_address_none_noncanon1 hsz68 hbig (addressModulus_eq ▸ hcanon0)
    (addressModulus_eq ▸ hnc)

theorem erc20Decode_allowance_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes cd = none :=
  decodeCalldata_address_address_none_huge hbig

/-- The Stele `allowance(owner, spender)` body returns the word at the allowance slot. -/
theorem erc20AllowanceBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (cd : ByteArray) (h : evm.message.value = 0) :
    ExecTransitionBody fork erc20Config erc20Contract evm (allowanceStore cd)
      allowanceTransition.body
      (.returned { contract := erc20Contract, locals := allowanceStore cd, immutables := imms }
        evm (some [(.int (Int.ofNat ((ownStorage evm).load (allowanceSlot cd)).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := erc20StorageLayout)
        (hbase := by simp [allowanceRef]) (t := .int uint256Int)
        (her := by
          simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef,
            allowanceStore, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure,
            evalExpr?, Std.HashMap.getElem?_insert, Std.HashMap.getElem_insert])
        (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_allowance _ _)
        (storageLocLoad_uint256 (ownStorage evm) _))

/-! ## The bytecode run -/

/-- The nested mapping slot solc hashes for canonical `owner` and `spender` words. -/
theorem allowanceKeccakSlot {o s : U256} (ho : o.toNat < 2 ^ 160) (hs : s.toNat < 2 ^ 160) :
    keccak (wordBytes s ++ wordBytes (keccak (wordBytes o ++ wordBytes 1))) =
      erc20AllowanceSlot (.address (toAddressMasked o)) (.address (toAddressMasked s)) := by
  simp only [erc20AllowanceSlot, erc20AllowanceOwnerSlot, erc20MappingSlot, keyValueToWord,
    erc20AddrWord ho, erc20AddrWord hs]

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

theorem erc20AllowanceX_toDecoder (hreach : AtEntry fork msg state substate g 322) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 2221
      (4 :: erc20CalldataEnd msg :: 343 :: 348 :: [solcSelectorWord msg]) solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, erc20_block_322 hF (by rd_ov) h⟩

/-- Canonical arguments: the getter returns the allowance word, the state untouched. -/
theorem erc20X_allowance (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256)
    (hcanon0 : (allowanceOwnerWord msg.data).toNat < 2 ^ 160)
    (hcanon1 : (allowanceSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 322) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (allowanceWord state msg)) := by
  obtain ⟨_, h⟩ := erc20AllowanceX_toDecoder hF hreach
  obtain ⟨_, h343⟩ := erc20DecAddrAddrOk hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize)
    hcanon0 hcanon1 (by jump_dest) (by simp)
  have hmod1 := size_writeWord_mod (size_writeWord_mod solcFreePtrMem_mod 32 1) 0
    (allowanceOwnerWord msg.data)
  obtain ⟨_, -, h348⟩ := erc20_block_1768 hF (by rd_ov)
    (holds_writeWord_slot_key solcFreePtrMem_mod)
    (by rw [ByteArray.size_append, size_wordBytes, size_wordBytes])
    (holds_writeWord_slot_key hmod1)
    (by rw [ByteArray.size_append, size_wordBytes, size_wordBytes]) (by jump_dest)
    (erc20_block_343 hF (by rd_ov) h343)
  have hm : MemOk (writeWord (writeWord (writeWord (writeWord solcFreePtrMem 32 1) 0
      (allowanceOwnerWord msg.data)) 32
      (keccak (wordBytes (allowanceOwnerWord msg.data) ++ wordBytes 1))) 0
      (allowanceSpenderWord msg.data)) :=
    ((((memOk_solcFreePtrMem.writeWord (a := 32) _ (by decide)).writeWord (a := 0) _
      (by decide)).writeWord (a := 32) _ (by decide)).writeWord (a := 0) _ (by decide))
  have hret := erc20ReturnUint348 hF hm h348 (by simp)
  rwa [allowanceKeccakSlot hcanon0 hcanon1] at hret

theorem erc20AllowanceX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 68)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 322) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20AllowanceX_toDecoder hF hreach
  erc20DecAddrAddrShort hF h (erc20LenCheckShort msg (n := 2) hsz4 hshort hsize (by decide))
    (by simp)

theorem erc20AllowanceX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 322) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20AllowanceX_toDecoder hF hreach
  erc20DecAddrAddrShort hF h (erc20LenCheckHuge msg (n := 2) hbig hsize (by decide)) (by simp)

theorem erc20AllowanceX_noncanon_owner (hsz68 : 68 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (allowanceOwnerWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 322) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20AllowanceX_toDecoder hF hreach
  erc20DecAddrAddrNoncanon0 hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize) hnc (by simp)

theorem erc20AllowanceX_noncanon_spender (hsz68 : 68 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon0 : (allowanceOwnerWord msg.data).toNat < 2 ^ 160)
    (hnc : ¬ (allowanceSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 322) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20AllowanceX_toDecoder hF hreach
  erc20DecAddrAddrNoncanon1 hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize) hcanon0 hnc
    (by simp)

end Runs

/-! ## Refinement -/

theorem erc20AllowanceSelector_size {msg : Message fork} (hsel : selIs msg allowanceSel) :
    4 ≤ msg.data.size :=
  selIs_size rfl hsel

theorem erc20Dispatch_allowance {cd : ByteArray} (hsel : (allowanceSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some allowanceTransition := by
  have hcd : cd.extract 0 4 = allowanceSel := (byteArray_eq_of_beq hsel).symm
  rw [erc20Dispatch_eq, hcd]; decide +kernel

/-- `allowance(address,address)` refines its transition. -/
theorem erc20AllowanceBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg allowanceSel) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have hreach := erc20ReachAllowance hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := erc20AllowanceSelector_size hsel
  have hd := erc20Dispatch_allowance hsel
  by_cases hsz68 : 68 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon0 : (allowanceOwnerWord msg.data).toNat < 2 ^ 160
      · by_cases hcanon1 : (allowanceSpenderWord msg.data).toNat < 2 ^ 160
        · have hbody := erc20AllowanceBodyReturns (imms := ∅) (startFrame msg state substate g)
            msg.data hwv
          rw [storage_initState_load] at hbody
          exact (erc20X_allowance hF hsz68 hbig hsize hcanon0 hcanon1 hreach).reEquivExecution hd
            (erc20Decode_allowance_ok hsz68 hbig hcanon0 hcanon1) hbody
            (returnEquiv_of_encode (uint256ReturnEncoding _))
        · exact (erc20AllowanceX_noncanon_spender hF hsz68 hbig hsize hcanon0 hcanon1
            hreach).reEquivDecodingFailed hd
            (erc20Decode_allowance_none_noncanon_spender hsz68 hbig hcanon0 hcanon1)
      · exact (erc20AllowanceX_noncanon_owner hF hsz68 hbig hsize hcanon0 hreach).reEquivDecodingFailed
          hd (erc20Decode_allowance_none_noncanon_owner hsz68 hbig hcanon0)
    · exact (erc20AllowanceX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (erc20Decode_allowance_none_huge (by omega))
  · exact (erc20AllowanceX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (erc20Decode_allowance_none_short hsz4 (by omega))

end ERC20
