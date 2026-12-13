import Examples.ERC20.Common

/-! # ERC20 — `balanceOf(address)`

The bytecode run is 226 → the `(address)` decoder (2178) → 247 → 1345 (hash `owner ++ 0`,
`SLOAD`) → 252 → the `uint256` encoder → 265 `RETURN`, all generated block summaries; a short,
oversized or non-canonical argument reverts in the decoder. -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The raw ABI word of `balanceOf`'s `owner` argument. -/
abbrev balanceOfOwnerWord (cd : ByteArray) : U256 := calldataWord cd 4

abbrev balanceOfOwnerValue (cd : ByteArray) : Value :=
  .address (toAddressMasked (balanceOfOwnerWord cd))

abbrev balanceOfStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "owner" (balanceOfOwnerValue cd)

/-- The slot of `balanceOf[owner]`. -/
def balanceOfSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (balanceOfOwnerWord cd)))

/-- The word `balanceOf(owner)` returns. -/
abbrev balanceOfWord (state : TransactionState) (msg : Message fork) : U256 :=
  solcSlotWord state msg (balanceOfSlot msg.data)

theorem erc20Decode_balanceOf_ok {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord cd).toNat < 2 ^ 160) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes cd = some (balanceOfStore cd) := by
  show decodeCalldata ["owner"] [.elem .address] cd = _
  rw [decodeCalldata_address_ok hsz36 hbig (addressModulus_eq ▸ hcanon),
    toBE_twenty_eq_toAddressMasked]

theorem erc20Decode_balanceOf_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 36) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes cd = none :=
  decodeCalldata_address_none_short hsz4 hshort

theorem erc20Decode_balanceOf_none_noncanon {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (balanceOfOwnerWord cd).toNat < 2 ^ 160) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes cd = none :=
  decodeCalldata_address_none_noncanon hsz36 hbig (addressModulus_eq ▸ hnc)

theorem erc20Decode_balanceOf_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes cd = none :=
  decodeCalldata_address_none_huge hbig

theorem balanceOfStore_owner (cd : ByteArray) :
    (balanceOfStore cd).get? "owner" = some (balanceOfOwnerValue cd) := by
  simp [balanceOfStore]

/-- The Stele `balanceOf(owner)` body returns the word at `owner`'s balance slot. -/
theorem erc20BalanceOfBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (cd : ByteArray) (h : evm.message.value = 0) :
    ExecTransitionBody fork erc20Config erc20Contract evm (balanceOfStore cd)
      balanceOfTransition.body
      (.returned { contract := erc20Contract, locals := balanceOfStore cd, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load (balanceOfSlot cd)).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := erc20StorageLayout)
        (hbase := by simp [balanceOfRef]) (t := .int uint256Int)
        (her := by
          simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
            balanceOfStore, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure,
            evalExpr?])
        (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
        (storageLocLoad_uint256 (ownStorage evm) _))

/-! ## The bytecode run -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- At the `(address)` decoder (pc 2178), returning to 247. -/
theorem erc20BalanceOfX_toDecoder (hreach : AtEntry fork msg state substate g 226) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 2178
      (4 :: erc20CalldataEnd msg :: 247 :: 252 :: [solcSelectorWord msg]) solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, erc20_block_226 hF (by rd_ov) h⟩

/-- A canonical `owner`: the getter returns its balance word, the state untouched. -/
theorem erc20X_balanceOf (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (balanceOfOwnerWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 226) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (balanceOfWord state msg)) := by
  obtain ⟨_, h⟩ := erc20BalanceOfX_toDecoder hF hreach
  obtain ⟨_, h247⟩ := erc20DecAddrOk hF h (erc20LenCheckOk msg (n := 1) hsz36 hbig hsize)
    hcanon (by jump_dest) (by simp)
  obtain ⟨_, -, h252⟩ := erc20_block_1345 hF (by rd_ov)
    (holds_writeWord_slot_key solcFreePtrMem_mod)
    (by rw [ByteArray.size_append, size_wordBytes, size_wordBytes]) (by jump_dest)
    (erc20_block_247 hF (by rd_ov) h247)
  have hm : MemOk (writeWord (writeWord solcFreePtrMem 32 0) 0 (balanceOfOwnerWord msg.data)) :=
    (memOk_solcFreePtrMem.writeWord (a := 32) _ (by decide)).writeWord (a := 0) _ (by decide)
  have hret := erc20ReturnUint252 hF hm h252 (by simp)
  rwa [balanceOfKeccakSlot hcanon] at hret

/-- Call data shorter than one argument word: the decoder reverts. -/
theorem erc20BalanceOfX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 36)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 226) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20BalanceOfX_toDecoder hF hreach
  erc20DecAddrShort hF h (erc20LenCheckShort msg (n := 1) hsz4 hshort hsize (by decide))
    (by simp)

/-- Call data of at least `2^255 + 4` bytes: the decoder's signed length check reverts. -/
theorem erc20BalanceOfX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 226) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20BalanceOfX_toDecoder hF hreach
  erc20DecAddrShort hF h (erc20LenCheckHuge msg (n := 1) hbig hsize (by decide)) (by simp)

/-- A non-canonical `owner` word: the decoder reverts. -/
theorem erc20BalanceOfX_noncanon (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (balanceOfOwnerWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 226) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20BalanceOfX_toDecoder hF hreach
  erc20DecAddrNoncanon hF h (erc20LenCheckOk msg (n := 1) hsz36 hbig hsize) hnc (by simp)

end Runs

/-! ## Refinement -/

theorem erc20BalanceOfSelector_size {msg : Message fork} (hsel : selIs msg balanceOfSel) :
    4 ≤ msg.data.size :=
  selIs_size rfl hsel

theorem erc20Dispatch_balanceOf {cd : ByteArray} (hsel : (balanceOfSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some balanceOfTransition := by
  have hcd : cd.extract 0 4 = balanceOfSel := (byteArray_eq_of_beq hsel).symm
  rw [erc20Dispatch_eq, hcd]; decide +kernel

/-- `balanceOf(address)` refines its transition. -/
theorem erc20BalanceOfBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg balanceOfSel) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have hreach := erc20ReachBalanceOf hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := erc20BalanceOfSelector_size hsel
  have hd := erc20Dispatch_balanceOf hsel
  by_cases hsz36 : 36 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon : (balanceOfOwnerWord msg.data).toNat < 2 ^ 160
      · have hbody := erc20BalanceOfBodyReturns (imms := ∅) (startFrame msg state substate g)
          msg.data hwv
        rw [storage_initState_load] at hbody
        exact (erc20X_balanceOf hF hsz36 hbig hsize hcanon hreach).reEquivExecution hd
          (erc20Decode_balanceOf_ok hsz36 hbig hcanon) hbody
          (returnEquiv_of_encode (uint256ReturnEncoding _))
      · exact (erc20BalanceOfX_noncanon hF hsz36 hbig hsize hcanon hreach).reEquivDecodingFailed
          hd (erc20Decode_balanceOf_none_noncanon hsz36 hbig hcanon)
    · exact (erc20BalanceOfX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (erc20Decode_balanceOf_none_huge (by omega))
  · exact (erc20BalanceOfX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (erc20Decode_balanceOf_none_short hsz4 (by omega))

end ERC20
