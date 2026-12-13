import Examples.VyperERC20.Common

/-! # Vyper ERC20 — `balanceOf(address)`

The bytecode run is bucket 0 (623) → 635 (call value and call data size) → 645 (the address check
of the argument) → 656 (the mapping hash, `SLOAD`, `RETURN`), all generated block summaries.  A
non-zero call value, short call data or a non-canonical address reverts at 801. -/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.VyperERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The raw ABI word of the `owner` argument. -/
abbrev balanceOfOwnerWord (cd : ByteArray) : U256 := calldataWord cd 4

abbrev balanceOfStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "owner" (.address (toAddressMasked (balanceOfOwnerWord cd)))

theorem vyperERC20Decode_balanceOf_ok {cd : ByteArray} (hsz : 36 ≤ cd.size)
    (hcanon : (balanceOfOwnerWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (ERC20.balanceOfTransition.params.map Param.name)
      (transitionSignature ERC20.balanceOfTransition).paramTypes cd = some (balanceOfStore cd) := by
  show decodeCalldataWithMode .vyper ["owner"] [.elem .address] cd = _
  rw [decodeCalldataWithMode_vyper_address_ok hsz hcanon, toBE_twenty_eq_toAddressMasked]

theorem vyperERC20Decode_balanceOf_short {cd : ByteArray} (hsz4 : 4 ≤ cd.size) (hsz : cd.size < 36) :
    vyperERC20Config.externalABI.decodeCalldata? (ERC20.balanceOfTransition.params.map Param.name)
      (transitionSignature ERC20.balanceOfTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_none_short hsz4 hsz

theorem vyperERC20Decode_balanceOf_noncanon {cd : ByteArray} (hsz : 36 ≤ cd.size)
    (hnc : ¬ (balanceOfOwnerWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (ERC20.balanceOfTransition.params.map Param.name)
      (transitionSignature ERC20.balanceOfTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_none_noncanon hsz hnc

/-- The Stele `balanceOf(owner)` body returns the owner's balance word. -/
theorem vyperERC20BalanceOfBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (cd : ByteArray) (h : evm.message.value = 0) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (balanceOfStore cd)
      ERC20.balanceOfTransition.body
      (.returned { contract := erc20Contract, locals := balanceOfStore cd, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load
          (erc20BalanceOfSlot (.address (toAddressMasked (balanceOfOwnerWord cd))))).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_balanceOf rfl (by simp) (by simp [evalExpr?, EvalResult.ofOption]))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The EVM `balanceOf(owner)` run returns the owner's balance word, the state untouched. -/
theorem vyperERC20X_balanceOf (hwv : msg.value = 0) (hsz : 36 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (balanceOfOwnerWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 635 0) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (state.getStorage msg.currentTarget (U256.toBeBytes
        (erc20BalanceOfSlot (.address (toAddressMasked (balanceOfOwnerWord msg.data))))))) := by
  obtain ⟨_, h⟩ := hreach
  have hmod := dispMem_mod 0 (by decide)
  have h1 := vyperERC20_block_645_fallthrough hF (by rd_ov) (shr160_eq_zero hcanon)
    (vyperERC20_block_635_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h)
  have hk := holds_writeWord_slot_key (key := 0) (slot := balanceOfOwnerWord msg.data)
    (mem := writeWord (dispMem 0) 64 (balanceOfOwnerWord msg.data))
    (size_writeWord_mod hmod 64 _)
  have h2 := vyperERC20_block_656 hF (by rd_ov) (holds_writeWord hmod 64 _) hk
    (by simp) (holds_writeWord (by mem_mod) 96 _) (size_wordBytes _) h1
  rwa [balanceOfSlot_word hcanon] at h2

theorem vyperERC20X_balanceOf_guard (hg : msg.value ≠ 0 ∨ msg.data.size < 36)
    (hreach : AtEntry fork msg state substate g 635 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_635_taken hF (by rd_ov)
    (hg.elim guard_ne_zero_value (guard_ne_zero_short (by decide))) h)

theorem vyperERC20X_balanceOf_noncanon (hwv : msg.value = 0) (hsz : 36 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hnc : ¬ (balanceOfOwnerWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 635 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_645_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_635_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h))

end Runs

theorem vyperERC20Dispatch_balanceOf {cd : ByteArray}
    (hsel : (balanceOfSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.balanceOfTransition := by
  have hcd : cd.extract 0 4 = balanceOfSel := (byteArray_eq_of_beq hsel).symm
  rw [vyperERC20Dispatch_eq, hcd]; decide +kernel

/-- `balanceOf(address)` refines its transition. -/
theorem vyperERC20BalanceOfBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = vyperERC20Bytecode)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg balanceOfSel) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract msg state substate g held := by
  have hreach := vyperERC20ReachBalanceOf hF (state := state) (substate := substate) hcode held hsel
  have hd := vyperERC20Dispatch_balanceOf hsel
  have hsz4 := selIs_size rfl hsel
  by_cases hwv : msg.value = 0
  · by_cases hsz : 36 ≤ msg.data.size
    · by_cases hcanon : (balanceOfOwnerWord msg.data).toNat < 2 ^ 160
      · have hbody := vyperERC20BalanceOfBodyReturns (imms := ∅) (startFrame msg state substate g)
          msg.data hwv
        rw [storage_initState_load] at hbody
        exact (vyperERC20X_balanceOf hF hwv hsz hsize hcanon hreach).reEquivExecution hd
          (vyperERC20Decode_balanceOf_ok hsz hcanon) hbody
          (returnEquiv_of_encode (uint256ReturnEncoding _))
      · exact (vyperERC20X_balanceOf_noncanon hF hwv hsz hsize hcanon hreach).reEquivDecodingFailed
          hd (vyperERC20Decode_balanceOf_noncanon hsz hcanon)
    · exact (vyperERC20X_balanceOf_guard hF (Or.inr (by omega)) hreach).reEquivDecodingFailed hd
        (vyperERC20Decode_balanceOf_short hsz4 (by omega))
  · exact Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hd
      (fun _ => vyperERC20BodyReverts_nonPayable _ (by simp [erc20Contract]) _ _ hwv)
      (vyperERC20X_balanceOf_guard hF (Or.inl hwv) hreach)

end VyperERC20
