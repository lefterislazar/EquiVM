import Examples.VyperERC20.Common

/-! # Vyper ERC20 — `allowance(address,address)`

The bytecode run is bucket 6 (681) → 693 (call value and call data size) → 703 and 714 (the
address checks of the two arguments) → 728 (the nested mapping hash, `SLOAD`, `RETURN`), all
generated block summaries.  A non-zero call value, short call data or a non-canonical address
reverts at 801. -/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.VyperERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The raw ABI words of the `owner` and `spender` arguments. -/
abbrev allowanceOwnerWord (cd : ByteArray) : U256 := calldataWord cd 4
abbrev allowanceSpenderWord (cd : ByteArray) : U256 := calldataWord cd 36

abbrev allowanceStore (cd : ByteArray) : Store :=
  ((∅ : Store).insert "owner" (.address (toAddressMasked (allowanceOwnerWord cd)))).insert
    "spender" (.address (toAddressMasked (allowanceSpenderWord cd)))

/-- The allowance slot of the two arguments. -/
abbrev allowanceArgSlot (cd : ByteArray) : U256 :=
  erc20AllowanceSlot (.address (toAddressMasked (allowanceOwnerWord cd)))
    (.address (toAddressMasked (allowanceSpenderWord cd)))

theorem vyperERC20Decode_allowance_ok {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hc0 : (allowanceOwnerWord cd).toNat < 2 ^ 160)
    (hc1 : (allowanceSpenderWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata?
      (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes cd = some (allowanceStore cd) := by
  show decodeCalldataWithMode .vyper ["owner", "spender"] [.elem .address, .elem .address] cd = _
  rw [decodeCalldataWithMode_vyper_address_address_ok hsz hc0 hc1, toBE_twenty_eq_toAddressMasked,
    toBE_twenty_eq_toAddressMasked]

theorem vyperERC20Decode_allowance_short {cd : ByteArray} (hsz4 : 4 ≤ cd.size)
    (hsz : cd.size < 68) :
    vyperERC20Config.externalABI.decodeCalldata?
      (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_address_none_short hsz4 hsz

theorem vyperERC20Decode_allowance_noncanon0 {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hnc : ¬ (allowanceOwnerWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata?
      (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_address_none_noncanon0 hsz hnc

theorem vyperERC20Decode_allowance_noncanon1 {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hc0 : (allowanceOwnerWord cd).toNat < 2 ^ 160)
    (hnc : ¬ (allowanceSpenderWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata?
      (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_address_address_none_noncanon1 hsz hc0 hnc

/-- The Stele `allowance(owner, spender)` body returns the allowance word. -/
theorem vyperERC20AllowanceBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (cd : ByteArray) (h : evm.message.value = 0) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (allowanceStore cd)
      ERC20.allowanceTransition.body
      (.returned { contract := erc20Contract, locals := allowanceStore cd, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load (allowanceArgSlot cd)).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_allowance rfl (by simp)
        (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert])
        (by simp [evalExpr?, EvalResult.ofOption]))

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The EVM `allowance(owner, spender)` run returns the allowance word, the state untouched. -/
theorem vyperERC20X_allowance (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (allowanceOwnerWord msg.data).toNat < 2 ^ 160)
    (hc1 : (allowanceSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 693 6) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (state.getStorage msg.currentTarget (U256.toBeBytes
        (allowanceArgSlot msg.data)))) := by
  obtain ⟨_, h⟩ := hreach
  have hmod := dispMem_mod 6 (by decide)
  have h1 := vyperERC20_block_714_fallthrough hF (by rd_ov) (shr160_eq_zero hc1)
    (vyperERC20_block_703_fallthrough hF (by rd_ov) (shr160_eq_zero hc0)
      (vyperERC20_block_693_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h))
  -- the memories the run passes through
  have m1 := size_writeWord_mod hmod 64 (allowanceOwnerWord msg.data)
  have m2 := size_writeWord_mod m1 96 (allowanceSpenderWord msg.data)
  have h735 : Holds (writeWord (writeWord (dispMem 6) 64 (allowanceOwnerWord msg.data)) 96
      (allowanceSpenderWord msg.data)) 64 (wordBytes (allowanceOwnerWord msg.data)) :=
    (holds_writeWord hmod 64 _).writeWord m1 _ (by simp)
  have h748 : Holds (writeWord (writeWord (writeWord (writeWord (dispMem 6) 64
      (allowanceOwnerWord msg.data)) 96 (allowanceSpenderWord msg.data)) 32
      (allowanceOwnerWord msg.data)) 0 1) 96 (wordBytes (allowanceSpenderWord msg.data)) :=
    (((holds_writeWord m1 96 _).writeWord m2 _ (by simp)).writeWord
      (by mem_mod) _ (by simp))
  have h2 := vyperERC20_block_728 hF (by rd_ov) h735
    (holds_writeWord_slot_key (by mem_mod)) (by simp) h748
    (holds_writeWord_slot_key (by mem_mod)) (by simp)
    (holds_writeWord (by mem_mod) 128 _) (size_wordBytes _) h1
  rwa [allowanceOwnerSlot_word hc0, allowanceSlot_word _ hc1] at h2

theorem vyperERC20X_allowance_guard (hg : msg.value ≠ 0 ∨ msg.data.size < 68)
    (hreach : AtEntry fork msg state substate g 693 6) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_693_taken hF (by rd_ov)
    (hg.elim guard_ne_zero_value (guard_ne_zero_short (by decide))) h)

theorem vyperERC20X_allowance_noncanon0 (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hnc : ¬ (allowanceOwnerWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 693 6) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_703_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_693_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h))

theorem vyperERC20X_allowance_noncanon1 (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc0 : (allowanceOwnerWord msg.data).toNat < 2 ^ 160)
    (hnc : ¬ (allowanceSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 693 6) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_714_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_703_fallthrough hF (by rd_ov) (shr160_eq_zero hc0)
      (vyperERC20_block_693_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h)))

end Runs

theorem vyperERC20Dispatch_allowance {cd : ByteArray}
    (hsel : (allowanceSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.allowanceTransition := by
  have hcd : cd.extract 0 4 = allowanceSel := (byteArray_eq_of_beq hsel).symm
  rw [vyperERC20Dispatch_eq, hcd]; decide +kernel

/-- `allowance(address,address)` refines its transition. -/
theorem vyperERC20AllowanceBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = vyperERC20Bytecode)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg allowanceSel) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract msg state substate g held := by
  have hreach := vyperERC20ReachAllowance hF (state := state) (substate := substate) hcode held hsel
  have hd := vyperERC20Dispatch_allowance hsel
  have hsz4 := selIs_size rfl hsel
  by_cases hwv : msg.value = 0
  · by_cases hsz : 68 ≤ msg.data.size
    · by_cases hc0 : (allowanceOwnerWord msg.data).toNat < 2 ^ 160
      · by_cases hc1 : (allowanceSpenderWord msg.data).toNat < 2 ^ 160
        · have hbody := vyperERC20AllowanceBodyReturns (imms := ∅)
            (startFrame msg state substate g) msg.data hwv
          rw [storage_initState_load] at hbody
          exact (vyperERC20X_allowance hF hwv hsz hsize hc0 hc1 hreach).reEquivExecution hd
            (vyperERC20Decode_allowance_ok hsz hc0 hc1) hbody
            (returnEquiv_of_encode (uint256ReturnEncoding _))
        · exact (vyperERC20X_allowance_noncanon1 hF hwv hsz hsize hc0 hc1
            hreach).reEquivDecodingFailed hd (vyperERC20Decode_allowance_noncanon1 hsz hc0 hc1)
      · exact (vyperERC20X_allowance_noncanon0 hF hwv hsz hsize hc0 hreach).reEquivDecodingFailed
          hd (vyperERC20Decode_allowance_noncanon0 hsz hc0)
    · exact (vyperERC20X_allowance_guard hF (Or.inr (by omega)) hreach).reEquivDecodingFailed hd
        (vyperERC20Decode_allowance_short hsz4 (by omega))
  · exact Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hd
      (fun _ => vyperERC20BodyReverts_nonPayable _ (by simp [erc20Contract]) _ _ hwv)
      (vyperERC20X_allowance_guard hF (Or.inl hwv) hreach)

end VyperERC20
