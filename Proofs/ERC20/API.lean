import Proofs.ERC20.Invariant

/-!
# ERC20 — the supply invariant over the whole ABI

`Inv` is preserved by every call and established by the constructor:

* `erc20_steleExec_preserves_inv`: whatever the Stele dispatcher (`steleExec`) returns for any
  message and pre-frame, the returned frame's own storage satisfies `Inv` if the initial one did
  and the slots the call writes are unshared (`CallClean`);
* `erc20_steleCtorExec_establishes_inv` / `erc20_deployment_establishes_inv`: whatever the
  constructor returns from a fresh (all-balances-zero) frame satisfies `Inv`, assuming
  `SupplyClean` and `BalClean` for the deployer.

Each public function's body is taken apart statement by statement with the `execBlock_*_cons`
inversion lemmas of `Reasoning.SteleBody`, so the theorems cover *every* derivation of the
relational semantics.  On the success path the intermediate values are pinned by the evaluation
lemmas of `Examples/ERC20`, so the returned frame's storage reads as the post-state slot map whose
invariant is proved in `Proofs.ERC20.Invariant`; every other path reverts (or halts in static
mode) and returns no frame.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach

namespace ERC20

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## The bodies: whatever they return satisfies `Inv` -/

section Bodies

variable {evm evm' : Evm fork Meter} {cd : ByteArray} {imms : Store} {r : ExecResult fork Meter}

/-- `transfer`: every run that reaches a frame preserves `Inv`. -/
theorem transfer_block_inv (hcs : BalClean evm.message.caller) (hct : BalClean (transferTo cd))
    (h : ExecBlock fork erc20Config (transferF cd imms) evm transferTransition.body r)
    (hInv : Inv (ownStorage evm)) (hr : resultState? r = some evm') :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- require(balanceOf[msg.sender] >= value)
  rcases execBlock_require_cons h with rfl | ⟨hc, h⟩
  · simp at hr
  have henough : transferEnough evm cd := by
    have hc' := (evalExpr_transfer_require evm cd).symm.trans hc
    simpa using hc'
  -- balanceOf[msg.sender] -= value
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v₂, fr₂, evm₂, hv₂, ha₂, h⟩
  · simp at hr
  · simp at hr
  cases (evalExpr_transfer_debit evm cd henough).symm.trans hv₂
  cases (transferAssignSender evm cd).symm.trans ha₂
  -- balanceOf[to] = (balanceOf[to] + value) as uint256
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evmNext, hv, ha, h⟩
  · simp at hr
  · simp at hr
  by_cases hfit : transferNewToNatOf (ownStorage evm) evm.message.caller cd < 2 ^ 256
  swap
  · cases (evalExpr_transfer_newToBalance_revert evm cd (Nat.le_of_not_lt hfit)).symm.trans hv
  cases (evalExpr_transfer_newToBalance evm cd hfit).symm.trans hv
  cases (transferAssignTo evm cd).symm.trans ha
  -- emit Transfer(msg.sender, to, value)
  rcases execBlock_emit_cons h with rfl | rfl | h
  · simp at hr
  · simp at hr
  -- return true
  rcases execBlock_return_cons h with rfl | ⟨vs, -, rfl⟩
  · simp at hr
  simp only [resultState?_returned, Option.some.injEq] at hr
  subst hr
  refine ⟨rfl, ?_⟩
  rw [Inv_congr (ownStorage_transferAfterCredit_load evm cd)]
  exact transfer_preserves_inv _ _ cd hcs hct henough hfit hInv

/-- `transferFrom`: every run that reaches a frame preserves `Inv`. -/
theorem transferFrom_block_inv (hca : AllowClean (tfFrom cd) evm.message.caller)
    (hcf : BalClean (tfFrom cd)) (hct : BalClean (tfTo cd))
    (h : ExecBlock fork erc20Config (transferFromF cd imms) evm transferFromTransition.body r)
    (hInv : Inv (ownStorage evm)) (hr : resultState? r = some evm') :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- uint256 currentAllowance = allowance[from][msg.sender]
  rcases execBlock_letDecl_cons h with rfl | ⟨v₁, hv₁, h⟩
  · simp at hr
  cases (evalExpr_transferFrom_currentAllowance evm cd).symm.trans hv₁
  -- require(currentAllowance >= value)
  rcases execBlock_require_cons h with rfl | ⟨hc₁, h⟩
  · simp at hr
  have hallow : transferFromAllowanceEnough evm cd := by
    have hc' := (evalExpr_transferFrom_require_allowance (imms := imms) _ cd evm).symm.trans hc₁
    simpa using hc'
  -- require(balanceOf[from] >= value)
  rcases execBlock_require_cons h with rfl | ⟨hc₂, h⟩
  · simp at hr
  have hbal : transferFromBalanceEnough evm cd := by
    have hc' := (evalExpr_transferFrom_require_from (imms := imms) _ cd evm).symm.trans hc₂
    simpa using hc'
  -- allowance[from][msg.sender] = currentAllowance - value
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v₃, fr₃, evm₃, hv₃, ha₃, h⟩
  · simp at hr
  · simp at hr
  cases (evalExpr_transferFrom_allowance_debit _ cd evm hallow).symm.trans hv₃
  cases (transferFromAssignAllowance evm cd).symm.trans ha₃
  -- balanceOf[from] = balanceOf[from] - value   (checked)
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v₄, fr₄, evm₄, hv₄, ha₄, h⟩
  · simp at hr
  · simp at hr
  by_cases hdebit : (transferFromValueWord cd).toNat ≤
      (transferFromFromBalanceOf (ownStorage (transferFromAfterAllowance evm cd)) cd).toNat
  swap
  · cases (evalExpr_transferFrom_balance_debit_revert _ cd _
      (Nat.lt_of_not_le hdebit)).symm.trans hv₄
  cases (evalExpr_transferFrom_balance_debit _ cd _ hdebit).symm.trans hv₄
  cases (transferFromAssignFrom _ evm cd).symm.trans ha₄
  -- balanceOf[to] = (balanceOf[to] + value) as uint256
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evmNext, hv, ha, h⟩
  · simp at hr
  · simp at hr
  by_cases hfit : transferFromFits evm cd
  swap
  · cases (checkedAddSourceOverflow (evalExpr_transferFrom_to_balance _ cd _)
      (evalExpr_transferFrom_value _ cd _)
      (by rw [ownStorage_transferFromAfterDebit_load]; exact Nat.le_of_not_lt hfit)).symm.trans hv
  cases (checkedAddSourceOk (evalExpr_transferFrom_to_balance _ cd _)
      (evalExpr_transferFrom_value _ cd _)
      (by rw [ownStorage_transferFromAfterDebit_load]; exact hfit)).symm.trans hv
  cases (transferFromAssignTo _ evm cd).symm.trans ha
  -- emit Transfer(from, to, value)
  rcases execBlock_emit_cons h with rfl | rfl | h
  · simp at hr
  · simp at hr
  -- return true
  rcases execBlock_return_cons h with rfl | ⟨vs, -, rfl⟩
  · simp at hr
  simp only [resultState?_returned, Option.some.injEq] at hr
  subst hr
  refine ⟨rfl, ?_⟩
  rw [Inv_congr (ownStorage_transferFromAfterCredit_load evm cd)]
  exact transferFrom_preserves_inv _ _ cd hca hcf hct hbal hfit hInv

/-- `approve`: every run that reaches a frame preserves `Inv`. -/
theorem approve_block_inv (hca : AllowClean evm.message.caller (approveSpender cd))
    (h : ExecBlock fork erc20Config (approveF cd imms) evm approveTransition.body r)
    (hInv : Inv (ownStorage evm)) (hr : resultState? r = some evm') :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- allowance[msg.sender][spender] = value
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v₁, fr₁, evm₁, hv₁, ha₁, h⟩
  · simp at hr
  · simp at hr
  cases (evalExpr_approve_value _ cd).symm.trans hv₁
  cases (approveAssign evm cd).symm.trans ha₁
  -- emit Approval(msg.sender, spender, value)
  rcases execBlock_emit_cons h with rfl | rfl | h
  · simp at hr
  · simp at hr
  -- return true
  rcases execBlock_return_cons h with rfl | ⟨vs, -, rfl⟩
  · simp at hr
  simp only [resultState?_returned, Option.some.injEq] at hr
  subst hr
  refine ⟨rfl, ?_⟩
  rw [Inv_congr (load_ownStorage_setOwnStorage evm _)]
  exact approve_preserves_inv _ _ cd hca hInv

/-- A view body (`require(msg.value == 0); return …`) returns its initial frame. -/
theorem view_block_inv {stele : Frame} {c : Expr} {es : List Expr}
    (h : ExecBlock fork erc20Config stele evm [.require c, .return es] r)
    (hInv : Inv (ownStorage evm)) (hr : resultState? r = some evm') :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  rcases execBlock_return_cons h with rfl | ⟨vs, -, rfl⟩
  · simp at hr
  simp only [resultState?_returned, Option.some.injEq] at hr
  subst hr
  exact ⟨rfl, hInv⟩

/-- The constructor body, run on `initialSupply = w`: every run that reaches a frame from an
    all-balances-zero frame establishes `Inv`. -/
theorem ctor_block_inv (hsup : SupplyClean) (hcd : BalClean evm.message.caller) {w : U256}
    (h : ExecBlock fork erc20Config (erc20CtorFrame w) evm erc20Contract.ctor.body r)
    (hzero : ∀ a, balOf (ownStorage evm) a = 0) (hr : resultState? r = some evm') :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- balanceOf[msg.sender] = initialSupply
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v₁, fr₁, evm₁, hv₁, ha₁, h⟩
  · simp at hr
  · simp at hr
  cases (evalExpr_erc20Ctor_initialSupply evm w).symm.trans hv₁
  cases (erc20CtorAssignBalance evm w).symm.trans ha₁
  -- totalSupply = initialSupply
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v₂, fr₂, evm₂, hv₂, ha₂, h⟩
  · simp at hr
  · simp at hr
  cases (evalExpr_erc20Ctor_initialSupply _ w).symm.trans hv₂
  cases (erc20CtorAssignTotalSupply evm w).symm.trans ha₂
  -- emit Transfer(address(0), msg.sender, initialSupply)
  rcases execBlock_emit_cons h with rfl | rfl | h
  · simp at hr
  · simp at hr
  cases h
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  refine ⟨rfl, ?_⟩
  rw [Inv_congr (ownStorage_erc20CtorPostState_load evm w)]
  exact constructor_establishes_inv _ _ w hsup hcd hzero

end Bodies

/-! ## Transition bodies: whatever they return satisfies `Inv` -/

section Transitions

variable {evm evm' : Evm fork Meter} {cd : ByteArray} {imms : Store} {fr : Frame}
  {ret : Option (List Value)}

theorem transfer_returned_inv (hcs : BalClean evm.message.caller)
    (hct : BalClean (transferTo cd))
    (h : ExecTransitionBody fork erc20Config erc20Contract evm (transferStore cd)
      transferTransition.body (.returned fr evm' ret) imms)
    (hInv : Inv (ownStorage evm)) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  obtain ⟨r, hb, hr⟩ := execFuncBody_block h
  exact transfer_block_inv hcs hct hb hInv (hr.trans (resultState?_returned fr evm' ret))

theorem transferFrom_returned_inv (hca : AllowClean (tfFrom cd) evm.message.caller)
    (hcf : BalClean (tfFrom cd)) (hct : BalClean (tfTo cd))
    (h : ExecTransitionBody fork erc20Config erc20Contract evm (transferFromStore cd)
      transferFromTransition.body (.returned fr evm' ret) imms)
    (hInv : Inv (ownStorage evm)) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  obtain ⟨r, hb, hr⟩ := execFuncBody_block h
  exact transferFrom_block_inv hca hcf hct hb hInv (hr.trans (resultState?_returned fr evm' ret))

theorem approve_returned_inv (hca : AllowClean evm.message.caller (approveSpender cd))
    (h : ExecTransitionBody fork erc20Config erc20Contract evm (approveStore cd)
      approveTransition.body (.returned fr evm' ret) imms)
    (hInv : Inv (ownStorage evm)) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  obtain ⟨r, hb, hr⟩ := execFuncBody_block h
  exact approve_block_inv hca hb hInv (hr.trans (resultState?_returned fr evm' ret))

theorem view_returned_inv {locals : Store} {t : TransitionDecl} {c : Expr} {es : List Expr}
    (ht : t.body = [.require c, .return es])
    (h : ExecTransitionBody fork erc20Config erc20Contract evm locals t.body
      (.returned fr evm' ret) imms)
    (hInv : Inv (ownStorage evm)) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  obtain ⟨r, hb, hr⟩ := execFuncBody_block h
  rw [ht] at hb
  exact view_block_inv hb hInv (hr.trans (resultState?_returned fr evm' ret))

end Transitions

/-! ## Dispatch: the decoded arguments are the stores the bodies were analysed with -/

section Decode

variable {cd : ByteArray} {callargs : Store}

theorem decode_approve_eq (hsz4 : 4 ≤ cd.size)
    (h : erc20Config.externalABI.decodeCalldata? (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes cd = some callargs) :
    callargs = approveStore cd := by
  change decodeCalldata (approveTransition.params.map Param.name)
    (transitionSignature approveTransition).paramTypes cd = some callargs at h
  by_cases hsz68 : 68 ≤ cd.size
  · by_cases hbig : cd.size < 2 ^ 255 + 4
    · by_cases hcanon : (approveSpenderWord cd).toNat < 2 ^ 160
      · rw [erc20Decode_approve_ok hsz68 hbig hcanon] at h; exact (Option.some.inj h).symm
      · rw [erc20Decode_approve_none_noncanon hsz68 hbig hcanon] at h; cases h
    · rw [erc20Decode_approve_none_huge (by omega)] at h; cases h
  · rw [erc20Decode_approve_none_short hsz4 (by omega)] at h; cases h

theorem decode_totalSupply_eq (hsz4 : 4 ≤ cd.size)
    (h : erc20Config.externalABI.decodeCalldata?
      (totalSupplyTransition.params.map Param.name)
      (transitionSignature totalSupplyTransition).paramTypes cd = some callargs) :
    callargs = ∅ := by
  change decodeCalldata (totalSupplyTransition.params.map Param.name)
    (transitionSignature totalSupplyTransition).paramTypes cd = some callargs at h
  rw [erc20Decode_totalSupply hsz4] at h
  exact (Option.some.inj h).symm

theorem decode_transferFrom_eq (hsz4 : 4 ≤ cd.size)
    (h : erc20Config.externalABI.decodeCalldata?
      (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes cd = some callargs) :
    callargs = transferFromStore cd := by
  change decodeCalldata (transferFromTransition.params.map Param.name)
    (transitionSignature transferFromTransition).paramTypes cd = some callargs at h
  by_cases hsz100 : 100 ≤ cd.size
  · by_cases hbig : cd.size < 2 ^ 255 + 4
    · by_cases hcf : (transferFromFromWord cd).toNat < 2 ^ 160
      · by_cases hct : (transferFromToWord cd).toNat < 2 ^ 160
        · rw [erc20Decode_transferFrom_ok hsz100 hbig hcf hct] at h
          exact (Option.some.inj h).symm
        · rw [erc20Decode_transferFrom_none_noncanon_to hsz100 hbig hcf hct] at h; cases h
      · rw [erc20Decode_transferFrom_none_noncanon_from hsz100 hbig hcf] at h; cases h
    · rw [erc20Decode_transferFrom_none_huge (by omega)] at h; cases h
  · rw [erc20Decode_transferFrom_none_short hsz4 (by omega)] at h; cases h

theorem decode_balanceOf_eq (hsz4 : 4 ≤ cd.size)
    (h : erc20Config.externalABI.decodeCalldata?
      (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes cd = some callargs) :
    callargs = balanceOfStore cd := by
  change decodeCalldata (balanceOfTransition.params.map Param.name)
    (transitionSignature balanceOfTransition).paramTypes cd = some callargs at h
  by_cases hsz36 : 36 ≤ cd.size
  · by_cases hbig : cd.size < 2 ^ 255 + 4
    · by_cases hcanon : (balanceOfOwnerWord cd).toNat < 2 ^ 160
      · rw [erc20Decode_balanceOf_ok hsz36 hbig hcanon] at h; exact (Option.some.inj h).symm
      · rw [erc20Decode_balanceOf_none_noncanon hsz36 hbig hcanon] at h; cases h
    · rw [erc20Decode_balanceOf_none_huge (by omega)] at h; cases h
  · rw [erc20Decode_balanceOf_none_short hsz4 (by omega)] at h; cases h

theorem decode_transfer_eq (hsz4 : 4 ≤ cd.size)
    (h : erc20Config.externalABI.decodeCalldata? (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = some callargs) :
    callargs = transferStore cd := by
  change decodeCalldata (transferTransition.params.map Param.name)
    (transitionSignature transferTransition).paramTypes cd = some callargs at h
  by_cases hsz68 : 68 ≤ cd.size
  · by_cases hbig : cd.size < 2 ^ 255 + 4
    · by_cases hcanon : (transferToWord cd).toNat < 2 ^ 160
      · rw [erc20Decode_transfer_ok hsz68 hbig hcanon] at h; exact (Option.some.inj h).symm
      · rw [erc20Decode_transfer_none_noncanon hsz68 hbig hcanon] at h; cases h
    · rw [erc20Decode_transfer_none_huge (by omega)] at h; cases h
  · rw [erc20Decode_transfer_none_short hsz4 (by omega)] at h; cases h

theorem decode_allowance_eq (hsz4 : 4 ≤ cd.size)
    (h : erc20Config.externalABI.decodeCalldata?
      (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes cd = some callargs) :
    callargs = allowanceStore cd := by
  change decodeCalldata (allowanceTransition.params.map Param.name)
    (transitionSignature allowanceTransition).paramTypes cd = some callargs at h
  by_cases hsz68 : 68 ≤ cd.size
  · by_cases hbig : cd.size < 2 ^ 255 + 4
    · by_cases hco : (allowanceOwnerWord cd).toNat < 2 ^ 160
      · by_cases hcs : (allowanceSpenderWord cd).toNat < 2 ^ 160
        · rw [erc20Decode_allowance_ok hsz68 hbig hco hcs] at h; exact (Option.some.inj h).symm
        · rw [erc20Decode_allowance_none_noncanon_spender hsz68 hbig hco hcs] at h; cases h
      · rw [erc20Decode_allowance_none_noncanon_owner hsz68 hbig hco] at h; cases h
    · rw [erc20Decode_allowance_none_huge (by omega)] at h; cases h
  · rw [erc20Decode_allowance_none_short hsz4 (by omega)] at h; cases h

/-- A selector match means the calldata holds at least the selector. -/
theorem calldata_size_of_selectorDispatch {t : TransitionDecl}
    (hsel : selectorDispatchMsg erc20Contract cd = some t) : 4 ≤ cd.size := by
  rw [selectorDispatchMsg_eq_dispatchList] at hsel
  have hmem := dispatchList_some_mem hsel
  have hmatch := dispatchList_some_selIs hsel
  have hsz : ∀ sel : ByteArray, sel.size = 4 → (sel == cd.extract 0 4) = true → 4 ≤ cd.size := by
    intro sel hlen h
    have hs := byteArray_size_eq_of_beq h
    rw [hlen, ByteArray.size_extract] at hs
    omega
  simp [erc20Contract] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · first
      | (rw [selectorOf, erc20TransferSelectorBytes] at hmatch; exact hsz _ rfl hmatch)
      | (rw [selectorOf, erc20ApproveSelectorBytes] at hmatch; exact hsz _ rfl hmatch)
      | (rw [selectorOf, erc20TransferFromSelectorBytes] at hmatch; exact hsz _ rfl hmatch)
      | (rw [selectorOf, erc20BalanceOfSelectorBytes] at hmatch; exact hsz _ rfl hmatch)
      | (rw [selectorOf, erc20AllowanceSelectorBytes] at hmatch; exact hsz _ rfl hmatch)
      | (rw [selectorOf, erc20TotalSupplySelectorBytes] at hmatch; exact hsz _ rfl hmatch)

end Decode

/-! ## The whole ABI -/

/-- The calldata argument at byte `off` (`4` for the first, `36` for the second), as an address. -/
abbrev callArg (cd : ByteArray) (off : Nat) : Address := toAddressMasked (calldataWord cd off)

/-- The slots a call by `src` with calldata `cd` can write are unshared.  The first argument
    (`callArg cd 4`) is `transfer`'s `to`, `approve`'s `spender` and `transferFrom`'s `from`; the
    second (`callArg cd 36`) is `transferFrom`'s `to`.  Each function uses only the fields for the
    slots it writes. -/
structure CallClean (src : Address) (cd : ByteArray) : Prop where
  /-- `balanceOf[src]` (`transfer`). -/
  caller : BalClean src
  /-- `balanceOf[arg₁]` (`transfer`'s `to`, `transferFrom`'s `from`). -/
  arg₁ : BalClean (callArg cd 4)
  /-- `balanceOf[arg₂]` (`transferFrom`'s `to`). -/
  arg₂ : BalClean (callArg cd 36)
  /-- `allowance[src][arg₁]` (`approve`). -/
  callerArg₁ : AllowClean src (callArg cd 4)
  /-- `allowance[arg₁][src]` (`transferFrom`). -/
  arg₁Caller : AllowClean (callArg cd 4) src

/-- **Every call preserves the supply invariant.**  Whatever the ERC20 spec returns for a call —
    any message (calldata, caller, value) and pre-frame whose own storage satisfies `Inv`, whose
    written slots are unshared (`CallClean`) — the returned frame's own storage satisfies `Inv`
    (and it runs the same message, so it is the same contract's storage). -/
theorem erc20_steleExec_preserves_inv {evm evm' : Evm fork Meter} {rc : ReturnConvention}
    {fr : Frame} {ret : Option (List Value)}
    (hclean : CallClean evm.message.caller evm.message.data)
    (hInv : Inv (ownStorage evm))
    (hexec : steleExec fork erc20Config erc20Contract ∅ evm (.returned fr evm' ret) rc) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  cases hexec with
  | intro hsel hsig hdec hbody =>
    subst hsig
    have hsz4 := calldata_size_of_selectorDispatch hsel
    rw [selectorDispatchMsg_eq_dispatchList] at hsel
    have hmem := dispatchList_some_mem hsel
    simp [erc20Contract] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl := decode_transfer_eq hsz4 hdec
      exact transfer_returned_inv hclean.caller hclean.arg₁ hbody hInv
    · obtain rfl := decode_approve_eq hsz4 hdec
      exact approve_returned_inv hclean.callerArg₁ hbody hInv
    · obtain rfl := decode_transferFrom_eq hsz4 hdec
      exact transferFrom_returned_inv hclean.arg₁Caller hclean.arg₁ hclean.arg₂ hbody hInv
    · obtain rfl := decode_balanceOf_eq hsz4 hdec
      exact view_returned_inv rfl hbody hInv
    · obtain rfl := decode_allowance_eq hsz4 hdec
      exact view_returned_inv rfl hbody hInv
    · obtain rfl := decode_totalSupply_eq hsz4 hdec
      exact view_returned_inv rfl hbody hInv
  | fallback _ _ hfb _ _ _ =>
    rw [show erc20Contract.fallback = none from rfl] at hfb
    cases hfb
  | receive hrecv _ _ _ =>
    have hnone : receiveDispatchMsg erc20Contract evm.message.data = none := by
      unfold receiveDispatchMsg; split <;> rfl
    rw [hnone] at hrecv
    cases hrecv

/-- **The constructor establishes the supply invariant.**  Whatever the ERC20 constructor returns
    for `initialSupply = w` from a frame without balances, the returned frame's own storage
    satisfies `Inv`, assuming no balance slot is the `totalSupply` slot and the deployer's is
    unshared. -/
theorem erc20_steleCtorExec_establishes_inv (hsup : SupplyClean) {evm evm' : Evm fork Meter}
    {w : U256} {fr : Frame} {ret : Option (List Value)}
    (hcd : BalClean evm.message.caller)
    (hzero : ∀ a, balOf (ownStorage evm) a = 0)
    (hexec : steleCtorExec fork erc20Config erc20Contract [.int (Int.ofNat w.toNat)] evm
      (.returned fr evm' ret)) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  cases hexec with
  | intro _ hargs hbody =>
    subst hargs
    rw [initialImmutables_noImmutables rfl] at hbody
    obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
    have hb' : ExecBlock fork erc20Config (erc20CtorFrame w) evm erc20Contract.ctor.body r := hb
    exact ctor_block_inv hsup hcd hb' hzero (hr.trans (resultState?_returned fr evm' ret))

/-- The constructor, for any arguments the deployment relation admits
    (`erc20Config.selfDeployment`), establishes `Inv`. -/
theorem erc20_deployment_establishes_inv (hsup : SupplyClean) {evm evm' : Evm fork Meter}
    {args : List Value} {code : ByteArray} {fr : Frame} {ret : Option (List Value)}
    (hcd : BalClean evm.message.caller)
    (hdeploy : erc20Config.selfDeployment erc20Initcode args = some code)
    (hzero : ∀ a, balOf (ownStorage evm) a = 0)
    (hexec : steleCtorExec fork erc20Config erc20Contract args evm (.returned fr evm' ret)) :
    evm'.message = evm.message ∧ Inv (ownStorage evm') := by
  obtain ⟨i, rfl, h0, hlt, -⟩ := erc20Deployment_shape hdeploy
  have hi : i = Int.ofNat (BitVec.ofNat 256 i.toNat).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have hlt' := hlt; simp [EVM.twoPow] at hlt'; omega)]
    simp [Int.toNat_of_nonneg h0]
  rw [hi] at hexec
  exact erc20_steleCtorExec_establishes_inv hsup hcd hzero hexec

end ERC20
