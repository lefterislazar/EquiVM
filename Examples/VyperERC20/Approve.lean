import Examples.VyperERC20.Common

/-! # Vyper ERC20 — `approve(address,uint256)`

The bytecode run is bucket 1 (206) → 218 (call value and call data size) → 228 (the address check
of `spender`) → 239 (the nested mapping hash, `SSTORE`, `LOG3`, `RETURN`), all generated block
summaries.  A non-zero call value, short call data or a non-canonical `spender` reverts at 801.  In
a static frame the `SSTORE` of block 239 halts: the generator emits no static variant of a block
with a state change, so that block's prefix up to the `SSTORE` is restated here
(`vyperERC20Approve_static239`). -/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.VyperERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The raw ABI words of the `spender` and `value` arguments. -/
abbrev approveSpenderWord (cd : ByteArray) : U256 := calldataWord cd 4
abbrev approveValueWord (cd : ByteArray) : U256 := calldataWord cd 36

abbrev approveStore (cd : ByteArray) : Store :=
  ((∅ : Store).insert "spender" (.address (toAddressMasked (approveSpenderWord cd)))).insert
    "value" (.int (Int.ofNat (approveValueWord cd).toNat))

/-- The allowance slot of the caller and the `spender` argument. -/
abbrev approveSlot (caller : Address) (cd : ByteArray) : U256 :=
  erc20AllowanceSlot (.address caller) (.address (toAddressMasked (approveSpenderWord cd)))

theorem vyperERC20Decode_approve_ok {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hc : (approveSpenderWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (ERC20.approveTransition.params.map Param.name)
      (transitionSignature ERC20.approveTransition).paramTypes cd = some (approveStore cd) := by
  show decodeCalldataWithMode .vyper ["spender", "value"] [.elem .address, abiUInt256] cd = _
  rw [decodeCalldataWithMode_vyper_addr_uint256_ok hsz hc, toBE_twenty_eq_toAddressMasked]

theorem vyperERC20Decode_approve_short {cd : ByteArray} (hsz4 : 4 ≤ cd.size)
    (hsz : cd.size < 68) :
    vyperERC20Config.externalABI.decodeCalldata? (ERC20.approveTransition.params.map Param.name)
      (transitionSignature ERC20.approveTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_addr_uint256_none_short hsz4 hsz

theorem vyperERC20Decode_approve_noncanon {cd : ByteArray} (hsz : 68 ≤ cd.size)
    (hnc : ¬ (approveSpenderWord cd).toNat < 2 ^ 160) :
    vyperERC20Config.externalABI.decodeCalldata? (ERC20.approveTransition.params.map Param.name)
      (transitionSignature ERC20.approveTransition).paramTypes cd = none :=
  decodeCalldataWithMode_vyper_addr_uint256_none_noncanon hsz hnc

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

abbrev approveF (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := approveStore cd, immutables := imms }

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_approve_value (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? vyperERC20Config (approveF cd imms) evm (.var "value") =
      .ok (.int (Int.ofNat (approveValueWord cd).toNat)) := by
  simp [evalExpr?, EvalResult.ofOption]

theorem approveAssign (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? vyperERC20Config (approveF cd imms) evm .storage
        (allowanceRef sender (.var "spender")) (.int (Int.ofNat (approveValueWord cd).toNat)) =
      .ok (approveF cd imms, setOwnStorage evm ((ownStorage evm).store
        (approveSlot evm.message.caller cd) (approveValueWord cd))) :=
  assign_allowance rfl (by simp) (evalExpr_sender evm)
    (by simp [evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]) _

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExprs_approve_event (evm : Evm fork Meter) (cd : ByteArray) :
    evalExprs? vyperERC20Config (approveF cd imms) evm [sender, .var "spender", .var "value"] =
      .ok [.address evm.message.caller, .address (toAddressMasked (approveSpenderWord cd)),
        .int (Int.ofNat (approveValueWord cd).toNat)] := by
  simp [evalExprs?, sender, ERC20.sender, evalExpr?, envValue, EvalResult.ofOption,
    EvalResult.bind, bind, pure, Std.HashMap.getElem_insert]

theorem vyperERC20ApproveBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (approveStore cd)
      ERC20.approveTransition.body
      (.returned (approveF cd imms) (setOwnStorage evm ((ownStorage evm).store
        (approveSlot evm.message.caller cd) (approveValueWord cd))) (some [(.bool true)])) imms :=
  ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_approve_value _ cd)
      (approveAssign evm cd)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (evalExprs_approve_event _ cd)) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind,
      pure]))

/-- Static mode: the body halts at its storage write. -/
theorem vyperERC20ApproveBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0) (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (approveStore cd)
      ERC20.approveTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (evalExpr_approve_value _ cd) (approveAssign evm cd)
      hs)

end Stele

/-! ## The bytecode runs -/

/-- Block 239 in a static frame: its prefix up to the `SSTORE`, which halts. -/
theorem vyperERC20Approve_static239 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat}
    {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 : U256}
    {R : List U256} {kb256 : ByteArray} {m260 : U256} {kb269 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk256 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256)
      msg.caller.toU256) (0 : U256) (1 : U256)) 0 kb256)
    (hks256 : kb256.size = 64)
    (hm260 : Holds (writeWord (writeWord (writeWord mem (64 : U256) x0) (32 : U256)
      msg.caller.toU256) (0 : U256) (1 : U256)) 64 (wordBytes m260))
    (hk269 : Holds (writeWord (writeWord (writeWord (writeWord (writeWord mem (64 : U256) x0)
      (32 : U256) msg.caller.toU256) (0 : U256) (1 : U256)) (32 : U256) m260) (0 : U256)
      (keccak kb256)) 0 kb269)
    (hks269 : kb269.size = 64)
    (hs : msg.isStatic = true)
    (h : RD fork vyperERC20Bytecode msg g e0 239 (x0 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := (Examples.VyperERC20.Bytecode.decodes_code hF (t := 206) rfl).drop 20 239 rfl
  have r1 := r0.push1 (64 : U256) d0.head d0.data (by rd_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.mstoreW d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (36 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (1 : U256) d4.head d4.data (by rd_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (32 : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.mstoreW d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by rd_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mstoreW d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (64 : U256) d10.head d10.data (by rd_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by rd_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.keccakHolds d12.head hk256 hks256 rfl
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (64 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mloadHolds d15.head hm260
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (32 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.mstoreW d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by rd_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mstoreW d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (64 : U256) d20.head d20.data (by rd_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.keccakHolds d22.head hk269 hks269 rfl
  have d23 := d22.next 1 rfl
  have r24 := r23.swap1 d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.pop d24.head
  have d25 := d24.next 1 rfl
  exact r25.sstoreStatic d25.head hs

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- Past the guards: at block 239, the `spender` word on the stack, stored at 64 next. -/
theorem vyperERC20ApproveX_at239 (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 218 1) :
    ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) 239
      (approveSpenderWord msg.data :: [solcSelectorWord msg]) (dispMem 1) .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, vyperERC20_block_228_fallthrough hF (by rd_ov) (shr160_eq_zero hc)
    (vyperERC20_block_218_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h)⟩

/-- The memories of block 239. -/
abbrev approveMem1 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (writeWord (dispMem 1) (64 : U256) (approveSpenderWord msg.data)) (32 : U256)
    msg.caller.toU256) (0 : U256) (1 : U256)

abbrev approveMem2 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (approveMem1 msg) (32 : U256) (approveSpenderWord msg.data)) (0 : U256)
    (keccak (wordBytes 1 ++ wordBytes msg.caller.toU256))

omit hF in
theorem approveMem1_mod (msg : Message fork) : (approveMem1 msg).size % 32 = 0 := by
  have := dispMem_mod 1 (by decide); mem_mod

omit hF in
theorem approveMem1_holds64 (msg : Message fork) :
    Holds (approveMem1 msg) 64 (wordBytes (approveSpenderWord msg.data)) := by
  have hmod := dispMem_mod 1 (by decide)
  exact (((holds_writeWord hmod 64 _).writeWord (by mem_mod) _ (by simp)).writeWord
    (by mem_mod) _ (by simp))

omit hF in
theorem approveMem2_holds64 (msg : Message fork) :
    Holds (approveMem2 msg) 64 (wordBytes (approveSpenderWord msg.data)) :=
  ((approveMem1_holds64 msg).writeWord (approveMem1_mod msg) _ (by simp)).writeWord
    (by have := approveMem1_mod msg; mem_mod) _ (by simp)

omit hF in
/-- The two hash inputs of block 239. -/
theorem approve_keys (msg : Message fork) :
    Holds (approveMem1 msg) 0 (wordBytes 1 ++ wordBytes msg.caller.toU256) ∧
    Holds (approveMem2 msg) 0 (wordBytes (keccak (wordBytes 1 ++ wordBytes msg.caller.toU256)) ++
      wordBytes (approveSpenderWord msg.data)) := by
  have hmod := dispMem_mod 1 (by decide)
  have m1 := approveMem1_mod msg
  exact ⟨holds_writeWord_slot_key (by mem_mod), holds_writeWord_slot_key (by mem_mod)⟩

omit hF in
theorem approveSlot_keccak (msg : Message fork) (hc : (approveSpenderWord msg.data).toNat < 2 ^ 160) :
    keccak (wordBytes (keccak (wordBytes 1 ++ wordBytes msg.caller.toU256)) ++
      wordBytes (approveSpenderWord msg.data)) = approveSlot msg.caller msg.data := by
  rw [vyperMapSlot_caller 1 msg.caller]
  exact allowanceSlot_word msg.caller hc

/-- Non-static: the `SSTORE`, the event, and `return true`. -/
theorem vyperERC20X_approve (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 218 1) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState state msg.currentTarget (U256.toBeBytes (approveSlot msg.caller msg.data))
        (approveValueWord msg.data))
      (wordBytes 1) := by
  obtain ⟨_, h⟩ := vyperERC20ApproveX_at239 hF hwv hsz hsize hc hreach
  obtain ⟨hk1, hk2⟩ := approve_keys msg
  have h2 := vyperERC20_block_239 hF (by rd_ov) hk1 (by simp) (approveMem1_holds64 msg) hk2
    (by simp) hs (approveMem2_holds64 msg)
    (holds_writeWord (size_grow_mod (by have := approveMem1_mod msg; mem_mod) _) 96 1)
    (size_wordBytes _) h
  rwa [approveSlot_keccak msg hc] at h2

/-- Static: the `SSTORE` halts. -/
theorem vyperERC20ApproveX_static (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hc : (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 218 1) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := vyperERC20ApproveX_at239 hF hwv hsz hsize hc hreach
  obtain ⟨hk1, hk2⟩ := approve_keys msg
  exact vyperERC20Approve_static239 hF (by rd_ov) hk1 (by simp) (approveMem1_holds64 msg) hk2
    (by simp) hs h

theorem vyperERC20ApproveX_guard (hg : msg.value ≠ 0 ∨ msg.data.size < 68)
    (hreach : AtEntry fork msg state substate g 218 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_218_taken hF (by rd_ov)
    (hg.elim guard_ne_zero_value (guard_ne_zero_short (by decide))) h)

theorem vyperERC20ApproveX_noncanon (hwv : msg.value = 0) (hsz : 68 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hnc : ¬ (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 218 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_228_taken hF (by rd_ov) (shr160_ne_zero hnc)
    (vyperERC20_block_218_fallthrough hF (by rd_ov) (guard_eq_zero (by decide) hwv hsz hsize) h))

end Runs

/-! ## Refinement -/

theorem vyperERC20Dispatch_approve {cd : ByteArray} (hsel : (approveSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.approveTransition := by
  have hcd : cd.extract 0 4 = approveSel := (byteArray_eq_of_beq hsel).symm
  rw [vyperERC20Dispatch_eq, hcd]; decide +kernel

/-- `approve(address,uint256)` refines its transition. -/
theorem vyperERC20ApproveBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = vyperERC20Bytecode)
    (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg approveSel) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract msg state substate g held := by
  have hreach := vyperERC20ReachApprove hF (state := state) (substate := substate) hcode held hsel
  have hd := vyperERC20Dispatch_approve hsel
  have hsz4 := selIs_size rfl hsel
  by_cases hwv : msg.value = 0
  · by_cases hsz : 68 ≤ msg.data.size
    · by_cases hc : (approveSpenderWord msg.data).toNat < 2 ^ 160
      · have hdec := vyperERC20Decode_approve_ok hsz hc
        cases hs : msg.isStatic
        · exact (vyperERC20X_approve hF hwv hsz hsize hc hs hreach).reEquivExecutionGen hd hdec
            (vyperERC20ApproveBodyReturns (imms := ∅) (startFrame msg state substate g) msg.data
              hwv hs)
            (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv _ _ _))
            (returnEquiv_of_encode boolTrueReturnEncoding)
        · exact (vyperERC20ApproveX_static hF hwv hsz hsize hc hs hreach).reEquivStaticHalt hd
            hdec (vyperERC20ApproveBodyStatic (startFrame msg state substate g) msg.data hwv hs)
      · exact (vyperERC20ApproveX_noncanon hF hwv hsz hsize hc hreach).reEquivDecodingFailed hd
          (vyperERC20Decode_approve_noncanon hsz hc)
    · exact (vyperERC20ApproveX_guard hF (Or.inr (by omega)) hreach).reEquivDecodingFailed hd
        (vyperERC20Decode_approve_short hsz4 (by omega))
  · exact Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hd
      (fun _ => vyperERC20BodyReverts_nonPayable _ (by simp [erc20Contract]) _ _ hwv)
      (vyperERC20ApproveX_guard hF (Or.inl hwv) hreach)

end VyperERC20
