import Examples.ERC20.Common

/-! # ERC20 — `approve(address,uint256)`

The bytecode run is 100 → the `(address,uint256)` decoder (1945) → 121 → 370 (hash the
allowance slot, `SSTORE`) → the `uint256` encoder → 589 (`LOG3`) → 126 → the `bool` encoder →
139 `RETURN`, all generated block summaries.  In a static frame the `SSTORE` of block 370 halts:
the generator emits no static variant, so that block's prefix up to the `SSTORE` is restated here
(`erc20Approve_static370`, the generated steps ending in `RD.sstoreStatic`).

The Stele body runs on the entry frame and writes the executing account's storage map with
`setOwnStorage`; the write is the `SSTORE` up to `EVM.StateEquiv`. -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The raw ABI word of `approve`'s `spender` argument. -/
abbrev approveSpenderWord (cd : ByteArray) : U256 := calldataWord cd 4

/-- The raw ABI word of `approve`'s `value` argument. -/
abbrev approveValueWord (cd : ByteArray) : U256 := calldataWord cd 36

abbrev approveSpenderValue (cd : ByteArray) : Value :=
  .address (toAddressMasked (approveSpenderWord cd))

abbrev approveValueValue (cd : ByteArray) : Value :=
  .int (Int.ofNat (approveValueWord cd).toNat)

abbrev approveStore (cd : ByteArray) : Store :=
  ((∅ : Store).insert "spender" (approveSpenderValue cd)).insert "value" (approveValueValue cd)

/-- The slot of `allowance[caller][spender]`. -/
def approveSlot (caller : Address) (cd : ByteArray) : U256 :=
  erc20AllowanceSlot (.address caller) (.address (toAddressMasked (approveSpenderWord cd)))

/-- The storage map after `approve`: the allowance slot holds the approved value. -/
def approveSlots (s : SlotMap) (caller : Address) (cd : ByteArray) : SlotMap :=
  s.store (approveSlot caller cd) (approveValueWord cd)

theorem erc20Decode_approve_ok {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (approveSpenderWord cd).toNat < 2 ^ 160) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes cd = some (approveStore cd) := by
  show decodeCalldata ["spender", "value"] [.elem .address, abiUInt256] cd = _
  rw [decodeCalldata_addr_uint256_ok hsz68 hbig (addressModulus_eq ▸ hcanon),
    toBE_twenty_eq_toAddressMasked]

theorem erc20Decode_approve_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 68) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_short hsz4 hshort

theorem erc20Decode_approve_none_noncanon {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (approveSpenderWord cd).toNat < 2 ^ 160) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_noncanon hsz68 hbig (addressModulus_eq ▸ hnc)

theorem erc20Decode_approve_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (approveTransition.params.map Param.name)
      (transitionSignature approveTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_huge hbig

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The frame of the `approve` body. -/
abbrev approveF (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := approveStore cd, immutables := imms }

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_approve_value (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? erc20Config (approveF cd imms) evm (.var "value") = .ok (approveValueValue cd) := by
  simp [evalExpr?, EvalResult.ofOption]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExprs_approve_event (evm : Evm fork Meter) (cd : ByteArray) :
    evalExprs? erc20Config (approveF cd imms) evm [sender, .var "spender", .var "value"] =
      .ok [.address evm.message.caller, approveSpenderValue cd, approveValueValue cd] := by
  simp [evalExprs?, sender, evalExpr?, envValue, EvalResult.ofOption, EvalResult.bind, bind, pure,
    Std.HashMap.getElem_insert]

theorem approveAssign (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? erc20Config (approveF cd imms) evm .storage
        (allowanceRef sender (.var "spender")) (approveValueValue cd) =
      .ok (approveF cd imms,
        setOwnStorage evm (approveSlots (ownStorage evm) evm.message.caller cd)) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout) (hbase := by simp [allowanceRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef, sender,
        envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_allowance _ _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

theorem erc20ApproveBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (approveStore cd) approveTransition.body
      (.returned (approveF cd imms)
        (setOwnStorage evm (approveSlots (ownStorage evm) evm.message.caller cd))
        (some [(.bool true)])) imms :=
  ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_approve_value _ cd)
      (approveAssign evm cd)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (evalExprs_approve_event _ cd)) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind,
      pure]))

/-- Static mode: the body halts at its storage write. -/
theorem erc20ApproveBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (h : evm.message.value = 0) (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (approveStore cd) approveTransition.body
      .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (evalExpr_approve_value _ cd) (approveAssign evm cd)
      hs)

end Stele

/-! ## The bytecode run -/

/-- The allowance slot solc hashes for the caller and a canonical `spender` word. -/
theorem approveKeccakSlot (caller : Address) (cd : ByteArray)
    (hs : (approveSpenderWord cd).toNat < 2 ^ 160) :
    keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
        (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (approveSpenderWord cd))) ++
      wordBytes (keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
        (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) caller.toU256)) ++
        wordBytes 1))) = approveSlot caller cd := by
  rw [erc20Mask2 hs, erc20Mask2_caller]
  simp only [approveSlot, erc20AllowanceSlot, erc20AllowanceOwnerSlot, erc20MappingSlot,
    keyValueToWord, erc20AddrWord hs]

theorem erc20Approve_static370 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256} {R : List U256} {kb433 kb492 : ByteArray}  
    (hstack : R.length + 10 ≤ 1024) 
    (hk433 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) 0 kb433) 
    (hks433 : kb433.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat) 
    (hk492 : Holds (writeWord (writeWord (writeWord (writeWord mem (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256))) ((32 : U256) + (0 : U256)) (1 : U256)) (0 : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) x1))) ((32 : U256) + (0 : U256)) (keccak kb433)) 0 kb492) 
    (hks492 : kb492.size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat) 
    (hs : msg.isStatic = true) 
    (h : RD fork erc20Bytecode msg g e0 370 (x0 :: x1 :: R) mem rdata st C)  :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 370) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (1 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push0 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.caller d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d6.head d6.data (by rd_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.and d7.head
  have d8 := d7.next 1 rfl
  have r9 := r8.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 21 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by rd_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mstoreW d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by rd_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.mstoreW d16.head
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (32 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.add d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by rd_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.keccakHolds d20.head hk433 hks433 rfl
  have d21 := d20.next 1 rfl
  have r22 := r21.push0 d21.head (by rd_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by rd_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d23.head d23.data (by rd_ov)
  have d24 := d23.next 21 rfl
  have r25 := r24.and d24.head
  have d25 := d24.next 1 rfl
  have r26 := r25.push20 (0xffffffffffffffffffffffffffffffffffffffff : U256) d25.head d25.data (by rd_ov)
  have d26 := d25.next 21 rfl
  have r27 := r26.and d26.head
  have d27 := d26.next 1 rfl
  have r28 := r27.dup2 d27.head (by rd_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mstoreW d28.head
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (32 : U256) d29.head d29.data (by rd_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head
  have d32 := d31.next 1 rfl
  have r33 := r32.dup2 d32.head (by rd_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.mstoreW d33.head
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (32 : U256) d34.head d34.data (by rd_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by rd_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.keccakHolds d37.head hk492 hks492 rfl
  have d38 := d37.next 1 rfl
  have r39 := r38.dup2 d38.head (by rd_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.swap1 d39.head
  have d40 := d39.next 1 rfl
  exact r40.sstoreStatic d40.head hs

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

theorem erc20ApproveX_toDecoder (hreach : AtEntry fork msg state substate g 100) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 1945
      (4 :: erc20CalldataEnd msg :: 121 :: 126 :: [solcSelectorWord msg]) solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, erc20_block_100 hF (by rd_ov) h⟩

/-- Decoded arguments: at the body (pc 370). -/
theorem erc20ApproveX_decoded (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 100) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 370
      (approveValueWord msg.data :: approveSpenderWord msg.data :: 126 :: [solcSelectorWord msg])
      solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := erc20ApproveX_toDecoder hF hreach
  obtain ⟨_, h121⟩ := erc20DecAddrUintOk hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize)
    hcanon (by jump_dest) (by simp)
  exact ⟨_, erc20_block_121 hF (by rd_ov) h121⟩

/-- Non-static: the allowance `SSTORE`, the event, and `return true`. -/
theorem erc20X_approve (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 100) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState state msg.currentTarget
        (U256.toBeBytes (approveSlot msg.caller msg.data)) (approveValueWord msg.data))
      (wordBytes 1) := by
  obtain ⟨_, h⟩ := erc20ApproveX_decoded hF hsz68 hbig hsize hcanon hreach
  have m0 := memOk_solcFreePtrMem
  have m1 := m0.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)) 1
  obtain ⟨_, -, h2073⟩ := erc20_block_370 hF (by rd_ov) (erc20HashHolds m0.1 _ _)
    (erc20HashSize _ _) (erc20HashHolds m1.1 _ _) (erc20HashSize _ _) hs (m1.hash _ _).2 h
  have m2 := m1.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (approveSpenderWord msg.data)))
    (keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
      (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)) ++
      wordBytes 1))
  obtain ⟨_, h589⟩ := erc20EncodeUint hF h2073 (by jump_dest) (by simp)
  have m3 := m2.writeWord (a := (128 : U256) + 0) (approveValueWord msg.data) (by decide)
  have h126 := erc20_block_589 hF (by rd_ov) m3.2 hs (by jump_dest) h589
  have hret := erc20ReturnBool126 hF (m3.grow _) h126 (by simp)
  rwa [approveKeccakSlot msg.caller msg.data hcanon] at hret

/-- Static: the allowance `SSTORE` halts. -/
theorem erc20ApproveX_static (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 100) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := erc20ApproveX_decoded hF hsz68 hbig hsize hcanon hreach
  have m0 := memOk_solcFreePtrMem
  have m1 := m0.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)) 1
  exact erc20Approve_static370 hF (by rd_ov) (erc20HashHolds m0.1 _ _) (erc20HashSize _ _)
    (erc20HashHolds m1.1 _ _) (erc20HashSize _ _) hs h

theorem erc20ApproveX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 68)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 100) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20ApproveX_toDecoder hF hreach
  erc20DecAddrUintShort hF h (erc20LenCheckShort msg (n := 2) hsz4 hshort hsize (by decide))
    (by simp)

theorem erc20ApproveX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 100) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20ApproveX_toDecoder hF hreach
  erc20DecAddrUintShort hF h (erc20LenCheckHuge msg (n := 2) hbig hsize (by decide)) (by simp)

theorem erc20ApproveX_noncanon (hsz68 : 68 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (approveSpenderWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 100) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20ApproveX_toDecoder hF hreach
  erc20DecAddrUintNoncanon hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize) hnc (by simp)

end Runs

/-! ## Refinement -/

theorem erc20ApproveSelector_size {msg : Message fork} (hsel : selIs msg approveSel) :
    4 ≤ msg.data.size :=
  selIs_size rfl hsel

theorem erc20Dispatch_approve {cd : ByteArray} (hsel : (approveSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some approveTransition := by
  have hcd : cd.extract 0 4 = approveSel := (byteArray_eq_of_beq hsel).symm
  rw [erc20Dispatch_eq, hcd]; decide +kernel

/-- `approve(address,uint256)` refines its transition. -/
theorem erc20ApproveBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg approveSel) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have hreach := erc20ReachApprove hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := erc20ApproveSelector_size hsel
  have hd := erc20Dispatch_approve hsel
  by_cases hsz68 : 68 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon : (approveSpenderWord msg.data).toNat < 2 ^ 160
      · have hdec := erc20Decode_approve_ok hsz68 hbig hcanon
        cases hs : msg.isStatic
        · exact (erc20X_approve hF hsz68 hbig hsize hcanon hs hreach).reEquivExecutionGen hd hdec
            (erc20ApproveBodyReturns (imms := ∅) (startFrame msg state substate g) msg.data hwv hs)
            (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv _ _ _))
            (returnEquiv_of_encode boolTrueReturnEncoding)
        · exact (erc20ApproveX_static hF hsz68 hbig hsize hcanon hs hreach).reEquivStaticHalt hd
            hdec (erc20ApproveBodyStatic (startFrame msg state substate g) msg.data hwv hs)
      · exact (erc20ApproveX_noncanon hF hsz68 hbig hsize hcanon hreach).reEquivDecodingFailed
          hd (erc20Decode_approve_none_noncanon hsz68 hbig hcanon)
    · exact (erc20ApproveX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (erc20Decode_approve_none_huge (by omega))
  · exact (erc20ApproveX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (erc20Decode_approve_none_short hsz4 (by omega))

end ERC20
