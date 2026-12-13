import Examples.ERC20.Common

/-! # ERC20 — `transfer(address,uint256)`

The bytecode run is 274 → the `(address,uint256)` decoder (1945) → 295 → 1365 (the balance
check) → 1493 → checked `-` (2552) → 1568 (`SSTORE` of the sender's balance) → checked `+` (2603) →
1650 (`SSTORE` of the recipient's balance) → the `uint256` encoder → 1750 (`LOG3`) → 300 → the
`bool` encoder → 313 `RETURN`, all generated block summaries.  A short balance falls through 1365
into the `Error(string)` revert (1435 → 1484), an overflowing credit into the checked `+` panic.  In a
static frame the `SSTORE` of block 1568 halts: the generator emits no static variant, so that
block's prefix up to the `SSTORE` is restated here (`erc20Transfer_static1568`).

The Stele body runs on the entry frame and writes the executing account's storage map with
`setOwnStorage`; each write is an `SSTORE` up to `EVM.StateEquiv`. -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments, slots and words -/

/-- The raw ABI word of `transfer`'s `to` argument. -/
abbrev transferToWord (cd : ByteArray) : U256 := calldataWord cd 4

/-- The raw ABI word of `transfer`'s `value` argument. -/
abbrev transferValueWord (cd : ByteArray) : U256 := calldataWord cd 36

abbrev transferToValue (cd : ByteArray) : Value := .address (toAddressMasked (transferToWord cd))

abbrev transferValueValue (cd : ByteArray) : Value := .int (Int.ofNat (transferValueWord cd).toNat)

abbrev transferStore (cd : ByteArray) : Store :=
  ((∅ : Store).insert "to" (transferToValue cd)).insert "value" (transferValueValue cd)

/-- The balance slot of the sender. -/
def transferSenderSlotI (caller : Address) : U256 := erc20BalanceOfSlot (.address caller)

/-- The balance slot of the recipient. -/
def transferToSlot (cd : ByteArray) : U256 :=
  erc20BalanceOfSlot (.address (toAddressMasked (transferToWord cd)))

/-! Slot-map side: `s` is the storage map of the executing account, `caller` the sender. -/

def transferFromBalanceOf (s : SlotMap) (caller : Address) : U256 :=
  s.load (transferSenderSlotI caller)

def transferDebitOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  transferFromBalanceOf s caller - transferValueWord cd

/-- The storage map after the sender debit. -/
def transferDebitSlots (s : SlotMap) (caller : Address) (cd : ByteArray) : SlotMap :=
  s.store (transferSenderSlotI caller) (transferDebitOf s caller cd)

def transferToBalanceOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  (transferDebitSlots s caller cd).load (transferToSlot cd)

def transferNewToNatOf (s : SlotMap) (caller : Address) (cd : ByteArray) : Nat :=
  (transferToBalanceOf s caller cd).toNat + (transferValueWord cd).toNat

def transferNewToWordOf (s : SlotMap) (caller : Address) (cd : ByteArray) : U256 :=
  transferToBalanceOf s caller cd + transferValueWord cd

/-- The storage map after `transfer`. -/
def transferPostSlots (s : SlotMap) (caller : Address) (cd : ByteArray) : SlotMap :=
  (transferDebitSlots s caller cd).store (transferToSlot cd) (transferNewToWordOf s caller cd)

theorem transferNewToWordOf_toNat (s : SlotMap) (caller : Address) (cd : ByteArray)
    (hfit : transferNewToNatOf s caller cd < 2 ^ 256) :
    (transferNewToWordOf s caller cd).toNat = transferNewToNatOf s caller cd :=
  BitVec.toNat_add_of_lt hfit

theorem transferDebitOf_toNat (s : SlotMap) (caller : Address) (cd : ByteArray)
    (henough : (transferValueWord cd).toNat ≤ (transferFromBalanceOf s caller).toNat) :
    (transferDebitOf s caller cd).toNat =
      (transferFromBalanceOf s caller).toNat - (transferValueWord cd).toNat :=
  usub_toNat henough

/-! Frame side: the frames the Stele body passes through. -/

section Frames

variable {Meter : Type}

/-- After `balanceOf[msg.sender] -= value`. -/
def transferAfterDebit (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage evm (transferDebitSlots (ownStorage evm) evm.message.caller cd)

/-- After `balanceOf[to] = balanceOf[to] + value`. -/
def transferAfterCredit (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (transferAfterDebit evm cd)
    ((ownStorage (transferAfterDebit evm cd)).store (transferToSlot cd)
      ((ownStorage (transferAfterDebit evm cd)).load (transferToSlot cd) + transferValueWord cd))

theorem ownStorage_transferAfterDebit_load (evm : Evm fork Meter) (cd : ByteArray) (k : U256) :
    (ownStorage (transferAfterDebit evm cd)).load k =
      (transferDebitSlots (ownStorage evm) evm.message.caller cd).load k :=
  load_ownStorage_setOwnStorage _ _ _

/-- The storage map the body leaves reads as `transferPostSlots`. -/
theorem ownStorage_transferAfterCredit_load (evm : Evm fork Meter) (cd : ByteArray) (k : U256) :
    (ownStorage (transferAfterCredit evm cd)).load k =
      (transferPostSlots (ownStorage evm) evm.message.caller cd).load k := by
  rw [transferAfterCredit, load_ownStorage_setOwnStorage, SlotMap.load_store,
    ownStorage_transferAfterDebit_load, ownStorage_transferAfterDebit_load, transferPostSlots,
    SlotMap.load_store]
  rfl

@[simp] theorem transferAfterCredit_message (evm : Evm fork Meter) (cd : ByteArray) :
    (transferAfterCredit evm cd).message = evm.message := rfl

end Frames

/-! ## ABI decoding -/

theorem erc20Decode_transfer_ok {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (transferToWord cd).toNat < 2 ^ 160) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = some (transferStore cd) := by
  show decodeCalldata ["to", "value"] [.elem .address, abiUInt256] cd = _
  rw [decodeCalldata_addr_uint256_ok hsz68 hbig (addressModulus_eq ▸ hcanon),
    toBE_twenty_eq_toAddressMasked]

theorem erc20Decode_transfer_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 68) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_short hsz4 hshort

theorem erc20Decode_transfer_none_noncanon {cd : ByteArray}
    (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferToWord cd).toNat < 2 ^ 160) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_noncanon hsz68 hbig (addressModulus_eq ▸ hnc)

theorem erc20Decode_transfer_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_huge hbig

/-! ## The Stele body -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The frame of the `transfer` body. -/
abbrev transferF (cd : ByteArray) (imms : Store) : Frame :=
  { contract := erc20Contract, locals := transferStore cd, immutables := imms }

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_transfer_value (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? erc20Config (transferF cd imms) evm (.var "value") = .ok (transferValueValue cd) := by
  simp [evalExpr?, EvalResult.ofOption]

theorem evalExpr_transfer_sender_balance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? erc20Config (transferF cd imms) evm (.storage (balanceOfRef sender)) =
      .ok (.int (Int.ofNat (transferFromBalanceOf (ownStorage evm) evm.message.caller).toNat)) :=
  evalExpr_storage_scalar_value (layout := erc20StorageLayout)
    (hbase := by simp [balanceOfRef]) (t := .int uint256Int)
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef, sender,
        envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (storageLocLoad_uint256 (ownStorage evm) _)

theorem evalExpr_transfer_require (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? erc20Config (transferF cd imms) evm
        (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) =
      .ok (.bool (decide ((transferValueWord cd).toNat ≤
        (transferFromBalanceOf (ownStorage evm) evm.message.caller).toNat))) := by
  simp only [evalExpr?, evalExpr_transfer_sender_balance, bind, EvalResult.bind,
    EvalResult.ofOption, evalBinaryOp?]
  simp

theorem evalExpr_transfer_require_from_true (evm : Evm fork Meter) (cd : ByteArray)
    (henough : (transferValueWord cd).toNat ≤
      (transferFromBalanceOf (ownStorage evm) evm.message.caller).toNat) :
    evalExpr? erc20Config (transferF cd imms) evm
        (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) = .ok (.bool true) := by
  rw [evalExpr_transfer_require, decide_eq_true henough]

theorem evalExpr_transfer_require_from_false (evm : Evm fork Meter) (cd : ByteArray)
    (hlt : (transferFromBalanceOf (ownStorage evm) evm.message.caller).toNat <
      (transferValueWord cd).toNat) :
    evalExpr? erc20Config (transferF cd imms) evm
        (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) = .ok (.bool false) := by
  rw [evalExpr_transfer_require, decide_eq_false (by omega)]

theorem evalExpr_transfer_debit (evm : Evm fork Meter) (cd : ByteArray)
    (henough : (transferValueWord cd).toNat ≤
      (transferFromBalanceOf (ownStorage evm) evm.message.caller).toNat) :
    evalExpr? erc20Config (transferF cd imms) evm
        (.binary .sub (.storage (balanceOfRef sender)) (.var "value")) =
      .ok (.int (Int.ofNat (transferDebitOf (ownStorage evm) evm.message.caller cd).toNat)) :=
  subSourceOk (evalExpr_transfer_sender_balance evm cd) (evalExpr_transfer_value evm cd) henough

theorem transferAssignSender (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? erc20Config (transferF cd imms) evm .storage (balanceOfRef sender)
        (.int (Int.ofNat (transferDebitOf (ownStorage evm) evm.message.caller cd).toNat)) =
      .ok (transferF cd imms, transferAfterDebit evm cd) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout) (hbase := by simp [balanceOfRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef, sender,
        envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

theorem evalExpr_transfer_to_balance (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? erc20Config (transferF cd imms) evm (.storage (balanceOfRef (.var "to"))) =
      .ok (.int (Int.ofNat ((ownStorage evm).load (transferToSlot cd)).toNat)) :=
  evalExpr_storage_scalar_value (layout := erc20StorageLayout)
    (hbase := by simp [balanceOfRef]) (t := .int uint256Int)
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
        valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (storageLocLoad_uint256 (ownStorage evm) _)

theorem evalExpr_transfer_newToBalance (evm : Evm fork Meter) (cd : ByteArray)
    (hfit : transferNewToNatOf (ownStorage evm) evm.message.caller cd < 2 ^ 256) :
    evalExpr? erc20Config (transferF cd imms) (transferAfterDebit evm cd)
        (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
      .ok (.int (Int.ofNat ((ownStorage (transferAfterDebit evm cd)).load (transferToSlot cd) +
        transferValueWord cd).toNat)) :=
  checkedAddSourceOk (evalExpr_transfer_to_balance _ cd) (evalExpr_transfer_value _ cd)
    (by rw [ownStorage_transferAfterDebit_load]; exact hfit)

theorem evalExpr_transfer_newToBalance_revert (evm : Evm fork Meter) (cd : ByteArray)
    (hover : 2 ^ 256 ≤ transferNewToNatOf (ownStorage evm) evm.message.caller cd) :
    evalExpr? erc20Config (transferF cd imms) (transferAfterDebit evm cd)
        (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
      .revert :=
  checkedAddSourceOverflow (evalExpr_transfer_to_balance _ cd) (evalExpr_transfer_value _ cd)
    (by rw [ownStorage_transferAfterDebit_load]; exact hover)

theorem transferAssignTo (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? erc20Config (transferF cd imms) (transferAfterDebit evm cd) .storage
        (balanceOfRef (.var "to"))
        (.int (Int.ofNat ((ownStorage (transferAfterDebit evm cd)).load (transferToSlot cd) +
          transferValueWord cd).toNat)) =
      .ok (transferF cd imms, transferAfterCredit evm cd) :=
  assignStorageRef_storage_scalar (layout := erc20StorageLayout) (hbase := by simp [balanceOfRef])
    (her := by
      simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef,
        valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?,
        Std.HashMap.getElem_insert])
    (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_balanceOf _)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage _) _ _))

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExprs_transfer_event (evm : Evm fork Meter) (cd : ByteArray) :
    evalExprs? erc20Config (transferF cd imms) evm [sender, .var "to", .var "value"] =
      .ok [.address evm.message.caller, transferToValue cd, transferValueValue cd] := by
  simp [evalExprs?, sender, evalExpr?, envValue, EvalResult.ofOption, EvalResult.bind, bind, pure,
    Std.HashMap.getElem_insert]

abbrev transferEnough (evm : Evm fork Meter) (cd : ByteArray) : Prop :=
  (transferValueWord cd).toNat ≤ (transferFromBalanceOf (ownStorage evm) evm.message.caller).toNat

theorem erc20TransferBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (henough : transferEnough evm cd)
    (hfit : transferNewToNatOf (ownStorage evm) evm.message.caller cd < 2 ^ 256)
    (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore cd)
      transferTransition.body
      (.returned (transferF cd imms) (transferAfterCredit evm cd) (some [(.bool true)])) imms :=
  ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      (evalExpr_transfer_require_from_true evm cd henough)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_transfer_debit evm cd henough)
      (transferAssignSender evm cd)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_transfer_newToBalance evm cd hfit)
      (transferAssignTo evm cd)) <|
    ExecBlock.consNormal (ExecStmt.emit (by exact hs) (evalExprs_transfer_event _ cd)) <|
    ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind,
      pure]))

/-- Static mode: the body halts at its first storage write (the sender debit). -/
theorem erc20TransferBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (henough : transferEnough evm cd)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore cd)
      transferTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      (evalExpr_transfer_require_from_true evm cd henough)) <|
    ExecBlock.consStatic (ExecStmt.assignStatic (evalExpr_transfer_debit evm cd henough)
      (transferAssignSender evm cd) hs)

theorem erc20TransferBodyReverts_insufficient (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hlt : ¬ transferEnough evm cd) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore cd)
      transferTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consRevert (ExecStmt.requireFalse
      (evalExpr_transfer_require_from_false evm cd (by omega)))

theorem erc20TransferBodyReverts_overflow (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (henough : transferEnough evm cd)
    (hover : 2 ^ 256 ≤ transferNewToNatOf (ownStorage evm) evm.message.caller cd)
    (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork erc20Config erc20Contract evm (transferStore cd)
      transferTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.requireTrue
      (evalExpr_transfer_require_from_true evm cd henough)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_transfer_debit evm cd henough)
      (transferAssignSender evm cd)) <|
    ExecBlock.consRevert (ExecStmt.assignExprRevert
      (evalExpr_transfer_newToBalance_revert evm cd hover))

end Stele

/-! ## The bytecode runs -/

theorem erc20Transfer_static1568 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 x3 x4 x5 x6 : U256} {R : List U256}  
    (hstack : R.length + 10 ≤ 1024) 
    (hs : msg.isStatic = true) 
    (h : RD fork erc20Bytecode msg g e0 1568 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem rdata st C)  :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := Examples.ERC20.Bytecode.decodes_code hF (t := 1568) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by rd_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head
  have d6 := d5.next 1 rfl
  exact r6.sstoreStatic d6.head hs

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

theorem erc20TransferX_toDecoder (hreach : AtEntry fork msg state substate g 274) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 1945
      (4 :: erc20CalldataEnd msg :: 295 :: 300 :: [solcSelectorWord msg]) solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, erc20_block_274 hF (by rd_ov) h⟩

/-- Decoded arguments: at the body (pc 1365). -/
theorem erc20TransferX_decoded (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (transferToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 274) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 1365
      (transferValueWord msg.data :: transferToWord msg.data :: 300 :: [solcSelectorWord msg])
      solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := erc20TransferX_toDecoder hF hreach
  obtain ⟨_, h295⟩ := erc20DecAddrUintOk hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize)
    hcanon (by jump_dest) (by simp)
  exact ⟨_, erc20_block_295 hF (by rd_ov) h295⟩

omit hF in
/-- The sender's balance, read at entry. -/
theorem erc20TransferLoad0 :
    state.getStorage msg.currentTarget (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller))) =
      (ownStorage (startFrame msg state substate g)).load (transferSenderSlotI msg.caller) :=
  loadEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _

/-- The memory at the sender's `SSTORE`: the balance slot's hash preimage, written twice. -/
abbrev transferMem1568 (msg : Message fork) : ByteArray :=
  writeWord (writeWord (writeWord (writeWord solcFreePtrMem 0
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
      (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)))
    ((32 : U256) + 0) 0) 0
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
      (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)))
    ((32 : U256) + 0) 0

/-- Past the balance check: after the checked `-`, at the sender's `SSTORE` (pc 1568). -/
theorem erc20TransferX_at1568 (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 274) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 1568
      ((state.getStorage msg.currentTarget (U256.toBeBytes (keccak (wordBytes
          (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
            (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)) ++
          wordBytes 0))) - transferValueWord msg.data) ::
        0 :: keccak (wordBytes (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
            (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) msg.caller.toU256)) ++
          wordBytes 0) ::
        transferValueWord msg.data :: 0 :: transferValueWord msg.data :: transferToWord msg.data ::
        300 :: [solcSelectorWord msg])
      (transferMem1568 msg) .empty state C := by
  obtain ⟨_, h⟩ := erc20TransferX_decoded hF hsz68 hbig hsize hcanon hreach
  have m0 := memOk_solcFreePtrMem
  have hle : (transferValueWord msg.data).toNat ≤ (state.getStorage msg.currentTarget
      (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))).toNat := by
    rw [erc20TransferLoad0]; exact henough
  obtain ⟨_, -, h1493⟩ := erc20_block_1365_taken hF (by rd_ov) (erc20HashHolds m0.1 _ _)
    (erc20HashSize _ _)
    (by rw [erc20Mask2_caller, erc20BalanceOfSlot_keccak, ult_zero hle, isZero_zero]; decide) h
  obtain ⟨_, -, h2552⟩ := erc20_block_1493 hF (by rd_ov) (erc20HashHolds (m0.hash _ _).1 _ _)
    (erc20HashSize _ _) h1493
  exact erc20CheckedSub hF h2552 (by rw [erc20Mask2_caller, erc20BalanceOfSlot_keccak]; exact hle)
    (by jump_dest) (by simp)

/-- The balance check fails: `Error("ERC20: insufficient balance")`. -/
theorem erc20TransferX_insufficient (hsz68 : 68 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (transferToWord msg.data).toNat < 2 ^ 160)
    (hlt : ¬ transferEnough (startFrame msg state substate g) msg.data)
    (hreach : AtEntry fork msg state substate g 274) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := erc20TransferX_decoded hF hsz68 hbig hsize hcanon hreach
  have m0 := memOk_solcFreePtrMem
  have hlt' : (state.getStorage msg.currentTarget
      (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))).toNat <
      (transferValueWord msg.data).toNat := by
    rw [erc20TransferLoad0]; exact Nat.lt_of_not_le hlt
  obtain ⟨_, -, h1435⟩ := erc20_block_1365_fallthrough hF (by rd_ov) (erc20HashHolds m0.1 _ _)
    (erc20HashSize _ _)
    (by rw [erc20Mask2_caller, erc20BalanceOfSlot_keccak, ult_one hlt']; decide) h
  exact erc20BalanceError1435 hF (m0.hash _ _) h1435 (by simp)

/-- Non-static, enough balance, no overflow: both `SSTORE`s, the event, and `return true`. -/
theorem erc20X_transfer (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hfit : transferNewToNatOf (ownStorage (startFrame msg state substate g)) msg.caller msg.data <
      2 ^ 256)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 274) :
    ∃ X, RDret fork msg (startFrame msg state substate g) X (wordBytes 1) ∧
      EVM.StateEquiv X (transferAfterCredit (startFrame msg state substate g) msg.data).state := by
  obtain ⟨_, h⟩ := erc20TransferX_at1568 hF hsz68 hbig hsize hcanon henough hreach
  have m1 : MemOk (transferMem1568 msg) := (memOk_solcFreePtrMem.hash _ _).hash _ _
  -- the frames and states the two runs pass through
  have h0 : EVM.StateEquiv state (startFrame msg state substate g).state := EVM.StateEquiv.refl _
  have h1 : EVM.StateEquiv
      (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        ((ownStorage (startFrame msg state substate g)).load (transferSenderSlotI msg.caller) -
          transferValueWord msg.data))
      (transferAfterDebit (startFrame msg state substate g) msg.data).state :=
    storeEquiv h0 _ _
  have l1 : (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        ((ownStorage (startFrame msg state substate g)).load (transferSenderSlotI msg.caller) -
          transferValueWord msg.data)).getStorage msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address (toAddressMasked (transferToWord msg.data))))) =
      (transferDebitSlots (ownStorage (startFrame msg state substate g)) msg.caller msg.data).load
        (transferToSlot msg.data) :=
    (loadEquiv h1 _).trans (ownStorage_transferAfterDebit_load _ _ _)
  have l1' : (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        ((ownStorage (startFrame msg state substate g)).load (transferSenderSlotI msg.caller) -
          transferValueWord msg.data)).getStorage msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address (toAddressMasked (transferToWord msg.data))))) =
      (ownStorage (transferAfterDebit (startFrame msg state substate g) msg.data)).load
        (transferToSlot msg.data) :=
    loadEquiv h1 _
  have hfit' := hfit
  rw [transferNewToNatOf, transferToBalanceOf, ← l1,
    ← erc20TransferLoad0] at hfit'
  obtain ⟨_, -, h2603⟩ := erc20_block_1568 hF (by rd_ov) hs (erc20HashHolds m1.1 _ _)
    (erc20HashSize _ _) h
  obtain ⟨_, h1650⟩ := erc20CheckedAdd hF h2603
    (by rw [erc20Mask2_caller, erc20BalanceOfSlot_keccak, erc20Mask2 hcanon,
      balanceOfKeccakSlot hcanon]; exact hfit')
    (by jump_dest) (by simp)
  have m2 := m1.hash (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
    (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) (transferToWord msg.data))) 0
  obtain ⟨_, -, h2073⟩ := erc20_block_1650 hF (by rd_ov) hs m2.2 h1650
  obtain ⟨_, h1750⟩ := erc20EncodeUint hF h2073 (by jump_dest) (by simp)
  have m3 := m2.writeWord (a := (128 : U256) + 0) (transferValueWord msg.data) (by decide)
  have h300 := erc20_block_1750 hF (by rd_ov) m3.2 hs (by jump_dest) h1750
  have hret := erc20ReturnBool300 hF (m3.grow _) h300 (by simp)
  refine ⟨_, hret, ?_⟩
  rw [erc20Mask2_caller, erc20BalanceOfSlot_keccak, erc20Mask2 hcanon, balanceOfKeccakSlot hcanon,
    erc20TransferLoad0, l1']
  exact storeEquiv h1 _ _

/-- Non-static, enough balance, the credit overflows: the checked `+` panics. -/
theorem erc20TransferX_overflow (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hover : 2 ^ 256 ≤
      transferNewToNatOf (ownStorage (startFrame msg state substate g)) msg.caller msg.data)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 274) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := erc20TransferX_at1568 hF hsz68 hbig hsize hcanon henough hreach
  have m1 : MemOk (transferMem1568 msg) := (memOk_solcFreePtrMem.hash _ _).hash _ _
  have h0 : EVM.StateEquiv state (startFrame msg state substate g).state := EVM.StateEquiv.refl _
  have h1 : EVM.StateEquiv
      (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        ((ownStorage (startFrame msg state substate g)).load (transferSenderSlotI msg.caller) -
          transferValueWord msg.data))
      (transferAfterDebit (startFrame msg state substate g) msg.data).state :=
    storeEquiv h0 _ _
  have l1 : (sstoreState state msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address msg.caller)))
        ((ownStorage (startFrame msg state substate g)).load (transferSenderSlotI msg.caller) -
          transferValueWord msg.data)).getStorage msg.currentTarget
        (U256.toBeBytes (erc20BalanceOfSlot (.address (toAddressMasked (transferToWord msg.data))))) =
      (transferDebitSlots (ownStorage (startFrame msg state substate g)) msg.caller msg.data).load
        (transferToSlot msg.data) :=
    (loadEquiv h1 _).trans (ownStorage_transferAfterDebit_load _ _ _)
  have hover' := hover
  rw [transferNewToNatOf, transferToBalanceOf, ← l1,
    ← erc20TransferLoad0] at hover'
  obtain ⟨_, -, h2603⟩ := erc20_block_1568 hF (by rd_ov) hs (erc20HashHolds m1.1 _ _)
    (erc20HashSize _ _) h
  exact erc20CheckedAddRevert hF h2603
    (by rw [erc20Mask2_caller, erc20BalanceOfSlot_keccak, erc20Mask2 hcanon,
      balanceOfKeccakSlot hcanon]; exact hover')
    (by simp)

/-- Static, enough balance: the sender's `SSTORE` halts. -/
theorem erc20TransferX_static (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hsize : msg.data.size < 2 ^ 256) (hcanon : (transferToWord msg.data).toNat < 2 ^ 160)
    (henough : transferEnough (startFrame msg state substate g) msg.data)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 274) :
    RDstatic fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferX_at1568 hF hsz68 hbig hsize hcanon henough hreach
  erc20Transfer_static1568 hF (by rd_ov) hs h

theorem erc20TransferX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 68)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 274) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferX_toDecoder hF hreach
  erc20DecAddrUintShort hF h (erc20LenCheckShort msg (n := 2) hsz4 hshort hsize (by decide))
    (by simp)

theorem erc20TransferX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 274) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferX_toDecoder hF hreach
  erc20DecAddrUintShort hF h (erc20LenCheckHuge msg (n := 2) hbig hsize (by decide)) (by simp)

theorem erc20TransferX_noncanon_to (hsz68 : 68 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (transferToWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 274) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20TransferX_toDecoder hF hreach
  erc20DecAddrUintNoncanon hF h (erc20LenCheckOk msg (n := 2) hsz68 hbig hsize) hnc (by simp)

end Runs

/-! ## Refinement -/

theorem erc20TransferSelector_size {msg : Message fork} (hsel : selIs msg transferSel) :
    4 ≤ msg.data.size :=
  selIs_size rfl hsel

theorem erc20Dispatch_transfer {cd : ByteArray} (hsel : (transferSel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferTransition := by
  have hcd : cd.extract 0 4 = transferSel := (byteArray_eq_of_beq hsel).symm
  rw [erc20Dispatch_eq, hcd]; decide +kernel

/-- `transfer(address,uint256)` refines its transition. -/
theorem erc20TransferBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg transferSel) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have hreach := erc20ReachTransfer hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hsz4 := erc20TransferSelector_size hsel
  have hd := erc20Dispatch_transfer hsel
  by_cases hsz68 : 68 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon : (transferToWord msg.data).toNat < 2 ^ 160
      · have hdec := erc20Decode_transfer_ok hsz68 hbig hcanon
        by_cases henough : transferEnough (startFrame msg state substate g) msg.data
        · cases hs : msg.isStatic
          · by_cases hfit : transferNewToNatOf (ownStorage (startFrame msg state substate g))
                msg.caller msg.data < 2 ^ 256
            · obtain ⟨X, hret, hX⟩ :=
                erc20X_transfer hF hsz68 hbig hsize hcanon henough hfit hs hreach
              exact hret.reEquivExecutionGen hd hdec
                (erc20TransferBodyReturns (imms := ∅) _ msg.data hwv henough hfit hs) hX
                (returnEquiv_of_encode boolTrueReturnEncoding)
            · exact (erc20TransferX_overflow hF hsz68 hbig hsize hcanon henough
                (Nat.le_of_not_lt hfit) hs hreach).reEquivExecutionRevert hd hdec
                (erc20TransferBodyReverts_overflow _ msg.data hwv henough (Nat.le_of_not_lt hfit) hs)
          · exact (erc20TransferX_static hF hsz68 hbig hsize hcanon henough hs hreach).reEquivStaticHalt
              hd hdec (erc20TransferBodyStatic _ msg.data hwv henough hs)
        · exact (erc20TransferX_insufficient hF hsz68 hbig hsize hcanon henough
            hreach).reEquivExecutionRevert hd hdec
            (erc20TransferBodyReverts_insufficient _ msg.data hwv henough)
      · exact (erc20TransferX_noncanon_to hF hsz68 hbig hsize hcanon hreach).reEquivDecodingFailed
          hd (erc20Decode_transfer_none_noncanon hsz68 hbig hcanon)
    · exact (erc20TransferX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (erc20Decode_transfer_none_huge (by omega))
  · exact (erc20TransferX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed hd
      (erc20Decode_transfer_none_short hsz4 (by omega))

end ERC20
