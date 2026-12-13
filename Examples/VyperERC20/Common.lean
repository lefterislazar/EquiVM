import Examples.VyperERC20.RuntimeBlocks
import Examples.VyperERC20.Spec
import Examples.VyperERC20.Selectors
import Examples.VyperERC20.Lemmas
import Examples.ERC20.Lemmas
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Storage
import Reasoning.Memory
import Reasoning.Vyper
import Reasoning.VyperDispatch

/-!
# Vyper ERC20 — dispatch, storage access, memory

Vyper 0.4.3 dispatches through a jump table: the selector word modulo 7 indexes the two-byte
entries at code offset 805 (`CODECOPY` to memory offset 30, `MLOAD 0`, `JUMP`).  Each of the seven
buckets holds at most one function: it compares the selector word with that function's selector
(`XOR`) and falls into the shared `REVERT` at 797 on a miss; bucket 4 is empty and jumps to 797
directly.  A matched function then checks call value and call data size together and reverts at
801.  There is no separate size check before dispatch: call data shorter than a selector pads with
zeros and matches no selector (`selWord_ne_of_miss`).

The bucket lookup is `vyperERC20Bucket`, run by the generated summary of block 0; the arms are the
generated `_taken`/`_fallthrough` summaries.  The Stele side reads and writes the two mappings
through the Vyper storage backend (`evalExpr_balanceOf`, `assign_balanceOf`, …).
-/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Reasoning.VyperDispatch (mod_eq_ofNat offset_toNat)
open Examples.VyperERC20.RuntimeBlocks
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Selectors and the Stele dispatcher -/

abbrev approveSel : ByteArray := ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩
abbrev totalSupplySel : ByteArray := ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩
abbrev transferFromSel : ByteArray := ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩
abbrev balanceOfSel : ByteArray := ⟨#[0x70, 0xa0, 0x82, 0x31]⟩
abbrev transferSel : ByteArray := ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩
abbrev allowanceSel : ByteArray := ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩

theorem vyperERC20Dispatch_eq (cd : ByteArray) :
    dispatchMsg erc20Contract cd =
      if approveSel == cd.extract 0 4 then some ERC20.approveTransition
      else if totalSupplySel == cd.extract 0 4 then some ERC20.totalSupplyTransition
      else if transferFromSel == cd.extract 0 4 then some transferFromTransition
      else if balanceOfSel == cd.extract 0 4 then some ERC20.balanceOfTransition
      else if transferSel == cd.extract 0 4 then some transferTransition
      else if allowanceSel == cd.extract 0 4 then some ERC20.allowanceTransition
      else none := by
  rw [dispatchMsg_eq_dispatchList erc20Contract cd rfl rfl]
  simp only [erc20Contract, dispatchList_cons, dispatchList_nil, selectorOf,
    vyperERC20ApproveSelectorBytes, vyperERC20TotalSupplySelectorBytes,
    vyperERC20TransferFromSelectorBytes, vyperERC20BalanceOfSelectorBytes,
    vyperERC20TransferSelectorBytes, vyperERC20AllowanceSelectorBytes]

theorem vyperERC20Dispatch_none {cd : ByteArray}
    (h0 : (approveSel == cd.extract 0 4) = false) (h1 : (totalSupplySel == cd.extract 0 4) = false)
    (h2 : (transferFromSel == cd.extract 0 4) = false)
    (h3 : (balanceOfSel == cd.extract 0 4) = false)
    (h4 : (transferSel == cd.extract 0 4) = false)
    (h5 : (allowanceSel == cd.extract 0 4) = false) :
    dispatchMsg erc20Contract cd = none := by
  rw [vyperERC20Dispatch_eq, h0, h1, h2, h3, h4, h5]; rfl

/-- Every transition opens with the non-payable guard. -/
theorem vyperERC20BodyReverts_nonPayable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (t : TransitionDecl) (ht : t ∈ erc20Contract.transitions)
    (evm : Evm fork Meter) (locals : Store) (hwv : evm.message.value ≠ 0) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm locals t.body .reverted imms := by
  simp only [erc20Contract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact bodyReverts_nonPayable hwv

/-! ## Storage through the Vyper backend -/

section Storage

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The evaluated reference `balanceOf[a]`. -/
abbrev balanceOfER (a : Address) : EvaledStorageRef :=
  { base := "balanceOf", steps := [.mindex (.address a)] }

/-- The evaluated reference `allowance[o][s]`. -/
abbrev allowanceER (o s : Address) : EvaledStorageRef :=
  { base := "allowance", steps := [.mindex (.address o), .mindex (.address s)] }

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalStorageRef_balanceOf {stele : Frame} {evm : Evm fork Meter} {key : Expr} {a : Address}
    (hkey : evalExpr? vyperERC20Config stele evm key = .ok (.address a)) :
    evalStorageRef vyperERC20Config stele evm (balanceOfRef key) = .ok (balanceOfER a) := by
  simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef,
    hkey, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalStorageRef_allowance {stele : Frame} {evm : Evm fork Meter} {k1 k2 : Expr}
    {o s : Address}
    (h1 : evalExpr? vyperERC20Config stele evm k1 = .ok (.address o))
    (h2 : evalExpr? vyperERC20Config stele evm k2 = .ok (.address s)) :
    evalStorageRef vyperERC20Config stele evm (allowanceRef k1 k2) = .ok (allowanceER o s) := by
  simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef, ERC20.allowanceRef,
    h1, h2, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]

/-- `balanceOf[key]` reads the balance slot of the key's address. -/
theorem evalExpr_balanceOf {stele : Frame} {evm : Evm fork Meter} {key : Expr} {a : Address}
    (hc : stele.contract = erc20Contract) (hbase : stele.locals.get? "balanceOf" = none)
    (hkey : evalExpr? vyperERC20Config stele evm key = .ok (.address a)) :
    evalExpr? vyperERC20Config stele evm (.storage (balanceOfRef key)) =
      .ok (.int (Int.ofNat ((ownStorage evm).load (erc20BalanceOfSlot (.address a))).toNat)) :=
  evalExpr_storage_vyper_uint256_backend (layout := erc20StorageLayout) hbase
    (evalStorageRef_balanceOf hkey) (by rw [hc]; rfl) rfl rfl (erc20StorageLayout_balanceOf _)

/-- `allowance[k1][k2]` reads the allowance slot of the two addresses. -/
theorem evalExpr_allowance {stele : Frame} {evm : Evm fork Meter} {k1 k2 : Expr} {o s : Address}
    (hc : stele.contract = erc20Contract) (hbase : stele.locals.get? "allowance" = none)
    (h1 : evalExpr? vyperERC20Config stele evm k1 = .ok (.address o))
    (h2 : evalExpr? vyperERC20Config stele evm k2 = .ok (.address s)) :
    evalExpr? vyperERC20Config stele evm (.storage (allowanceRef k1 k2)) =
      .ok (.int (Int.ofNat
        ((ownStorage evm).load (erc20AllowanceSlot (.address o) (.address s))).toNat)) :=
  evalExpr_storage_vyper_uint256_backend (layout := erc20StorageLayout) hbase
    (evalStorageRef_allowance h1 h2) (by rw [hc]; rfl) rfl rfl (erc20StorageLayout_allowance _ _)

/-- `balanceOf[key] = w` stores `w` at the balance slot of the key's address. -/
theorem assign_balanceOf {stele : Frame} {evm : Evm fork Meter} {key : Expr} {a : Address}
    (hc : stele.contract = erc20Contract) (hbase : stele.locals.get? "balanceOf" = none)
    (hkey : evalExpr? vyperERC20Config stele evm key = .ok (.address a)) (w : U256) :
    assignStorageRef? vyperERC20Config stele evm .storage (balanceOfRef key)
        (.int (Int.ofNat w.toNat)) =
      .ok (stele, setOwnStorage evm ((ownStorage evm).store (erc20BalanceOfSlot (.address a)) w)) :=
  assignStorageRef_storage_vyper_scalar (layout := erc20StorageLayout) hbase
    (evalStorageRef_balanceOf hkey) (by rw [hc]; rfl) rfl rfl (erc20StorageLayout_balanceOf _)
    (Or.inl ⟨_, rfl⟩) (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

/-- `allowance[k1][k2] = w` stores `w` at the allowance slot of the two addresses. -/
theorem assign_allowance {stele : Frame} {evm : Evm fork Meter} {k1 k2 : Expr} {o s : Address}
    (hc : stele.contract = erc20Contract) (hbase : stele.locals.get? "allowance" = none)
    (h1 : evalExpr? vyperERC20Config stele evm k1 = .ok (.address o))
    (h2 : evalExpr? vyperERC20Config stele evm k2 = .ok (.address s)) (w : U256) :
    assignStorageRef? vyperERC20Config stele evm .storage (allowanceRef k1 k2)
        (.int (Int.ofNat w.toNat)) =
      .ok (stele, setOwnStorage evm
        ((ownStorage evm).store (erc20AllowanceSlot (.address o) (.address s)) w)) :=
  assignStorageRef_storage_vyper_scalar (layout := erc20StorageLayout) hbase
    (evalStorageRef_allowance h1 h2) (by rw [hc]; rfl) rfl rfl (erc20StorageLayout_allowance _ _)
    (Or.inl ⟨_, rfl⟩) (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) _ _))

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_sender {stele : Frame} (evm : Evm fork Meter) :
    evalExpr? vyperERC20Config stele evm sender = .ok (.address evm.message.caller) := by
  simp [sender, ERC20.sender, evalExpr?, envValue, EvalResult.ofOption]

end Storage

/-! ## Slots as the bytecode hashes them -/

theorem balanceOfSlot_caller (a : Address) :
    keccak (wordBytes 0 ++ wordBytes a.toU256) = erc20BalanceOfSlot (.address a) := rfl

theorem balanceOfSlot_word {w : U256} (hw : w.toNat < 2 ^ 160) :
    keccak (wordBytes 0 ++ wordBytes w) = erc20BalanceOfSlot (.address (toAddressMasked w)) :=
  vyperMapSlot_word 0 hw

theorem allowanceOwnerSlot_word {w : U256} (hw : w.toNat < 2 ^ 160) :
    keccak (wordBytes 1 ++ wordBytes w) = erc20AllowanceOwnerSlot (.address (toAddressMasked w)) :=
  vyperMapSlot_word 1 hw

theorem allowanceSlot_caller (o : Address) (a : Address) :
    keccak (wordBytes (erc20AllowanceOwnerSlot (.address o)) ++ wordBytes a.toU256) =
      erc20AllowanceSlot (.address o) (.address a) := rfl

theorem allowanceSlot_word (o : Address) {w : U256} (hw : w.toNat < 2 ^ 160) :
    keccak (wordBytes (erc20AllowanceOwnerSlot (.address o)) ++ wordBytes w) =
      erc20AllowanceSlot (.address o) (.address (toAddressMasked w)) :=
  vyperMapSlot_word _ hw

/-- A canonical word read as an address converts back to the word. -/
theorem addrWord {w : U256} (hw : w.toNat < 2 ^ 160) : (toAddressMasked w).toU256 = w :=
  toU256_toAddressMasked_of_canonical hw

/-! ## The bucket lookup -/

/-- Memory after the jump-table lookup of bucket `m`: the entry's two bytes at offset 30. -/
def dispMem (m : Nat) : ByteArray :=
  memoryWrite (grow .empty [((30 : U256), (2 : U256))]) 30
    ⟨(bufferRead vyperERC20Bytecode (805 + 2 * m) 2).toArray⟩

theorem dispMem_mod (m : Nat) (hm : m < 7) : (dispMem m).size % 32 = 0 := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The entry of a bucket: the selector word on the stack, the lookup's memory. -/
abbrev AtEntry (fork : Fork) (msg : Message fork) (state : TransactionState) (substate : Substate)
    (g pc m : Nat) : Prop :=
  ∃ C, RD fork vyperERC20Bytecode msg g (startFrame msg state substate g) pc
    [solcSelectorWord msg] (dispMem m) .empty state C

section Dispatcher

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The lookup of bucket `m` lands at the entry it names. -/
theorem vyperERC20Bucket (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    {m entry : Nat} (hm : (solcSelectorWord msg).toNat % 7 = m) (hentry : entry < 2 ^ 16)
    (hhold : Holds (dispMem m) 0 (wordBytes (BitVec.ofNat 256 entry)))
    (hvalid : isValidJumpDest (validJumpDestinations vyperERC20Bytecode) entry = true) :
    AtEntry fork msg state substate g entry m := by
  have hm7 : m < 7 := by rw [← hm]; exact Nat.mod_lt _ (by decide)
  have hidx : mod (solcSelectorWord msg) (7 : U256) = BitVec.ofNat 256 m :=
    mod_eq_ofNat (by decide) (by decide) hm
  have hoff : ((805 : U256) + bitwiseShl (1 : U256) (mod (solcSelectorWord msg) (7 : U256))).toNat =
      805 + 2 * m :=
    offset_toNat (t := 805) hidx (by omega)
  have he : (BitVec.ofNat 256 entry).toNat = entry := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h := vyperERC20_block_0 hF (R := []) (mem := .empty) (m22 := BitVec.ofNat 256 entry)
    (by simp) (by rw [hoff]; exact hhold) (by rw [he]; exact hvalid)
    (RD.initState (state := state) (substate := substate) hcode hg)
  have hmem : vyperERC20_block_0_memory (msg := msg) (mem := .empty) = dispMem m := by
    simp only [vyperERC20_block_0_memory, dispMem]
    rw [hoff]
  rw [hmem] at h
  exact ⟨_, RD.normalizePC h he⟩

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket0 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 0) : AtEntry fork msg state substate g 623 0 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket1 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 1) : AtEntry fork msg state substate g 206 1 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket2 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 2) : AtEntry fork msg state substate g 331 2 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket3 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 3) : AtEntry fork msg state substate g 24 3 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket4 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 4) : AtEntry fork msg state substate g 797 4 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket5 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 5) : AtEntry fork msg state substate g 769 5 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

set_option maxRecDepth 100000 in
theorem vyperERC20Bucket6 (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hm : (solcSelectorWord msg).toNat % 7 = 6) : AtEntry fork msg state substate g 681 6 :=
  vyperERC20Bucket hF hcode hg hm (by decide) (by unfold Holds; decide +kernel) (by jump_dest)

/-! ## Reaching a function: the selector matches its bucket's arm -/

theorem vyperERC20ReachTransfer (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hsel : selIs msg transferSel) : AtEntry fork msg state substate g 36 3 := by
  have hw := selWord_of_match (selIs_size rfl hsel) rfl hsel
  obtain ⟨_, h⟩ := vyperERC20Bucket3 hF (state := state) (substate := substate) hcode hg
    (by rw [hw]; decide)
  exact ⟨_, vyperERC20_block_24_fallthrough hF (by rd_ov) (xor_selWord_eq_of_match hw) h⟩

theorem vyperERC20ReachApprove (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hsel : selIs msg approveSel) : AtEntry fork msg state substate g 218 1 := by
  have hw := selWord_of_match (selIs_size rfl hsel) rfl hsel
  obtain ⟨_, h⟩ := vyperERC20Bucket1 hF (state := state) (substate := substate) hcode hg
    (by rw [hw]; decide)
  exact ⟨_, vyperERC20_block_206_fallthrough hF (by rd_ov) (xor_selWord_eq_of_match hw) h⟩

theorem vyperERC20ReachTransferFrom (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hsel : selIs msg transferFromSel) : AtEntry fork msg state substate g 343 2 := by
  have hw := selWord_of_match (selIs_size rfl hsel) rfl hsel
  obtain ⟨_, h⟩ := vyperERC20Bucket2 hF (state := state) (substate := substate) hcode hg
    (by rw [hw]; decide)
  exact ⟨_, vyperERC20_block_331_fallthrough hF (by rd_ov) (xor_selWord_eq_of_match hw) h⟩

theorem vyperERC20ReachBalanceOf (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hsel : selIs msg balanceOfSel) : AtEntry fork msg state substate g 635 0 := by
  have hw := selWord_of_match (selIs_size rfl hsel) rfl hsel
  obtain ⟨_, h⟩ := vyperERC20Bucket0 hF (state := state) (substate := substate) hcode hg
    (by rw [hw]; decide)
  exact ⟨_, vyperERC20_block_623_fallthrough hF (by rd_ov) (xor_selWord_eq_of_match hw) h⟩

theorem vyperERC20ReachAllowance (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hsel : selIs msg allowanceSel) : AtEntry fork msg state substate g 693 6 := by
  have hw := selWord_of_match (selIs_size rfl hsel) rfl hsel
  obtain ⟨_, h⟩ := vyperERC20Bucket6 hF (state := state) (substate := substate) hcode hg
    (by rw [hw]; decide)
  exact ⟨_, vyperERC20_block_681_fallthrough hF (by rd_ov) (xor_selWord_eq_of_match hw) h⟩

theorem vyperERC20ReachTotalSupply (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (hsel : selIs msg totalSupplySel) : AtEntry fork msg state substate g 781 5 := by
  have hw := selWord_of_match (selIs_size rfl hsel) rfl hsel
  obtain ⟨_, h⟩ := vyperERC20Bucket5 hF (state := state) (substate := substate) hcode hg
    (by rw [hw]; decide)
  exact ⟨_, vyperERC20_block_769_fallthrough hF (by rd_ov) (xor_selWord_eq_of_match hw) h⟩

/-- No selector matches: the bucket's arm (or the empty bucket) reverts. -/
theorem vyperERC20NoMatchRevert (hcode : msg.code = vyperERC20Bytecode) (hg : g ≤ msg.gas)
    (h0 : (approveSel == msg.data.extract 0 4) = false)
    (h1 : (totalSupplySel == msg.data.extract 0 4) = false)
    (h2 : (transferFromSel == msg.data.extract 0 4) = false)
    (h3 : (balanceOfSel == msg.data.extract 0 4) = false)
    (h4 : (transferSel == msg.data.extract 0 4) = false)
    (h5 : (allowanceSel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) := by
  have hm : (solcSelectorWord msg).toNat % 7 < 7 := Nat.mod_lt _ (by decide)
  rcases (by omega : (solcSelectorWord msg).toNat % 7 = 0 ∨ (solcSelectorWord msg).toNat % 7 = 1 ∨
      (solcSelectorWord msg).toNat % 7 = 2 ∨ (solcSelectorWord msg).toNat % 7 = 3 ∨
      (solcSelectorWord msg).toNat % 7 = 4 ∨ (solcSelectorWord msg).toNat % 7 = 5 ∨
      (solcSelectorWord msg).toNat % 7 = 6) with hm | hm | hm | hm | hm | hm | hm
  · obtain ⟨_, h⟩ := vyperERC20Bucket0 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) (vyperERC20_block_623_taken hF (by rd_ov)
      (xor_selWord_ne_of_miss rfl (by decide) (by decide) h3) h)
  · obtain ⟨_, h⟩ := vyperERC20Bucket1 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) (vyperERC20_block_206_taken hF (by rd_ov)
      (xor_selWord_ne_of_miss rfl (by decide) (by decide) h0) h)
  · obtain ⟨_, h⟩ := vyperERC20Bucket2 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) (vyperERC20_block_331_taken hF (by rd_ov)
      (xor_selWord_ne_of_miss rfl (by decide) (by decide) h2) h)
  · obtain ⟨_, h⟩ := vyperERC20Bucket3 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) (vyperERC20_block_24_taken hF (by rd_ov)
      (xor_selWord_ne_of_miss rfl (by decide) (by decide) h4) h)
  · obtain ⟨_, h⟩ := vyperERC20Bucket4 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) h
  · obtain ⟨_, h⟩ := vyperERC20Bucket5 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) (vyperERC20_block_769_taken hF (by rd_ov)
      (xor_selWord_ne_of_miss rfl (by decide) (by decide) h1) h)
  · obtain ⟨_, h⟩ := vyperERC20Bucket6 hF (state := state) (substate := substate) hcode hg hm
    exact vyperERC20_block_797 hF (by rd_ov) (vyperERC20_block_681_taken hF (by rd_ov)
      (xor_selWord_ne_of_miss rfl (by decide) (by decide) h5) h)

end Dispatcher

/-! ## The call value and call data size guard of a matched function -/

/-- `CALLVALUE | (CALLDATASIZE < n)` is zero exactly when the call value is zero and the call data
    holds `n` bytes. -/
theorem guard_eq_zero {msg : Message fork} {n : Nat} (hn : n < 2 ^ 256)
    (hwv : msg.value = 0) (hsz : n ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (BitVec.ofNat 256 n)) = 0 := by
  rw [hwv, ult_zero (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize,
    Nat.mod_eq_of_lt hn]; omega)]
  rfl

theorem guard_ne_zero_value {msg : Message fork} {n : Nat} (hwv : msg.value ≠ 0) :
    bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (BitVec.ofNat 256 n)) ≠ 0 := by
  intro h
  apply hwv
  unfold bitwiseOr at h
  exact (BitVec.or_eq_zero_iff.mp h).1

theorem guard_ne_zero_short {msg : Message fork} {n : Nat} (hn : n < 2 ^ 256)
    (hsz : msg.data.size < n) :
    bitwiseOr msg.value (lessThan (BitVec.ofNat 256 msg.data.size) (BitVec.ofNat 256 n)) ≠ 0 := by
  intro h
  unfold bitwiseOr at h
  have h2 := (BitVec.or_eq_zero_iff.mp h).2
  have hlt : (BitVec.ofNat 256 msg.data.size).toNat < (BitVec.ofNat 256 n).toNat := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    have := Nat.mod_le msg.data.size (2 ^ 256); omega
  rw [ult_one hlt] at h2
  exact absurd h2 (by decide)

/-- The address check `w >> 160` is zero exactly on canonical words. -/
theorem shr160_eq_zero {w : U256} (hw : w.toNat < 2 ^ 160) : bitwiseShr (160 : U256) w = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold bitwiseShr
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (160 : U256).toNat = 160 from rfl,
    Nat.shiftRight_eq_div_pow, u256_zero_toNat]
  exact Nat.div_eq_of_lt hw

theorem shr160_ne_zero {w : U256} (hw : ¬ w.toNat < 2 ^ 160) : bitwiseShr (160 : U256) w ≠ 0 := by
  intro h
  have hn := congrArg BitVec.toNat h
  unfold bitwiseShr at hn
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (160 : U256).toNat = 160 from rfl,
    Nat.shiftRight_eq_div_pow, u256_zero_toNat] at hn
  have := (Nat.div_eq_zero_iff_lt (by positivity)).mp hn
  omega

end VyperERC20
