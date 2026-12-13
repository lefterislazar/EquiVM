import Examples.Caller.Bytecode
import Examples.Caller.RuntimeBlocks
import Examples.Caller.Selectors
import Examples.Caller.Initcode
import Examples.Caller.InitcodeBlocks
import Examples.Caller.Spec
import Reasoning.ABI
import Reasoning.ABIComposite
import Reasoning.EVMWord
import Reasoning.WordArithmetic
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Storage
import Reasoning.Memory
import Reasoning.HeapMemory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Constructor
import Reasoning.ExternalCall
import Reasoning.VyperCalls
import Reasoning.VyperImmutables

/-!
# Caller — refinement proof for `run(address t, uint256 n)`

`run` makes an **external call** `t.pow2(n)` and stores the result in `stored`.  The external call
is *opaque*: nothing is assumed about the code at `t`.  The EVM `CALL` (`RD.typedCall`) and the
Stele `externalCall` (`typedCallViaEVM`) both run Stele's `messageCall`, so their outcomes coincide
**when both call from the same frame**; the success branch then stores the decoded return word
(EVM `SSTORE` ↔ Stele `.assign`).

The bytecode runs compose the generated block summaries of `RuntimeBlocks.lean`
(`scripts/generate_rd_blocks.py`), which stop at the `CALL` (pc 143); the call itself is
`RD.typedCall` / `RD.callDepthLimit`.  The one hand-stepped segment is the `SSTORE` in static mode
(`callerX_static`): the generated summary of block 194 covers only the non-static `SSTORE`.

## The open point: the frame of the call (ETHLIB-NOTES §11, ExternalCall)

`RD.typedCall` gives the call from the cursor's frame `e` at the `CALL`, pinned only up to reads
(`dropReads e.state = dropReads state`) and with an unpinned substate, while Stele's body calls from
the transaction's start frame.  EthLib's `processMessage` is not known to respect that equivalence
(warm/cold accesses change gas the callee can observe), so the coincidence is taken as the
well-formedness condition `callerCallWF` of the runtime refinement: from the start frame the call
has the outcome it has from the cursor's frame, and its output is shorter than `2^256` bytes (the
old `Θ` bridge gave that bound from gas).  `callerCallWF` also asks that the state can fetch the
code of every account (and of its EIP-7702 delegate), which `RD.typedCall` needs.  The depth-limit
case needs no assumption (`callNotMade_depthLimit`).
-/

namespace Examples.Caller

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds holds_self Routes Route)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## The well-formedness condition -/

/-- **The call-frame condition** (the open point above), on a transaction's state and message:
    every account's code (and an EIP-7702 delegate's) can be fetched, and a value-free `CALL` made
    from a frame with the message and the state (up to reads) of the transaction has, from the
    transaction's start frame, the same status and output and a state equal up to reads; its output
    is shorter than `2^256` bytes. -/
def callerCallWF : StorageWF := fun fork state msg =>
  (∀ a : Address, ∃ (c : ByteArray) (route : Route),
      state.getCode (state.getAccount a).codeHash = .ok c ∧ Routes fork state c route) ∧
  ∀ (substate : Substate) (g : Nat) (e e' : Evm fork Nat) (target : Address)
    (calldata : ByteArray) (z : Bool) (out : ByteArray),
    e.message = msg → dropReads e.state = dropReads state →
    messageCall fork .call e target 0 calldata (z, e', out) →
    out.size < 2 ^ 256 ∧
    ∃ e'' : Evm fork Nat, messageCall fork .call (startFrame msg state substate g) target 0 calldata
        (z, e'', out) ∧ dropReads e''.state = dropReads e'.state

/-! ## Dispatch and decoding -/

/-- `run`'s selector bytes `0x381fd190`. -/
abbrev callerSel : ByteArray := ⟨#[0x38, 0x1f, 0xd1, 0x90]⟩

/-- Single-selector dispatch bundle (via `callerSelectorBytes`). -/
theorem callerDispatch : SingleSelectorDispatch Caller.callerContract Caller.runTransition callerSel :=
  singleSelectorDispatch rfl rfl callerSelectorBytes rfl

/-- The arm's `EQ` against the selector word is Stele's 4-byte comparison. -/
theorem callerEvmSelector (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (941609360 : U256) (solcSelectorWord msg) =
      if (callerSel == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := callerSel) rfl

/-- The address argument word. -/
abbrev callerArgT (cd : ByteArray) : U256 := calldataWord cd 4

/-- The `uint256` argument word. -/
abbrev callerArgN (cd : ByteArray) : U256 := calldataWord cd 36

/-- The decoded argument store of `run(address t, uint256 n)`. -/
abbrev callerArgStore (cd : ByteArray) : Stele.Store :=
  ((∅ : Stele.Store).insert "t" (.address (ByteOrder.toBE 20 (callerArgT cd).toNat))).insert "n"
    (.int (Int.ofNat (callerArgN cd).toNat))

theorem callerDecode_ok {cd : ByteArray} (hsz68 : 68 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (callerArgT cd).toNat < 2 ^ 160) :
    decodeCalldata (Caller.runTransition.params.map Param.name)
        (transitionSignature Caller.runTransition).paramTypes cd = some (callerArgStore cd) :=
  decodeCalldata_addr_uint256_ok (x := "t") (y := "n") hsz68 hbig hcanon

theorem callerDecode_none_short {cd : ByteArray} (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 68) :
    decodeCalldata (Caller.runTransition.params.map Param.name)
        (transitionSignature Caller.runTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_short (x := "t") (y := "n") hsz4 hshort

theorem callerDecode_none_noncanon {cd : ByteArray} (hsz68 : 68 ≤ cd.size)
    (hbig : cd.size < 2 ^ 255 + 4) (hnc : ¬ (callerArgT cd).toNat < 2 ^ 160) :
    decodeCalldata (Caller.runTransition.params.map Param.name)
        (transitionSignature Caller.runTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_noncanon (x := "t") (y := "n") hsz68 hbig hnc

theorem callerDecode_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (Caller.runTransition.params.map Param.name)
        (transitionSignature Caller.runTransition).paramTypes cd = none :=
  decodeCalldata_addr_uint256_none_huge (x := "t") (y := "n") hbig

/-- The decoder's length word: solc computes `end − head` as `(4 + (size − 4)) − 4`. -/
theorem callerLenWord (s : U256) : ((4 : U256) + (s - 4)) - 4 = sub s 4 := by
  rw [sub_eq_sub]; bv_omega

/-- The return decoder's length word: `(p + size) − p`. -/
theorem callerRetLenWord (s : U256) : ((128 : U256) + s) - 128 = s := by bv_omega

/-! ## Stele side -/

section Stele

theorem callerEvalT {L imms : Stele.Store} {evm : Evm fork Nat} {tval : Address}
    (ht : L.get? "t" = some (.address tval)) :
    evalExpr? callerConfig { contract := Caller.callerContract, locals := L, immutables := imms } evm
      (.var "t") = .ok (.address tval) := by
  simp only [evalExpr?, EvalResult.ofOption, ht]

theorem callerEvalZero {L imms : Stele.Store} {evm : Evm fork Nat} :
    evalExpr? callerConfig { contract := Caller.callerContract, locals := L, immutables := imms } evm
      (.intLit 0) = .ok (.int 0) := by
  simp only [evalExpr?]; rfl

theorem callerEvalArgs {L imms : Stele.Store} {evm : Evm fork Nat} {nval : Int}
    (hn : L.get? "n" = some (.int nval)) :
    evalExprs? callerConfig { contract := Caller.callerContract, locals := L, immutables := imms }
      evm [.var "n"] = .ok [.int nval] := by
  simp only [evalExprs?, evalExpr?, EvalResult.ofOption, hn, EvalResult.bind, bind, pure]

/-- `stored = tmp` writes the word to slot 0. -/
theorem callerAssign {imms : Stele.Store} (evm : Evm fork Nat) (L : Stele.Store) (w : U256)
    (hbase : L.get? "stored" = none) :
    assignStorageRef? callerConfig
        { contract := Caller.callerContract, locals := L, immutables := imms } evm
        .storage { base := "stored", steps := [] } (.int (Int.ofNat w.toNat)) =
      .ok ({ contract := Caller.callerContract, locals := L, immutables := imms },
           setOwnStorage evm ((ownStorage evm).store 0 w)) := by
  refine assignStorageRef_storage_scalar (er := { base := "stored", steps := [] })
    (layout := Caller.callerStorageLayout) (loc := uint256Loc 0)
    (ty := .elem (.int (.uint ⟨256, by decide⟩))) hbase ?_ ?_ rfl rfl (Or.inl ⟨_, rfl⟩) ?_
  · simp [evalStorageRef, bind, EvalResult.bind, pure]
  · simp [storageTypeAt?, Caller.callerContract]
  · rw [storageLocStore_uint256]; rfl

/-- **The body stores the decoded result.**  A successful call whose return decodes to `w`, then
    the storage write. -/
theorem callerBodySuccess {imms : Stele.Store} (evm : Evm fork Nat) (L : Stele.Store)
    {tval : Address} {nval : Int} {w : U256} {evm' : Evm fork Nat} {out : ByteArray}
    (hwv : evm.message.value = 0) (ht : L.get? "t" = some (.address tval))
    (hn : L.get? "n" = some (.int nval)) (hstored : L.get? "stored" = none)
    (hcall : typedCallViaEVM fork callerConfig evm tval "pow2" 0 [.int nval] (true, evm', out))
    (hdec : callerConfig.externalABI.decode? "pow2" out = some [.int (Int.ofNat w.toNat)])
    (hstatic : evm'.message.isStatic = false) :
    ExecTransitionBody fork callerConfig Caller.callerContract evm L Caller.runTransition.body
      (.returned { contract := Caller.callerContract
                   locals := L.insert "tmp" (.int (Int.ofNat w.toNat))
                   immutables := imms }
        (setOwnStorage evm' ((ownStorage evm').store 0 w)) none) imms :=
  ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.externalCallSuccess (Or.inl rfl) (callerEvalT ht) callerEvalZero
      (callerEvalArgs hn) hcall hdec) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hstatic)
      (by simp only [evalExpr?, EvalResult.ofOption, store_get_self, collapseReturns])
      (callerAssign evm' _ w (by rw [store_get_ne _ _ (by decide)]; exact hstored)))
      ExecBlock.nil

/-- Static mode: after a successful call the body halts at its storage write. -/
theorem callerBodyStatic {imms : Stele.Store} (evm : Evm fork Nat) (L : Stele.Store)
    {tval : Address} {nval : Int} {w : U256} {evm' : Evm fork Nat} {out : ByteArray}
    (hwv : evm.message.value = 0) (ht : L.get? "t" = some (.address tval))
    (hn : L.get? "n" = some (.int nval)) (hstored : L.get? "stored" = none)
    (hcall : typedCallViaEVM fork callerConfig evm tval "pow2" 0 [.int nval] (true, evm', out))
    (hdec : callerConfig.externalABI.decode? "pow2" out = some [.int (Int.ofNat w.toNat)])
    (hstatic : evm'.message.isStatic = true) :
    ExecTransitionBody fork callerConfig Caller.callerContract evm L Caller.runTransition.body
      .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (ExecStmt.externalCallSuccess (Or.inl rfl) (callerEvalT ht) callerEvalZero
      (callerEvalArgs hn) hcall hdec) <|
    ExecBlock.consStatic (ExecStmt.assignStatic
      (by simp only [evalExpr?, EvalResult.ofOption, store_get_self, collapseReturns])
      (callerAssign evm' _ w (by rw [store_get_ne _ _ (by decide)]; exact hstored)) hstatic)

/-- A failed call (`z = false`) reverts the body. -/
theorem callerBodyExtFail {imms : Stele.Store} (evm : Evm fork Nat) (L : Stele.Store)
    {tval : Address} {nval : Int} {evm' : Evm fork Nat} {out : ByteArray}
    (hwv : evm.message.value = 0) (ht : L.get? "t" = some (.address tval))
    (hn : L.get? "n" = some (.int nval))
    (hcall : typedCallViaEVM fork callerConfig evm tval "pow2" 0 [.int nval] (false, evm', out)) :
    ExecTransitionBody fork callerConfig Caller.callerContract evm L Caller.runTransition.body
      .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consRevert (ExecStmt.externalCallFailure (Or.inl rfl) (callerEvalT ht)
      callerEvalZero (callerEvalArgs hn) hcall)

/-- A successful call whose return data does not decode reverts the body. -/
theorem callerBodyDecodeRevert {imms : Stele.Store} (evm : Evm fork Nat) (L : Stele.Store)
    {tval : Address} {nval : Int} {evm' : Evm fork Nat} {out : ByteArray}
    (hwv : evm.message.value = 0) (ht : L.get? "t" = some (.address tval))
    (hn : L.get? "n" = some (.int nval))
    (hcall : typedCallViaEVM fork callerConfig evm tval "pow2" 0 [.int nval] (true, evm', out))
    (hdec : callerConfig.externalABI.decode? "pow2" out = none) :
    ExecTransitionBody fork callerConfig Caller.callerContract evm L Caller.runTransition.body
      .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consRevert (ExecStmt.externalCallReturnDecodeRevert (Or.inl rfl) (callerEvalT ht)
      callerEvalZero (callerEvalArgs hn) hcall hdec)

/-- The return decoder on at least one word (and fewer than `2^255` bytes) gives its first word. -/
theorem callerDecodeReturn_ok {out : ByteArray} (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255) :
    callerConfig.externalABI.decode? "pow2" out =
      some [.int (Int.ofNat (Reasoning.VyperCalls.retWord out).toNat)] := by
  have h1 := decodeReturnValues_uint256_ok h32 hbig
  have h2 := Reasoning.VyperCalls.decodeReturn_uint256_ok out h32 hbig
  unfold decodeReturnValue? at h2
  show decodeReturnValues? [abiUInt256] out = _
  rw [h1] at h2 ⊢
  simp only [Option.some.injEq, List.cons.injEq, and_true] at h2 ⊢
  simpa using h2

end Stele

/-! ## Memory facts -/

/-- The selector word the body writes at the free pointer. -/
abbrev callerSelWord : U256 := bitwiseShl (224 : U256) (bitwiseAnd (4294967295 : U256) (1143701499 : U256))

/-- Memory at the `CALL`: the selector word at 128, then the argument `n` at 132. -/
abbrev callerCallMem (n : U256) : ByteArray :=
  writeWord (writeWord solcFreePtrMem 128 callerSelWord) 132 n

theorem callerSelMem_mod : (writeWord solcFreePtrMem 128 callerSelWord).size % 32 = 0 :=
  size_writeWord_mod solcFreePtrMem_mod _ _

theorem callerCallMem_mod (n : U256) : (callerCallMem n).size % 32 = 0 :=
  size_writeWord_mod callerSelMem_mod _ _

theorem callerCallMem_holds64 (n : U256) : Holds (callerCallMem n) 64 (wordBytes 128) :=
  ((solcFreePtrMem_holds64.writeWord solcFreePtrMem_mod callerSelWord (.inl (by decide))).writeWord
    callerSelMem_mod n (.inl (by decide)))

/-- The bytes the `CALL` sends: `pow2`'s selector, then the argument word. -/
theorem callerCalldata (n : U256) :
    memoryReadBytes (grow (callerCallMem n) [(128, 36), (128, 32)]) 128 36 =
      Caller.pow2Selector ++ wordBytes n := by
  have h1 : Holds (writeWord solcFreePtrMem 128 callerSelWord) 128
      (Caller.pow2Selector ++ ⟨(List.replicate 28 0).toArray⟩) := by
    have := holds_writeWord solcFreePtrMem_mod 128 callerSelWord
    rwa [show wordBytes callerSelWord = Caller.pow2Selector ++ ⟨(List.replicate 28 0).toArray⟩ by
      decide +kernel] at this
  have h2 : Holds (callerCallMem n) 128 Caller.pow2Selector :=
    h1.left.writeWord callerSelMem_mod n (.inl (by decide))
  have h3 : Holds (callerCallMem n) (128 + Caller.pow2Selector.size) (wordBytes n) :=
    holds_writeWord callerSelMem_mod 132 n
  have h4 := (h2.append h3).grow [(128, 36), (128, 32)]
  have hsz : (Caller.pow2Selector ++ wordBytes n).size = 36 := by
    rw [ByteArray.size_append, size_wordBytes]; rfl
  rw [← hsz]; exact h4.2

/-- The encoding Stele computes for `pow2(n)` is the bytes the `CALL` sends. -/
theorem callerEncode (n : U256) :
    callerConfig.externalABI.encode? "pow2" [.int (Int.ofNat n.toNat)] =
      some (memoryReadBytes (grow (callerCallMem n) [(128, 36), (128, 32)]) 128 36) := by
  rw [callerCalldata]
  show some (Caller.pow2Selector ++ wordBytes (U256.fromSigned (Int.ofNat n.toNat))) = _
  rw [show U256.fromSigned (Int.ofNat n.toNat) = n from keyValueToWord_uint256 n]

/-! ## The bytecode runs -/

section Runs

open RuntimeBlocks

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem callerX_callvalue_ne (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  caller_block_12 hF (by rd_ov)
    (caller_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: the guard jumps to pc 15, the free pointer stored. -/
theorem callerGuard (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork callerBytecode msg g (startFrame msg state substate g) 15 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, caller_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState hcode hg)⟩

/-- `calldatasize < 4`: the size check reverts. -/
theorem callerX_short (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := callerGuard hF (state := state) (substate := substate) hcode hg hwv
  caller_block_41 hF (by rd_ov) (caller_block_15_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

/-- Past the size check, at the selector arm (pc 25). -/
theorem callerAtSelector (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork callerBytecode msg g (startFrame msg state substate g) 25 [] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := callerGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, caller_block_15_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

/-- A wrong selector: the arm is not taken and the fallthrough reverts. -/
theorem callerX_nomatch (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : (callerSel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := callerAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  caller_block_41 hF (by rd_ov)
    (caller_block_25_fallthrough hF (by rd_ov)
      ((callerEvmSelector msg hsz).trans (by rw [hmatch]; rfl)) h)

/-- The matching arm, then the decoder's call setup (pc 45 → 348). -/
theorem callerX_toDecode (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : (callerSel == msg.data.extract 0 4) = true) :
    ∃ C, RD fork callerBytecode msg g (startFrame msg state substate g) 348
      [4, 4 + (BitVec.ofNat 256 msg.data.size - 4), 66, 71, solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := callerAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  ⟨_, caller_block_45 hF (by rd_ov)
    (caller_block_25_taken hF (by rd_ov)
      (ne_of_eq_of_ne (callerEvmSelector msg hsz) (by rw [hmatch]; decide)) h)⟩

/-- The argument area is short or huge: the decoder's signed length check reverts. -/
theorem callerX_badLen (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : (callerSel == msg.data.extract 0 4) = true)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 64 = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := callerX_toDecode hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    hmatch
  caller_block_203 hF (by rd_ov) (caller_block_362 hF (by rd_ov)
    (caller_block_348_fallthrough hF (by rd_ov) (by rw [callerLenWord, hslt]; decide) h))

/-- The decoder reads the address word and reaches its cleanness check (pc 264). -/
theorem callerX_to264 (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : (callerSel == msg.data.extract 0 4) = true) :
    ∃ C, RD fork callerBytecode msg g (startFrame msg state substate g) 264
      [bitwiseAnd (callerArgT msg.data) (0xffffffffffffffffffffffffffffffffffffffff : U256),
        callerArgT msg.data, 291, callerArgT msg.data, 4,
        4 + (BitVec.ofNat 256 msg.data.size - 4), 383, 0, 0, 0, 4,
        4 + (BitVec.ofNat 256 msg.data.size - 4), 66, 71, solcSelectorWord msg]
      solcFreePtrMem .empty state C := by
  have hsize : msg.data.size < 2 ^ 256 := by omega
  obtain ⟨_, h348⟩ := callerX_toDecode hF (state := state) (substate := substate) hcode hg hwv
    (by omega) hsize hmatch
  have hlen : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 64 = 0 :=
    solcCalldataStaticLenCheckOk (words := 2) hsz68 hbig hsize
  have h370 := caller_block_348_taken hF (by rd_ov)
    (by rw [callerLenWord, hlen, isZero_zero]; decide) h348
  have h277 := caller_block_370 hF (by rd_ov) h370
  dsimp only [caller_block_370_stack] at h277
  rw [show (4 : U256) + 0 = 4 from rfl] at h277
  have h255 := caller_block_277 hF (by rd_ov) h277
  have h238 := caller_block_255 hF (by rd_ov) h255
  have h207 := caller_block_238 hF (by rd_ov) h238
  have h248 := caller_block_207 hF (by rd_ov) (by jump_dest) h207
  exact ⟨_, caller_block_248 hF (by jump_dest) h248⟩

/-- A non-canonical address word: the cleanness check reverts. -/
theorem callerX_noncanon (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : (callerSel == msg.data.extract 0 4) = true)
    (hnc : ¬ (callerArgT msg.data).toNat < 2 ^ 160) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h264⟩ := callerX_to264 hF (state := state) (substate := substate) hcode hg hwv hsz68
    hbig hmatch
  refine caller_block_271 hF (by rd_ov) (caller_block_264_fallthrough hF (by rd_ov) ?_ h264)
  have hne : callerArgT msg.data ≠ bitwiseAnd (callerArgT msg.data) solcAddrMask :=
    fun he => hnc (he ▸ solcAddrMask_result_canonical _)
  exact ite_eq_right hne

/-- **Decoded** (pc 45 → 73): both arguments decoded, at the body with `n` and `t` on the stack. -/
theorem callerX_decoded (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : (callerSel == msg.data.extract 0 4) = true)
    (hcanon : (callerArgT msg.data).toNat < 2 ^ 160) :
    ∃ C, RD fork callerBytecode msg g (startFrame msg state substate g) 73
      [callerArgN msg.data, callerArgT msg.data, 71, solcSelectorWord msg]
      solcFreePtrMem .empty state C := by
  obtain ⟨_, h264⟩ := callerX_to264 hF (state := state) (substate := substate) hcode hg hwv hsz68
    hbig hmatch
  have h274 := caller_block_264_taken hF (by rd_ov)
    (by rw [show (0xffffffffffffffffffffffffffffffffffffffff : U256) = solcAddrMask from rfl,
      solcAddrMask_clean (w := callerArgT msg.data) hcanon, uInt256_eq_self]; decide) h264
  have h291 := caller_block_274 hF (by jump_dest) h274
  have h383 := caller_block_291 hF (by jump_dest) h291
  have h328 := caller_block_383 hF (by rd_ov) h383
  dsimp only [caller_block_383_stack] at h328
  rw [show (4 : U256) + 32 = 36 from rfl] at h328
  have h306 := caller_block_328 hF (by rd_ov) h328
  have h297 := caller_block_306 hF (by rd_ov) h306
  have h315 := caller_block_297 hF (by rd_ov) (by jump_dest) h297
  have h325 := caller_block_315_taken hF (by rd_ov) (by rw [uInt256_eq_self]; decide) h315
  have h342 := caller_block_325 hF (by jump_dest) h325
  have h400 := caller_block_342 hF (by jump_dest) h342
  have h66 := caller_block_400 hF (by jump_dest) h400
  exact ⟨_, caller_block_66 hF (by rd_ov) h66⟩

/-- **The body up to the `CALL`** (pc 73 → 143): the calldata `pow2(n)` written at the free
    pointer, the `CALL`'s operands on the stack. -/
theorem callerX_toCall (hcode : msg.code = callerBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : (callerSel == msg.data.extract 0 4) = true)
    (hcanon : (callerArgT msg.data).toNat < 2 ^ 160) :
    ∃ C ga, RD fork callerBytecode msg g (startFrame msg state substate g) 143
      [ga, callerArgT msg.data, 0, 128, 36, 128, 32, 164, 1143701499, callerArgT msg.data,
        callerArgN msg.data, callerArgT msg.data, 71, solcSelectorWord msg]
      (callerCallMem (callerArgN msg.data)) .empty state C := by
  obtain ⟨_, h73⟩ := callerX_decoded hF (state := state) (substate := substate) hcode hg hwv hsz68
    hbig hmatch hcanon
  have h425 := caller_block_73 hF (m105 := 128) (by rd_ov) solcFreePtrMem_holds64 h73
  dsimp only [caller_block_73_stack, caller_block_73_memory] at h425
  rw [show (0xffffffffffffffffffffffffffffffffffffffff : U256) = solcAddrMask from rfl,
    solcAddrMask_clean_left (w := callerArgT msg.data) hcanon,
    show (4 : U256) + 128 = 132 from rfl] at h425
  have h410 := caller_block_425 hF (by rd_ov) h425
  have h297 := caller_block_410 hF (by rd_ov) h410
  have h419 := caller_block_297 hF (by rd_ov) (by jump_dest) h297
  have h444 := caller_block_419 hF (by rd_ov) (by jump_dest) h419
  have h130 := caller_block_444 hF (by jump_dest) h444
  have h143 := caller_block_130 hF (m135 := 128) (by rd_ov)
    (callerCallMem_holds64 (callerArgN msg.data)) h130
  exact ⟨_, _, h143⟩

/-- The call failed: `iszero(success)` jumps to the bail-out, which copies the return data and
    reverts. -/
theorem callerX_callFailed {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState}
    {C : Nat} {R : List U256} (hR : R.length + 8 ≤ 1024)
    (h : RD fork callerBytecode msg g e0 144 (0 :: R) mem rdata st C) :
    RDrev fork msg e0 :=
  caller_block_151 hF (by rd_ov) (by rw [Nat.zero_add, BitVec.toNat_ofNat]; exact Nat.mod_le _ _)
    (caller_block_144_fallthrough hF (by rd_ov) (by rw [isZero_zero]; decide) h)

/-- The call succeeded and returned at least a word (fewer than `2^255` bytes): the return
    decoder's length check passes and the body reaches its storage write (pc 194) with the first
    return word. -/
theorem callerX_to194 {e0 : Evm fork Nat} {st : TransactionState} {C : Nat} {a n s : U256}
    {out : ByteArray} (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (h : RD fork callerBytecode msg g e0 144 [1, 164, 1143701499, a, n, a, 71, s]
      (callOutputMem (callerCallMem n) out 128 36 128 32) out st C) :
    ∃ mem C', RD fork callerBytecode msg g e0 194 [calldataWord out 0, n, a, 71, s] mem out st C' := by
  have hmod := callerCallMem_mod n
  have h158 := caller_block_144_taken hF (by rd_ov) (by decide) h
  have h470 := caller_block_158 hF (m165 := 128) (by rd_ov)
    (callOutput32_holds_below hmod (callerCallMem_holds64 n) (by rw [size_wordBytes]; decide)) h158
  dsimp only [caller_block_158_stack, caller_block_158_memory, caller_block_144_taken_stack] at h470
  have hslt := slt_ofNat_lit_zero (n := out.size) (m := 32) (by decide) h32 hbig
  have h491 := caller_block_470_taken hF (by rd_ov)
    (by rw [callerRetLenWord]; exact (by rw [hslt]; decide :
      isZero (signedLessThan (BitVec.ofNat 256 out.size) (BitVec.ofNat 256 32)) ≠ 0)) h470
  have h450 := caller_block_491 hF (by rd_ov) h491
  dsimp only [caller_block_491_stack, caller_block_470_taken_stack] at h450
  rw [show (128 : U256) + 0 = 128 from rfl] at h450
  have h306 := caller_block_450 hF (m453 := calldataWord out 0) (by rd_ov)
    ((callOutput32_holds_word hmod h32).writeWord (callOutput32_mod hmod) _ (.inr (by decide))) h450
  have h297 := caller_block_306 hF (by rd_ov) h306
  have h315 := caller_block_297 hF (by rd_ov) (by jump_dest) h297
  have h325 := caller_block_315_taken hF (by rd_ov) (by rw [uInt256_eq_self]; decide) h315
  have h464 := caller_block_325 hF (by jump_dest) h325
  have h504 := caller_block_464 hF (by jump_dest) h464
  have h194 := caller_block_504 hF (by jump_dest) h504
  exact ⟨_, _, h194⟩

/-- The call succeeded but returned fewer than 32 or at least `2^255` bytes: the return decoder's
    length check reverts. -/
theorem callerX_badReturn {e0 : Evm fork Nat} {st : TransactionState} {C : Nat} {a n s : U256}
    {out : ByteArray} (hbad : out.size < 32 ∨ 2 ^ 255 ≤ out.size) (hsz : out.size < 2 ^ 256)
    (h : RD fork callerBytecode msg g e0 144 [1, 164, 1143701499, a, n, a, 71, s]
      (callOutputMem (callerCallMem n) out 128 36 128 32) out st C) :
    RDrev fork msg e0 := by
  have hmod := callerCallMem_mod n
  have h158 := caller_block_144_taken hF (by rd_ov) (by decide) h
  have h470 := caller_block_158 hF (m165 := 128) (by rd_ov)
    (callOutput32_holds_below hmod (callerCallMem_holds64 n) (by rw [size_wordBytes]; decide)) h158
  dsimp only [caller_block_158_stack, caller_block_158_memory, caller_block_144_taken_stack] at h470
  have hslt : signedLessThan (BitVec.ofNat 256 out.size) (BitVec.ofNat 256 32) = 1 := by
    rcases hbad with hb | hb
    · exact slt_ofNat_lit_one_low (by decide) hb
    · exact slt_lit_one_high (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]; exact hb)
  exact caller_block_203 hF (by rd_ov) (caller_block_483 hF (by rd_ov)
    (caller_block_470_fallthrough hF (by rd_ov)
      (by rw [callerRetLenWord]; exact (by rw [hslt]; decide :
        isZero (signedLessThan (BitVec.ofNat 256 out.size) (BitVec.ofNat 256 32)) = 0)) h470))

/-- Success: `stored := ` the first return word, then `STOP`. -/
theorem callerX_success {e0 : Evm fork Nat} {st : TransactionState} {C : Nat} {a n s : U256}
    {out : ByteArray} (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hstatic : msg.isStatic = false)
    (h : RD fork callerBytecode msg g e0 144 [1, 164, 1143701499, a, n, a, 71, s]
      (callOutputMem (callerCallMem n) out 128 36 128 32) out st C) :
    RDret fork msg e0 (sstoreState st msg.currentTarget (U256.toBeBytes (0 : U256))
      (calldataWord out 0)) .empty := by
  obtain ⟨_, _, h194⟩ := callerX_to194 hF h32 hbig h
  obtain ⟨_, _, h71⟩ := caller_block_194 hF (by rd_ov) hstatic (by jump_dest) h194
  exact caller_block_71 hF h71

/-- Static mode: the `SSTORE` at pc 198 halts.  Hand-stepped: the generated summary of block 194
    covers only the non-static `SSTORE`. -/
theorem callerX_static {e0 : Evm fork Nat} {st : TransactionState} {C : Nat} {a n s : U256}
    {out : ByteArray} (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hstatic : msg.isStatic = true)
    (h : RD fork callerBytecode msg g e0 144 [1, 164, 1143701499, a, n, a, 71, s]
      (callOutputMem (callerCallMem n) out 128 36 128 32) out st C) :
    RDstatic fork msg e0 := by
  obtain ⟨_, _, h194⟩ := callerX_to194 hF h32 hbig h
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 194) rfl
  have r1 := h194.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head
  have d4 := d3.next 1 rfl
  exact r4.sstoreStatic d4.head hstatic

end Runs

/-! ## Refinement -/

section Refinement

variable {msg : Message fork} {state : TransactionState} {substate : Substate} {g : Nat}
  {held : GasMeter.gasHeld g ≤ msg.gas}

/-- A void return: empty output, no return value. -/
theorem callerVoidReturnEquiv : returnEquiv .empty none [] :=
  .fallthrough rfl rfl (by
    simp only [encodeReturnValues?, encodeABIValues?, abiTupleHeadSize?, List.reverse_nil,
      encodeABIValuesFrom?, bind, Option.bind, List.append_nil]
    rfl)

theorem callerDispatch_some (hmatch : (callerSel == msg.data.extract 0 4) = true) :
    dispatchMsg Caller.callerContract msg.data = some Caller.runTransition := by
  rw [callerDispatch.eq, hmatch]; rfl

/-- `callvalue ≠ 0`: every dispatch outcome reverts, as the guard does. -/
theorem callerNonPayable (h : RDrev fork msg (startFrame msg state substate g))
    (hwv : msg.value ≠ 0) :
    runtimeRefinementFor fork callerConfig Caller.callerContract msg state substate g held := by
  cases hm : (callerSel == msg.data.extract 0 4)
  · exact h.reEquivNoDispatch (callerDispatch.none_nomatch hm)
  have hd := callerDispatch_some (msg := msg) hm
  cases hdec : callerConfig.externalABI.decodeCalldata? (Caller.runTransition.params.map Param.name)
      (transitionSignature Caller.runTransition).paramTypes msg.data with
  | none => exact h.reEquivDecodingFailed hd hdec
  | some callargs => exact h.reEquivExecutionRevert hd hdec (bodyReverts_nonPayable hwv)

/-- **The call path** (arguments decoded): the `CALL` made (or not, at the depth limit), and the
    split on its status, its output size and the permission. -/
theorem callerReEquiv_run (hF : Fork.dencun ≤ fork) (hcode : msg.code = callerBytecode)
    (hwv : msg.value = 0) (hsz68 : 68 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : (callerSel == msg.data.extract 0 4) = true)
    (hcanon : (callerArgT msg.data).toNat < 2 ^ 160) (hwf : callerCallWF fork state msg) :
    runtimeRefinementFor fork callerConfig Caller.callerContract msg state substate g held := by
  have hg : g ≤ msg.gas := held
  have hwv' : (startFrame msg state substate g).message.value = 0 := hwv
  have hd := callerDispatch_some (msg := msg) hmatch
  have hdec := callerDecode_ok hsz68 hbig hcanon
  have hLt : (callerArgStore msg.data).get? "t" =
      some (.address (toAddressMasked (callerArgT msg.data))) := by
    rw [store_get_ne _ _ (by decide), store_get_self, toBE_twenty_eq_toAddressMasked]
  have hLn : (callerArgStore msg.data).get? "n" =
      some (.int (Int.ofNat (callerArgN msg.data).toNat)) := store_get_self _ _ _
  have hLs : (callerArgStore msg.data).get? "stored" = none := by
    rw [store_get_ne2 _ _ _ (by decide) (by decide)]; simp
  have hcd := callerEncode (callerArgN msg.data)
  have hfork : Fork.berlin ≤ fork := Nat.le_trans (by decide) hF
  -- The `CALL` at 143 sits inside the section starting at 130.
  have d0 := Examples.Caller.Bytecode.decodes_code hF (t := 130) rfl
  have d143 := ((((((((((d0.next 1 rfl).next 2 rfl).next 2 rfl).next 1 rfl).next 1 rfl).next 1 rfl
    ).next 1 rfl).next 1 rfl).next 1 rfl).next 1 rfl).next 1 rfl
  have hop : opAt fork callerBytecode 143 = some .call := d143.head
  obtain ⟨_, _, h143⟩ := callerX_toCall hF (state := state) (substate := substate) hcode hg hwv
    hsz68 hbig hmatch hcanon
  obtain ⟨calleeCode, route, hcodeF, hroute⟩ := hwf.1 (toAddressMasked (callerArgT msg.data))
  by_cases hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT
  · obtain ⟨_, child, -, rd, hor⟩ := RD.call hfork h143 hop hcodeF hroute hdepth
    rcases hor with hu | ⟨e, hem, hes, hcall⟩
    · exact .unconstrained (by rw [Ξ_eq_run]; exact hu)
    obtain ⟨hosz, e'', hcall'', hst''⟩ := hwf.2 substate g e _ _ _ _ _ hem hes hcall
    have htyped := callCoincides (cfg := callerConfig) (perm := true) rfl hcd hcall''
    have hmsg'' : e''.message = msg := messageCall_message_eq hcall''
    have rd' : RD fork callerBytecode msg g (startFrame msg state substate g) 144
        ((if child.error.isNone then 1 else 0) ::
          [164, 1143701499, callerArgT msg.data, callerArgN msg.data, callerArgT msg.data, 71,
            solcSelectorWord msg])
        (callOutputMem (callerCallMem (callerArgN msg.data)) child.output 128 36 128 32)
        child.output child.state _ := rd
    cases hz : child.error.isNone
    · rw [hz] at htyped rd'
      exact (callerX_callFailed hF (by rd_ov) rd').reEquivExecutionRevert hd hdec
        (callerBodyExtFail (imms := ∅) _ _ hwv' hLt hLn htyped)
    rw [hz] at htyped rd'
    by_cases hbad : child.output.size < 32 ∨ 2 ^ 255 ≤ child.output.size
    · have hnone : callerConfig.externalABI.decode? "pow2" child.output = none := by
        rcases hbad with hb | hb
        · exact decodeReturnValues_uint256_none_short hb
        · exact decodeReturnValues_uint256_none_huge hb
      exact (callerX_badReturn hF hbad hosz rd').reEquivExecutionRevert hd hdec
        (callerBodyDecodeRevert (imms := ∅) _ _ hwv' hLt hLn htyped hnone)
    rw [not_or, Nat.not_lt, Nat.not_le] at hbad
    have hret := callerDecodeReturn_ok hbad.1 hbad.2
    cases hstatic : msg.isStatic
    · refine (callerX_success hF hbad.1 hbad.2 hstatic rd').reEquivExecutionGen hd hdec
        (callerBodySuccess (imms := ∅) _ _ hwv' hLt hLn hLs htyped hret
          (by rw [hmsg'']; exact hstatic)) ?_ callerVoidReturnEquiv
      refine (stateEquiv_of_dropReads ?_).trans
        (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv _ 0 _))
      have hinc : (incorporateChild fork (callAccesses e (toAddressMasked (callerArgT msg.data)))
          child).state = child.state := by
        unfold incorporateChild; split <;> rfl
      rw [hmsg'']; exact dropReads_sstoreState (hinc ▸ hst''.symm) _ _ _
    · exact (callerX_static hF hbad.1 hbad.2 hstatic rd').reEquivStaticHalt hd hdec
        (callerBodyStatic (imms := ∅) _ _ hwv' hLt hLn hLs htyped hret
          (by rw [hmsg'']; exact hstatic))
  · obtain ⟨_, -, rd⟩ := RD.callDepthLimit hfork h143 hop hcodeF hroute (by omega)
    have htyped := callNotMade_depthLimit (cfg := callerConfig) (perm := true)
      (evm := startFrame msg state substate g) (tgt := toAddressMasked (callerArgT msg.data)) hcd
      (show STACK_DEPTH_LIMIT < msg.depth + 1 by omega)
    exact (callerX_callFailed hF (by rd_ov) rd).reEquivExecutionRevert hd hdec
      (callerBodyExtFail (imms := ∅) _ _ hwv' hLt hLn htyped)

/-- **`callvalue = 0`**: split on calldata size, selector, argument length and address
    cleanness; the decoded case is `callerReEquiv_run`. -/
theorem callerReEquiv_callvalueZero (hF : Fork.dencun ≤ fork) (hcode : msg.code = callerBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hwf : callerCallWF fork state msg) :
    runtimeRefinementFor fork callerConfig Caller.callerContract msg state substate g held := by
  have hg : g ≤ msg.gas := held
  by_cases hsz4 : msg.data.size < 4
  · exact (callerX_short hF hcode hg hwv hsz4).reEquivNoDispatch (callerDispatch.none_short hsz4)
  rw [Nat.not_lt] at hsz4
  cases hm : (callerSel == msg.data.extract 0 4)
  · exact (callerX_nomatch hF hcode hg hwv hsz4 hsize hm).reEquivNoDispatch
      (callerDispatch.none_nomatch hm)
  have hd := callerDispatch_some (msg := msg) hm
  by_cases hsz68 : msg.data.size < 68
  · exact (callerX_badLen hF hcode hg hwv hsz4 hsize hm
      (solcCalldataStaticLenCheckShort (words := 2) hsz4 hsz68 hsize (by decide))).reEquivDecodingFailed
      hd (callerDecode_none_short hsz4 hsz68)
  rw [Nat.not_lt] at hsz68
  by_cases hbig : 2 ^ 255 + 4 ≤ msg.data.size
  · exact (callerX_badLen hF hcode hg hwv hsz4 hsize hm
      (solcCalldataStaticLenCheckHuge (words := 2) hbig hsize (by decide))).reEquivDecodingFailed
      hd (callerDecode_none_huge hbig)
  rw [Nat.not_le] at hbig
  by_cases hcanon : (callerArgT msg.data).toNat < 2 ^ 160
  · exact callerReEquiv_run hF hcode hwv hsz68 hbig hm hcanon hwf
  · exact (callerX_noncanon hF hcode hg hwv hsz68 hbig hm hcanon).reEquivDecodingFailed hd
      (callerDecode_none_noncanon hsz68 hbig hcanon)

/-- Every message to `callerBytecode` (under `callerCallWF`) at the meter `Nat` refines the spec. -/
theorem callerReEquiv (hF : Fork.dencun ≤ fork) (hcode : msg.code = callerBytecode)
    (hsize : msg.data.size < 2 ^ 256) (hwf : callerCallWF fork state msg) :
    runtimeRefinementFor fork callerConfig Caller.callerContract msg state substate g held := by
  by_cases hwv : msg.value = 0
  · exact callerReEquiv_callvalueZero hF hcode hwv hsize hwf
  · exact callerNonPayable (callerX_callvalue_ne hF hcode held hwv) hwv

end Refinement

/-- **Runtime refinement of `Caller`**, at every supported fork, at the meter `Nat`, for the
    transactions where the call-frame condition `callerCallWF` holds (see the module doc). -/
theorem callerCorrect :
    runtimeRefinementWithWFNatOn supportedForks callerCallWF noGasBound callerConfig
      callerBytecode Caller.callerContract :=
  fun _ hfork _ _ _ _ _ hcode hsize hwf _ => callerReEquiv hfork hcode hsize hwf

/-! ## Constructor and whole contract -/

/-- The runtime code sits in the initcode at offset 12. -/
theorem callerInitcode_holds12 : Holds callerInitcode 12 callerBytecode :=
  Reasoning.VyperImmutables.holds_append_right (off := 0) (holds_self _)

/-- The initcode copies the runtime code to memory and returns it (the generated summary
    `callerInit_block_0`). -/
theorem callerInitcodeRun (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat} (hcode : msg.code = callerInitcode)
    (hg : g ≤ msg.gas) :
    RDret fork msg (startFrame msg state substate g) state callerBytecode :=
  InitcodeBlocks.callerInit_block_0 hF (by rd_ov)
    (Reasoning.VyperImmutables.holds_copy (off := 0) (by decide +kernel) (by decide)
      callerInitcode_holds12 (by decide +kernel))
    (by decide +kernel) (RD.initState (state := state) (substate := substate) hcode hg)

/-- The initcode refines the (empty) constructor. -/
theorem callerConstructorCorrect :
    typedConstructorRefinementNat callerConfig callerInitcode Caller.callerContract
      (fun _ => callerBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl
    fun _ _ _ _ hfork hcode hg => callerInitcodeRun hfork hcode hg

/-- **Whole-contract refinement** at the meter `Nat`, under `callerCallWF`: the constructor, and
    the runtime code it deploys. -/
theorem callerContractCorrect :
    contractRefinementWFNatOn supportedForks callerCallWF noGasBound callerConfig callerInitcode
      Caller.callerContract :=
  contractRefinementWFNat.of_runtime callerConstructorCorrect fun _ _ => callerCorrect

end Examples.Caller
