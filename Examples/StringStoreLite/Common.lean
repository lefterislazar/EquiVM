import Examples.StringStoreLite.Spec
import Examples.StringStoreLite.Selectors
import Examples.StringStoreLite.Bytecode
import Examples.StringStoreLite.RuntimeBlocks_001
import Examples.StringStoreLite.RuntimeBlocks_002
import Examples.StringStoreLite.RuntimeBlocks_003
import Examples.StringStoreLite.RuntimeBlocks_004
import Examples.StringStoreLite.RuntimeBlocks_005
import Reasoning.ABI
import Reasoning.ABIViews
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Storage
import Reasoning.StorageLoops
import Reasoning.WordArithmetic
import Reasoning.EVMWord

/-!
# StringStoreLite — shared facts

The Stele side of the three transitions (each body as a function of the backend's answer on the
executing account's storage map), the dispatch and calldata-decoding facts, and the bytecode runs
every path shares: the non-payable guard, the selector arms, the string-header decoder at pc 869
(`solidityDecodeBytesLengthHeader` on the EVM side), and the return encoder.  The bytecode runs
compose the generated block summaries of `RuntimeBlocks_00*.lean`.
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The 4-byte selector of the call data is `sel`. -/
abbrev selIs (msg : Message fork) (sel : ByteArray) : Prop :=
  (sel == msg.data.extract 0 4) = true

/-! ## Stele side -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The evaluated reference of `current`. -/
abbrev currentER : EvaledStorageRef := { base := "current", steps := [] }

/-- The string backend's answer for `current` on a storage map. -/
abbrev currentRead (s : SlotMap) : EvalResult Value :=
  stringStoreLiteConfig.storageBackend.read currentER .string s

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `current` resolves to the `string` declared in slot 0, whatever the (non-aliasing) locals. -/
theorem currentResolve (evm : Evm fork Meter) {L imms : Stele.Store}
    (hl : L.get? "current" = none) :
    resolveStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract, locals := L, immutables := imms } evm currentRef =
        .ok (currentER, .string) := by
  have hl' : L["current"]? = none := by simpa using hl
  simp [resolveStorageRef?, hl', evalStorageRef, evalStorageRefSteps, currentRef,
    storageTypeAt?, stringStoreLiteContract, storageDecls, stringSt, EvalResult.ofOption,
    EvalResult.bind, pure, bind]

/-- The header word of `current` in a storage map. -/
abbrev currentHeader (s : SlotMap) : U256 := s.load 0

theorem currentLayout_anchor :
    stringStoreLiteLayout currentER = some (.anchor 0) := rfl

theorem currentConfig_backend :
    stringStoreLiteConfig.storageBackend = solidityStorageBackend stringStoreLiteLayout := rfl

/-- The length the backend reads is the decoded header. -/
theorem currentLength_eq (s : SlotMap) :
    stringStoreLiteConfig.storageBackend.length currentER .string s =
      solidityNatResultToEval (solidityDecodeBytesLengthHeader (currentHeader s)) := by
  simp [stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?,
    solidityReadBytesLength?, solidityAnchor?, bind, Option.bind, currentHeader]

/-- A malformed header makes the backend's read revert. -/
theorem currentRead_revert {s : SlotMap}
    (h : solidityDecodeBytesLengthHeader (currentHeader s) = .revert) :
    currentRead s = .revert := by
  have hslot : solidityBytesBaseSlotAndLength? stringStoreLiteLayout currentER s = .revert :=
    solidityBytesBaseSlotAndLength?_revert_of_layout currentLayout_anchor rfl h
  simp [currentRead, stringStoreLiteConfig, solidityStorageBackend, solidityReadStorage?,
    solidityReadBytesValue?, hslot, solidityValueResultToEval]

/-- A well-formed header of length `n` makes the read return `n` bytes. -/
theorem currentRead_ok {s : SlotMap} {n : Nat}
    (h : solidityDecodeBytesLengthHeader (currentHeader s) = .ok n) :
    ∃ copy : ByteArray, currentRead s = .ok (.bytes copy) ∧ copy.size = n := by
  have hslot : solidityBytesBaseSlotAndLength? stringStoreLiteLayout currentER s = .ok (0, n) :=
    solidityBytesBaseSlotAndLength?_ok_of_layout currentLayout_anchor rfl h
  by_cases hlt : n < 32
  · refine ⟨(wordBytes (s.load 0)).extract 0 n, ?_, ?_⟩
    · simp [currentRead, stringStoreLiteConfig, solidityStorageBackend, solidityReadStorage?,
        solidityReadBytesValue?, hslot, hlt, solidityValueResultToEval]
    · simp [ByteArray.size_extract]; omega
  · refine ⟨(readSolidityBytesDataWordsFrom s 0 0 (solidityBytesDataWordCount n)).extract 0 n,
      ?_, ?_⟩
    · simp [currentRead, stringStoreLiteConfig, solidityStorageBackend, solidityReadStorage?,
        solidityReadBytesValue?, hslot, hlt, solidityValueResultToEval]
    · have hcover : n ≤ 32 * solidityBytesDataWordCount n := by
        unfold solidityBytesDataWordCount; omega
      simp [ByteArray.size_extract, hcover]

/-- The backend's `delete current` on a well-formed header. -/
theorem currentClear_ok {s : SlotMap} {n : Nat}
    (h : solidityDecodeBytesLengthHeader (currentHeader s) = .ok n) :
    stringStoreLiteConfig.storageBackend.clear currentER .string s =
      .ok (if checkBytesPacked 0 s then s.store 0 0
        else clearSolidityBytesDataWordsFrom (s.store 0 0) 0 0 ((n + 31) / 32)) := by
  have hslot : solidityBytesBaseSlotAndLength? stringStoreLiteLayout currentER s = .ok (0, n) :=
    solidityBytesBaseSlotAndLength?_ok_of_layout currentLayout_anchor rfl h
  simp [stringStoreLiteConfig, solidityStorageBackend, solidityClearStorage?,
    solidityPrepareBytesWrite?, hslot, solidityBytesHeaderWord, solidityStateResultToEval]

/-! ### `currentLength()` -/

/-- A well-formed header: `currentLength()` returns its length. -/
theorem currentLengthBodyReturns {imms : Stele.Store} (evm : Evm fork Meter) {n : Nat}
    (hwv : evm.message.value = 0)
    (hlen : solidityDecodeBytesLengthHeader (currentHeader (ownStorage evm)) = .ok n) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅
      currentLengthGetter.body
      (.returned { contract := stringStoreLiteContract, locals := ∅, immutables := imms } evm
        (some [(.int n)])) imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).returns (by
      simp only [evalExpr?, currentResolve evm (L := ∅) (imms := imms) (by simp),
        currentLength_eq, hlen, solidityNatResultToEval, bind, EvalResult.bind, pure])

/-- A malformed header: `currentLength()` reverts. -/
theorem currentLengthBodyReverts {imms : Stele.Store} (evm : Evm fork Meter)
    (hwv : evm.message.value = 0)
    (hlen : solidityDecodeBytesLengthHeader (currentHeader (ownStorage evm)) = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅
      currentLengthGetter.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).run
      (ExecBlock.consRevert (ExecStmt.returnRevert (by
        simp only [evalExprs?, evalExpr?, currentResolve evm (L := ∅) (imms := imms) (by simp),
          currentLength_eq, hlen, solidityNatResultToEval, bind, EvalResult.bind, pure])))

/-! ### `clearCurrent()` -/

/-- The locals after `string memory copy = current`. -/
abbrev clearLocals (copy : ByteArray) : Stele.Store := (∅ : Stele.Store).insert "copy" (.bytes copy)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `delete current` is the backend's clear, written back. -/
theorem deleteCurrent_ok (evm : Evm fork Meter) {L imms : Stele.Store}
    (hl : L.get? "current" = none) {s' : SlotMap}
    (h : stringStoreLiteConfig.storageBackend.clear currentER .string (ownStorage evm) = .ok s') :
    deleteStorage? stringStoreLiteConfig
      { contract := stringStoreLiteContract, locals := L, immutables := imms } evm currentRef =
        .ok (setOwnStorage evm s') := by
  unfold deleteStorage?
  rw [ite_eq_right (by simp [usesTransientStorage, currentRef, stringStoreLiteContract, storageDecls])]
  simp only [currentResolve evm hl, bind, EvalResult.bind, h]
  rfl

/-- A malformed header: reading `current` into `copy` reverts. -/
theorem clearCurrentBodyReverts {imms : Stele.Store} (evm : Evm fork Meter)
    (hwv : evm.message.value = 0)
    (hlen : solidityDecodeBytesLengthHeader (currentHeader (ownStorage evm)) = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅
      clearCurrentTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).run
      (ExecBlock.consRevert (ExecStmt.letDeclRevert (by
        simp only [evalExpr?, currentResolve evm (L := ∅) (imms := imms) (by simp), bind,
          EvalResult.bind]
        exact currentRead_revert hlen)))

/-- A well-formed header of length `n`: `clearCurrent()` deletes `current` and returns `n`. -/
theorem clearCurrentBodyReturns {imms : Stele.Store} (evm : Evm fork Meter) {n : Nat}
    {s' : SlotMap} (hwv : evm.message.value = 0) (hstatic : evm.message.isStatic = false)
    (hlen : solidityDecodeBytesLengthHeader (currentHeader (ownStorage evm)) = .ok n)
    (hclear : stringStoreLiteConfig.storageBackend.clear currentER .string (ownStorage evm) =
      .ok s') :
    ∃ copy, ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅
      clearCurrentTransition.body
      (.returned ⟨stringStoreLiteContract, clearLocals copy, imms⟩
        (setOwnStorage evm s') (some [(.int n)])) imms := by
  obtain ⟨copy, hread, hsize⟩ := currentRead_ok hlen
  refine ⟨copy, ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl ?_) <|
        ExecBlock.consNormal (ExecStmt.delete hstatic
          (deleteCurrent_ok evm (L := clearLocals copy) (by simp [clearLocals]) hclear)) <|
          ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton ?_))⟩
  · simp only [evalExpr?, currentResolve evm (L := ∅) (imms := imms) (by simp), bind,
      EvalResult.bind]
    exact hread
  · simp [evalExpr?, readLocalPath?, hsize, EvalResult.bind, bind, pure]

/-- Static mode: `clearCurrent()` halts at its `delete`. -/
theorem clearCurrentBodyStatic {imms : Stele.Store} (evm : Evm fork Meter) {n : Nat}
    {s' : SlotMap} (hwv : evm.message.value = 0) (hstatic : evm.message.isStatic = true)
    (hlen : solidityDecodeBytesLengthHeader (currentHeader (ownStorage evm)) = .ok n)
    (hclear : stringStoreLiteConfig.storageBackend.clear currentER .string (ownStorage evm) =
      .ok s') :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅
      clearCurrentTransition.body .staticViolation imms := by
  obtain ⟨copy, hread, -⟩ := currentRead_ok hlen
  exact ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl (by
          simp only [evalExpr?, currentResolve evm (L := ∅) (imms := imms) (by simp), bind,
            EvalResult.bind]
          exact hread)) <|
        ExecBlock.consStatic (ExecStmt.deleteStatic
          (deleteCurrent_ok evm (L := clearLocals copy) (by simp [clearLocals]) hclear) hstatic)

/-! ### `set(string)` -/

/-- The locals after decoding `value` and `string memory copy = value`. -/
abbrev setLocals (v : ByteArray) : Stele.Store :=
  ((∅ : Stele.Store).insert "value" (.bytes v)).insert "copy" (.bytes v)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `current = copy` is the backend's write. -/
theorem assignCurrent_eq (evm : Evm fork Meter) {imms : Stele.Store} (v : ByteArray) :
    assignStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract, locals := setLocals v, immutables := imms } evm
      .storage currentRef (.bytes v) =
      (stringStoreLiteConfig.storageBackend.write currentER .string (.bytes v)
        (ownStorage evm)).bind fun s' =>
          .ok (⟨stringStoreLiteContract, setLocals v, imms⟩, setOwnStorage evm s') := by
  simp only [assignStorageRef?, currentResolve evm (L := setLocals v) (imms := imms)
    (by simp [setLocals]), bind, EvalResult.bind, pure]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalCopy (evm : Evm fork Meter) {imms : Stele.Store} (v : ByteArray) :
    evalExpr? stringStoreLiteConfig ⟨stringStoreLiteContract, setLocals v, imms⟩ evm
      (.var "copy") = .ok (.bytes v) := by
  simp [evalExpr?, EvalResult.ofOption, setLocals]

/-- The prefix of `set`'s body: the guard and `copy = value`. -/
theorem setBodyPrefix {imms : Stele.Store} (evm : Evm fork Meter) (v : ByteArray)
    (hwv : evm.message.value = 0) :
    ABlock fork stringStoreLiteConfig evm
      { contract := stringStoreLiteContract, locals := (∅ : Stele.Store).insert "value" (.bytes v),
        immutables := imms } setTransition.body
      { contract := stringStoreLiteContract, locals := setLocals v, immutables := imms }
      (setTransition.body.drop 2) :=
  (ABlock.start.requireStep (evalCallvalueEq_true hwv)).letStep
    (by simp [evalExpr?, EvalResult.ofOption])

/-- `set(v)` writes `v` and returns its length. -/
theorem setBodyReturns {imms : Stele.Store} (evm : Evm fork Meter) (v : ByteArray) {s' : SlotMap}
    (hwv : evm.message.value = 0) (hstatic : evm.message.isStatic = false)
    (hwrite : stringStoreLiteConfig.storageBackend.write currentER .string (.bytes v)
      (ownStorage evm) = .ok s') :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Stele.Store).insert "value" (.bytes v)) setTransition.body
      (.returned ⟨stringStoreLiteContract, setLocals v, imms⟩
        (setOwnStorage evm s') (some [(.int v.size)])) imms :=
  ExecFuncBody.execBlockRet <| (setBodyPrefix evm v hwv).run <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hstatic)
        (evalCopy evm v)
        (by rw [assignCurrent_eq, hwrite]; rfl)) <|
      ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton (by
        simp [evalExpr?, readLocalPath?, setLocals, EvalResult.bind, bind, pure])))

/-- Static mode: `set(v)` halts at its storage write. -/
theorem setBodyStatic {imms : Stele.Store} (evm : Evm fork Meter) (v : ByteArray) {s' : SlotMap}
    (hwv : evm.message.value = 0) (hstatic : evm.message.isStatic = true)
    (hwrite : stringStoreLiteConfig.storageBackend.write currentER .string (.bytes v)
      (ownStorage evm) = .ok s') :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Stele.Store).insert "value" (.bytes v)) setTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <| (setBodyPrefix evm v hwv).run <|
    ExecBlock.consStatic (ExecStmt.assignStatic
      (evalCopy evm v)
      (by rw [assignCurrent_eq, hwrite]; rfl) hstatic)

/-- A malformed old header: `set(v)` reverts at its storage write. -/
theorem setBodyReverts {imms : Stele.Store} (evm : Evm fork Meter) (v : ByteArray)
    (hwv : evm.message.value = 0)
    (hwrite : stringStoreLiteConfig.storageBackend.write currentER .string (.bytes v)
      (ownStorage evm) = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Stele.Store).insert "value" (.bytes v)) setTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <| (setBodyPrefix evm v hwv).run <|
    ExecBlock.consRevert (ExecStmt.assignStoreRevert
      (evalCopy evm v)
      (by rw [assignCurrent_eq, hwrite]; rfl))

end Stele

/-! ## Dispatch and calldata decoding -/

/-- Function selectors, in `stringStoreLiteContract.transitions` order. -/
def stringStoreLiteSelBytes : Nat → ByteArray
  | 0 => ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ -- set(string)
  | 1 => ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ -- clearCurrent()
  | _ => ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ -- currentLength()

theorem stringStoreLiteTransitions :
    stringStoreLiteContract.transitions =
      [setTransition, clearCurrentTransition, currentLengthGetter] := rfl

theorem stringStoreLiteDispatch_set {cd : ByteArray}
    (hsel : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg stringStoreLiteContract cd = some setTransition :=
  dispatchMsg_eq_some_of_split (pre := []) (post := [clearCurrentTransition, currentLengthGetter])
    (htr := rfl) (hpre := by simp) (hhit := by rw [selectorOf, setSelectorBytes]; exact hsel)

theorem stringStoreLiteDispatch_currentLength {cd : ByteArray}
    (hsel : ((⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg stringStoreLiteContract cd = some currentLengthGetter := by
  have hcd := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (pre := [setTransition, clearCurrentTransition]) (post := [])
    (htr := rfl) (hpre := ?_) (hhit := by rw [selectorOf, currentLengthSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, setSelectorBytes, hcd]; decide
  · rw [selectorOf, clearCurrentSelectorBytes, hcd]; decide

theorem stringStoreLiteDispatch_clearCurrent {cd : ByteArray}
    (hsel : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg stringStoreLiteContract cd = some clearCurrentTransition := by
  have hcd := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (pre := [setTransition]) (post := [currentLengthGetter])
    (htr := rfl) (hpre := ?_) (hhit := by rw [selectorOf, clearCurrentSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  rw [selectorOf, setSelectorBytes, hcd]; decide

theorem stringStoreLiteDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg stringStoreLiteContract cd = none := by
  rw [dispatchMsg_eq_dispatchList stringStoreLiteContract cd, stringStoreLiteTransitions]
  refine dispatchList_none_short _ (fun t ht => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, setSelectorBytes]; rfl
  · rw [selectorOf, clearCurrentSelectorBytes]; rfl
  · rw [selectorOf, currentLengthSelectorBytes]; rfl

theorem stringStoreLiteDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 3 → (stringStoreLiteSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg stringStoreLiteContract cd = none := by
  rw [dispatchMsg_eq_dispatchList stringStoreLiteContract cd, stringStoreLiteTransitions]
  refine dispatchList_none_of_all_ne fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, setSelectorBytes]; exact hnm 0 (by omega)
  · rw [selectorOf, clearCurrentSelectorBytes]; exact hnm 1 (by omega)
  · rw [selectorOf, currentLengthSelectorBytes]; exact hnm 2 (by omega)

theorem stringStoreLiteDecode_currentLength {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (currentLengthGetter.params.map Param.name)
      (transitionSignature currentLengthGetter).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

theorem stringStoreLiteDecode_clearCurrent {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (clearCurrentTransition.params.map Param.name)
      (transitionSignature clearCurrentTransition).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- `set`'s parameter list, as the decoder sees it. -/
theorem setParams :
    (setTransition.params.map Param.name, (transitionSignature setTransition).paramTypes) =
      (["value"], [ABIType.string]) := rfl

theorem decodeCalldata_set_none_headShort {cd : ByteArray}
    (hsz : 4 ≤ cd.size) (hshort : cd.size < 36) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none := by
  show decodeCalldata ["value"] [.string] cd = none
  unfold decodeCalldata
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have hread : ABI.readNat? (cd.toList.drop 4) 0 = none := by
    have hnotRead : ¬ 32 ≤ cd.toList.length - 4 := by omega
    unfold ABI.readNat? ABI.readWord? ABI.readBytes?
    simp [hnotRead]
  rw [ite_eq_right (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [ite_eq_right (by rintro ⟨_, h⟩; rw [htlen] at h; omega)]
  rw [ite_eq_right (by rintro ⟨_, h⟩; rw [List.length_drop, htlen] at h; omega)]
  rw [ite_eq_right (by rintro ⟨_, h⟩; rw [htlen] at h; omega)]
  simp [decodeCalldata.decodeArgs, ABI.abiTupleHeadSize?, ABI.decodeABIValues?,
    ABI.isDynamicABIType, hread, bind, Option.bind_none, Option.bind_some]

theorem decodeCalldata_set_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none :=
  decodeCalldata_string_none_huge (x := "value") hbig

theorem decodeCalldata_set_none_totalHigh {cd : ByteArray} (hbig : 2 ^ 255 ≤ cd.size) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none :=
  decodeCalldata_string_none_total_huge (x := "value") hbig

theorem decodeCalldata_set_none_offsetHuge {cd : ByteArray} (hsz36 : 36 ≤ cd.size)
    (hoff : ABI.solcMaxU64 < (calldataWord cd 4).toNat) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none :=
  decodeCalldata_string_none_offset_huge (x := "value") hsz36 hoff

theorem decodeCalldata_set_none_lengthShort {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hhi : cd.size < 2 ^ 255 + 4)
    (hshort : cd.size < 4 + (calldataWord cd 4).toNat + 32) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none :=
  decodeCalldata_string_none_length_short (x := "value") hsz36 hhi hshort

theorem decodeCalldata_set_none_lengthHuge {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hhi : cd.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenHuge : ABI.solcMaxU64 < (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none :=
  decodeCalldata_string_none_length_huge (x := "value") hsz36 hhi hoffMax hlenWord hlenHuge

/-- The payload of `set`'s string argument, as the decoder takes it. -/
def setPayload (cd : ByteArray) : List UInt8 :=
  ((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
    (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat

theorem decodeCalldata_set_none_payloadShort {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hhi : cd.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenMax : ¬ ABI.solcMaxU64 < (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)
    (hpayload : (setPayload cd).length ≠ (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd = none :=
  decodeCalldata_string_none_payload_short (x := "value") hsz36 hhi hoffMax hlenWord hlenMax
    hpayload

/-- The decoded `value` of `set`. -/
def setDecodedValueBytes (cd : ByteArray) : ByteArray := ⟨(setPayload cd).toArray⟩

theorem setDecodedValueBytes_size {cd : ByteArray}
    (hpayload : (setPayload cd).length = (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    (setDecodedValueBytes cd).size = (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat := by
  rw [← hpayload]; simp [setDecodedValueBytes]

theorem decodeCalldata_set_some {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hsizeSign : cd.size < 2 ^ 255)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenMax : ¬ ABI.solcMaxU64 < (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)
    (hpayload : (setPayload cd).length = (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes cd =
      some ((∅ : Stele.Store).insert "value" (.bytes (setDecodedValueBytes cd))) :=
  decodeCalldata_string_some (x := "value") hsz36 hsizeSign hoffMax hlenWord hlenMax hpayload

theorem selIs_size {msg : Message fork} {sel : ByteArray} (hs : sel.size = 4)
    (h : selIs msg sel) : 4 ≤ msg.data.size :=
  calldata_size_ge_of_selIs msg.data sel hs h

end StringStoreLite
