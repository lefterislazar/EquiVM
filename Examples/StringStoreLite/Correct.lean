import Examples.StringStoreLite.SetRun
import Examples.StringStoreLite.ClearCurrent
import Reasoning.VyperDispatch
import Reasoning.RefineNat

/-!
# StringStoreLite — runtime refinement

`stringStoreLiteCorrect`: every message to the deployed bytecode refines the Stele contract, at the
meter `Nat`.  The proof splits on the call value, the selector, the calldata decoding and the old
header of slot 0, and pairs each bytecode run (`Runs`, `ClearCurrent`, `SetRun`) with the Stele
body's outcome (`Common`).  The storage the Stele backend writes back is related to the
bytecode's `SSTORE`s by `clearBridge` and `setBridge`.
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## The backend's write of `current` -/

/-- The map the backend's write of `v` over a well-formed old header of length `n` leaves. -/
def writeMap (s : SlotMap) (n : Nat) (v : ByteArray) : SlotMap :=
  if v.size < 32 then
    (if checkBytesPacked 0 s then s
      else clearSolidityBytesDataWordsFrom s 0 0 (solidityBytesDataWordCount n)).store 0
      (solidityShortBytesWord v)
  else
    (writeSolidityBytesDataWordsFrom
      (if checkBytesPacked 0 s then s
        else clearSolidityBytesDataWordsFrom s 0 (solidityBytesDataWordCount v.size)
          (solidityBytesDataWordCount n - solidityBytesDataWordCount v.size))
      0 v 0 (solidityBytesDataWordCount v.size)).store 0 (solidityBytesHeaderWord v.size)

theorem currentWrite_ok {s : SlotMap} {n : Nat}
    (h : solidityDecodeBytesLengthHeader (currentHeader s) = .ok n) (v : ByteArray) :
    stringStoreLiteConfig.storageBackend.write currentER .string (.bytes v) s =
      .ok (writeMap s n v) := by
  have hslot : solidityBytesBaseSlotAndLength? stringStoreLiteLayout currentER s = .ok (0, n) :=
    solidityBytesBaseSlotAndLength?_ok_of_layout currentLayout_anchor rfl h
  unfold writeMap
  simp [stringStoreLiteConfig, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, hslot, solidityStateResultToEval]
  by_cases hv : v.size < 32 <;> simp [hv]

theorem currentWrite_revert {s : SlotMap}
    (h : solidityDecodeBytesLengthHeader (currentHeader s) = .revert) (v : ByteArray) :
    stringStoreLiteConfig.storageBackend.write currentER .string (.bytes v) s = .revert := by
  have hslot : solidityBytesBaseSlotAndLength? stringStoreLiteLayout currentER s = .revert :=
    solidityBytesBaseSlotAndLength?_revert_of_layout currentLayout_anchor rfl h
  simp [stringStoreLiteConfig, solidityStorageBackend, solidityWriteStorage?,
    solidityWriteBytesValue?, hslot, solidityStateResultToEval]

theorem decodeHeader_ne_error {h : U256} : solidityDecodeBytesLengthHeader h ≠ .error := by
  rw [decodeHeader_eq]; split <;> simp

/-! ## The written-back storage is the bytecode's `SSTORE`s -/

/-- `delete current`. -/
theorem clearBridge (msg : Message fork) (tx : TransactionState) {n : Nat}
    (hpk : checkBytesPacked 0 (OwnStorage.ownStorage tx msg.currentTarget) = decide (n < 32)) :
    EVM.StateEquiv (clearFinal msg tx n)
      (OwnStorage.setOwnStorage tx msg.currentTarget
        (if checkBytesPacked 0 (OwnStorage.ownStorage tx msg.currentTarget) then
          (OwnStorage.ownStorage tx msg.currentTarget).store 0 0
        else clearSolidityBytesDataWordsFrom
          ((OwnStorage.ownStorage tx msg.currentTarget).store 0 0) 0 0 ((n + 31) / 32))) := by
  have hst := stateEquiv_setOwnStorage_ownStorage_store tx msg.currentTarget 0 0
  unfold clearFinal
  by_cases hs : n < 32
  · simp only [hpk, hs, decide_true, ite_true]
    exact StateEquiv.symm hst
  · simp only [hpk, hs, decide_false, Bool.false_eq_true, ite_false]
    exact StateEquiv.symm (StateEquiv.trans
      (setOwnStorage_clearSolidityBytesDataWordsFrom_stateEquiv tx _ _ 0 0 _)
      (clearDataWordsForwardFrom_congr hst _ _ _ _))

/-- The stale-word clearing. -/
theorem cleanBridge (tx : TransactionState) (a : Address) {n : Nat} (hn : n < 2 ^ 255) {L : U256}
    (hL : L.toNat ≤ ABI.solcMaxU64) {idx cnt : Nat} (hidx : idx = cleanStart L.toNat)
    (hcnt : cnt = solidityBytesDataWordCount n - idx)
    (hpk : checkBytesPacked 0 (OwnStorage.ownStorage tx a) = decide (n < 32)) :
    EVM.StateEquiv
      (OwnStorage.setOwnStorage tx a
        (if checkBytesPacked 0 (OwnStorage.ownStorage tx a) then OwnStorage.ownStorage tx a
          else clearSolidityBytesDataWordsFrom (OwnStorage.ownStorage tx a) 0 idx cnt))
      (cleanState a tx (BitVec.ofNat 256 n) L) := by
  unfold ABI.solcMaxU64 at hL
  have hO : (BitVec.ofNat 256 n).toNat = n := ulit_toNat' _ (by omega)
  unfold cleanState
  rw [hO]
  by_cases hs : n < 32
  · simp only [hpk, hs, decide_true, ite_true]
    rw [show cleanCount n L.toNat = 0 by unfold cleanCount; rw [ite_eq_left (Or.inl (by omega))]]
    exact stateEquiv_setOwnStorage_ownStorage tx a
  · simp only [hpk, hs, decide_false, Bool.false_eq_true, ite_false]
    refine StateEquiv.trans (setOwnStorage_clearSolidityBytesDataWordsFrom_stateEquiv tx a _ 0 _ _)
      (StateEquiv.trans (clearDataWordsForwardFrom_congr
        (stateEquiv_setOwnStorage_ownStorage tx a) a _ _ _) ?_)
    have hc : cleanCount n L.toNat = cnt := by
      unfold cleanCount solidityBytesDataWordCount at *
      subst hidx hcnt
      unfold cleanStart
      split <;> split <;> omega
    rw [hc, clearDataWordsForwardFrom_shift_ofNat _ _ _ (by
      unfold solidityBytesDataWordCount at hcnt
      subst hidx hcnt; unfold cleanStart; split <;> omega)]
    rw [BitVec.add_zero]
    subst hidx
    exact EVM.StateEquiv.refl _

/-- `current = copy`. -/
theorem setBridge (tx : TransactionState) (a : Address) {n : Nat} (hn : n < 2 ^ 255) (v : ByteArray)
    {L : U256} (hLv : L.toNat = v.size) (hL : L.toNat ≤ ABI.solcMaxU64)
    (hpk : checkBytesPacked 0 (OwnStorage.ownStorage tx a) = decide (n < 32)) :
    EVM.StateEquiv (setFinal a tx (BitVec.ofNat 256 n) L v)
      (OwnStorage.setOwnStorage tx a (writeMap (OwnStorage.ownStorage tx a) n v)) := by
  unfold setFinal writeMap
  by_cases hs : v.size < 32
  · rw [ite_eq_left (by omega), ite_eq_left hs]
    have hb := cleanBridge tx a hn hL (idx := 0) (cnt := solidityBytesDataWordCount n)
      (by unfold cleanStart; rw [ite_eq_left (by omega)]) (by omega) hpk
    exact StateEquiv.symm (StateEquiv.trans (stateEquiv_setOwnStorage_store tx a _ 0 _)
      (StateEquiv.sstoreState hb _ _ _))
  · rw [ite_eq_right (by omega), ite_eq_right hs]
    have hw : (L.toNat + 31) / 32 = solidityBytesDataWordCount v.size := by
      unfold solidityBytesDataWordCount; rw [hLv]
    have hb := cleanBridge tx a hn hL (idx := solidityBytesDataWordCount v.size)
      (cnt := solidityBytesDataWordCount n - solidityBytesDataWordCount v.size)
      (by unfold cleanStart; rw [ite_eq_right (by omega), hw]) rfl hpk
    rw [hw, solidityBytesHeaderWord_eq_len_mul_two_add_one hLv.symm (by omega) hL]
    exact StateEquiv.symm (StateEquiv.trans (stateEquiv_setOwnStorage_store tx a _ 0 _)
      (StateEquiv.sstoreState (StateEquiv.trans
        (setOwnStorage_writeSolidityBytesDataWordsFrom_stateEquiv tx a _ 0 v 0 _)
        (solidityDataWordsForwardFrom_congr hb a 0 v 0 _)) _ _ _))

/-- A length returned as `uint256`. -/
theorem retNat {n : Nat} (hn : n < 2 ^ 256) :
    returnEquiv (wordBytes (BitVec.ofNat 256 n)) (some [.int n]) [uint256] := by
  have := returnEquiv_of_encode (uint256ReturnEncoding (BitVec.ofNat 256 n))
  rwa [ulit_toNat' _ hn] at this

/-! ## The arms -/

section Arms

variable {msg : Message fork} {state : TransactionState} {substate : Substate} {g : Nat}
  {held : GasMeter.gasHeld g ≤ msg.gas}

/-- The header of slot 0 the Stele backend reads at entry is the one the bytecode loads. -/
theorem hdr0_eq (msg : Message fork) (state : TransactionState) (substate : Substate) (g : Nat) :
    currentHeader (ownStorage (startFrame msg state substate g)) = hdr0 state msg :=
  storage_initState_load state substate g msg 0

/-- `currentLength()`. -/
theorem currentLengthRefines (hF : Fork.dencun ≤ fork) (hcode : msg.code = stringStoreLiteBytecode)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = true) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract msg state substate g
      held := by
  have hg : g ≤ msg.gas := held
  have hd := stringStoreLiteDispatch_currentLength hm
  have hdec := stringStoreLiteDecode_currentLength hsz
  have hh := hdr0_eq msg state substate g
  cases hdh : solidityDecodeBytesLengthHeader (hdr0 state msg) with
  | error => exact absurd hdh decodeHeader_ne_error
  | revert =>
    exact (sslX_currentLength_rev hF hcode hg hwv hsz hsize h0 hm hdh).reEquivExecutionRevert hd
      hdec (currentLengthBodyReverts _ hwv (by rw [hh]; exact hdh))
  | ok n =>
    exact (sslX_currentLength_ok hF hcode hg hwv hsz hsize h0 hm hdh).reEquivExecution hd hdec
      (currentLengthBodyReturns _ hwv (by rw [hh]; exact hdh))
      (retNat (by have := decodeHeader_lt hdh; omega))

/-- `clearCurrent()`. -/
theorem clearCurrentRefines (hF : Fork.dencun ≤ fork) (hcode : msg.code = stringStoreLiteBytecode)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = false)
    (h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4) = false)
    (hm : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4) = true) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract msg state substate g
      held := by
  have hg : g ≤ msg.gas := held
  have hd := stringStoreLiteDispatch_clearCurrent hm
  have hdec := stringStoreLiteDecode_clearCurrent hsz
  have hh := hdr0_eq msg state substate g
  cases hdh : solidityDecodeBytesLengthHeader (hdr0 state msg) with
  | error => exact absurd hdh decodeHeader_ne_error
  | revert =>
    exact (sslX_clearCurrent_rev hF hcode hg hwv hsz hsize h0 h2 hm hdh).reEquivExecutionRevert hd
      hdec (clearCurrentBodyReverts _ hwv (by rw [hh]; exact hdh))
  | ok n =>
    have hlen : solidityDecodeBytesLengthHeader
        (currentHeader (ownStorage (startFrame msg state substate g))) = .ok n := by
      rw [hh]; exact hdh
    have hcl := currentClear_ok hlen
    cases hst : msg.isStatic
    · obtain ⟨_, hbody⟩ := clearCurrentBodyReturns (imms := ∅) _ hwv hst hlen hcl
      exact (sslX_clearCurrent_ok hF hcode hg hwv hsz hsize h0 h2 hm hst hdh).reEquivExecutionGen
        hd hdec hbody (clearBridge msg state (decodeHeader_packed hlen))
        (retNat (by have := decodeHeader_lt hdh; omega))
    · exact (sslX_clearCurrent_static hF hcode hg hwv hsz hsize h0 h2 hm hst hdh).reEquivStaticHalt
        hd hdec (clearCurrentBodyStatic _ hwv hst hlen hcl)

/-- `set(string)`. -/
theorem setRefines (hF : Fork.dencun ≤ fork) (ha : SetArm msg g) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract msg state substate g
      held := by
  have hd : dispatchMsg stringStoreLiteContract msg.data = some setTransition :=
    stringStoreLiteDispatch_set ha.sel
  have hsz4 := ha.sz4
  by_cases hhead : msg.data.size < 36 ∨ 2 ^ 255 + 4 ≤ msg.data.size
  · refine (setX_head hF ha hhead).reEquivDecodingFailed hd ?_
    rcases hhead with h | h
    · exact decodeCalldata_set_none_headShort hsz4 h
    · exact decodeCalldata_set_none_huge h
  have hsz36 : 36 ≤ msg.data.size := by omega
  have hbig : msg.data.size < 2 ^ 255 + 4 := by omega
  by_cases hoff : ABI.solcMaxU64 < (calldataWord msg.data 4).toNat
  · exact (setX_offsetHuge hF ha hsz36 hbig hoff).reEquivDecodingFailed hd
      (decodeCalldata_set_none_offsetHuge hsz36 hoff)
  by_cases hls : msg.data.size < 4 + (calldataWord msg.data 4).toNat + 32 ∨
      2 ^ 255 ≤ msg.data.size
  · refine (setX_lenShort hF ha hsz36 hbig hoff hls).reEquivDecodingFailed hd ?_
    rcases hls with h | h
    · exact decodeCalldata_set_none_lengthShort hsz36 hbig h
    · exact decodeCalldata_set_none_totalHigh h
  have hlenWord : 4 + (calldataWord msg.data 4).toNat + 32 ≤ msg.data.size := by omega
  have hsign : msg.data.size < 2 ^ 255 := by omega
  have hslt := calldataStart_slt_one msg.data hoff hlenWord hsign
  by_cases hlenMax :
      ABI.solcMaxU64 < (calldataWord msg.data (4 + (calldataWord msg.data 4).toNat)).toNat
  · exact (setX_lengthHuge hF ha hsz36 hbig hoff hslt
      (calldataLengthMaxWord_one_of_abi msg.data hoff hlenMax)).reEquivDecodingFailed hd
      (decodeCalldata_set_none_lengthHuge hsz36 hbig hoff hlenWord hlenMax)
  by_cases hpl : (setPayload msg.data).length =
      (calldataWord msg.data (4 + (calldataWord msg.data 4).toNat)).toNat
  swap
  · exact (setX_payloadShort hF ha hsz36 hbig hoff hslt
      (calldataLengthMaxWord_of_abi msg.data hoff hlenMax)
      (calldataPayloadWord_one_of_payload_short msg.data ha.size hoff hlenWord hlenMax
        hpl)).reEquivDecodingFailed
      hd (decodeCalldata_set_none_payloadShort hsz36 hbig hoff hlenWord hlenMax hpl)
  have hok : SetOk msg.data := ⟨hsz36, hsign, hoff, hlenWord, hlenMax, hpl⟩
  have hdec := decodeCalldata_set_some hsz36 hsign hoff hlenWord hlenMax hpl
  have hv : setPay msg.data = setDecodedValueBytes msg.data := setPay_eq hoff hlenWord hpl
  have hLv : (setLen msg.data).toNat = (setDecodedValueBytes msg.data).size := by
    rw [← hv]; exact SetOk.paySize.symm
  have hh := hdr0_eq msg state substate g
  cases hdh : solidityDecodeBytesLengthHeader (hdr0 state msg) with
  | error => exact absurd hdh decodeHeader_ne_error
  | revert =>
    exact (setX_hdrRev hF ha hok hdh).reEquivExecutionRevert hd hdec
      (setBodyReverts _ _ ha.value (currentWrite_revert (by rw [hh]; exact hdh) _))
  | ok n =>
    have hlen : solidityDecodeBytesLengthHeader
        (currentHeader (ownStorage (startFrame msg state substate g))) = .ok n := by
      rw [hh]; exact hdh
    have hw := currentWrite_ok hlen (setDecodedValueBytes msg.data)
    cases hst : msg.isStatic
    · refine (setX_ok hF ha hok hst hdh).reEquivExecutionGen hd hdec
        (setBodyReturns (imms := ∅) _ _ ha.value hst hw) ?_ ?_
      · rw [hv]
        exact setBridge state msg.currentTarget (decodeHeader_lt hdh) _ hLv hok.lenLe
          (decodeHeader_packed hlen)
      · rw [← hLv]
        exact returnEquiv_of_encode (uint256ReturnEncoding _)
    · exact (setX_static hF ha hok hst hdh).reEquivStaticHalt hd hdec
        (setBodyStatic _ _ ha.value hst hw)

/-- A non-zero call value: the guard reverts, and so does every non-payable body. -/
theorem nonPayableRefines (hF : Fork.dencun ≤ fork) (hcode : msg.code = stringStoreLiteBytecode)
    (hwv : msg.value ≠ 0) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract msg state substate g
      held := by
  have r := sslX_callvalue_ne hF (state := state) (substate := substate) hcode held hwv
  cases hdisp : dispatchMsg stringStoreLiteContract msg.data with
  | none => exact r.reEquivNoDispatch hdisp
  | some t =>
    have hmem : t ∈ [setTransition, clearCurrentTransition, currentLengthGetter] := by
      rw [← stringStoreLiteTransitions]
      exact dispatchList_some_mem (by rw [← dispatchMsg_eq_dispatchList stringStoreLiteContract]; exact hdisp)
    refine Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hdisp (fun _ => ?_) r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact bodyReverts_nonPayable hwv

end Arms

/-! ## Top level -/

/-- **Runtime refinement of `StringStoreLite.sol`**, at every supported fork, at the meter `Nat`. -/
theorem stringStoreLiteCorrect :
    runtimeRefinementNat stringStoreLiteConfig stringStoreLiteBytecode stringStoreLiteContract :=
  runtimeRefinementNatOn.intro fun _ hF msg state substate g held hcode hsize => by
    have hg : g ≤ msg.gas := held
    by_cases hwv : msg.value = 0
    swap
    · exact nonPayableRefines hF hcode hwv
    by_cases hsz : msg.data.size < 4
    · exact (sslX_short hF hcode hg hwv hsz).reEquivNoDispatch
        (stringStoreLiteDispatch_none_short hsz)
    rw [Nat.not_lt] at hsz
    cases h0 : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4)
    swap
    · exact setRefines hF ⟨hcode, hg, hwv, hsz, hsize, h0⟩
    cases h2 : (stringStoreLiteSelBytes 2 == msg.data.extract 0 4)
    swap
    · exact currentLengthRefines hF hcode hwv hsz hsize h0 h2
    cases h1 : (stringStoreLiteSelBytes 1 == msg.data.extract 0 4)
    swap
    · exact clearCurrentRefines hF hcode hwv hsz hsize h0 h2 h1
    have hnm : ∀ i, i < 3 → (stringStoreLiteSelBytes i == msg.data.extract 0 4) = false := by
      intro i hi
      match i, hi with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
    exact (sslX_nomatch hF hcode hg hwv hsz hsize hnm).reEquivNoDispatch
      (stringStoreLiteDispatch_none_nomatch hnm)

end StringStoreLite
