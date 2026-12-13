import Examples.StringStoreLite.SetWrite

/-!
# StringStoreLite — `set(string)` on the bytecode, whole call

The decoder's rejections (`SetDecode`), and on a decoded argument: the storage write's header
decode (a malformed old header panics), the stale-word clearing, the write of the new value and
the return of its length (`SetClean`, `SetWrite`).  `setFinal` is the state the write leaves, as
`SSTORE`s.
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.StringStoreLite.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The state `set` leaves over an old value of length `O`: the stale words cleared, then the new
    value's packed word, or its data words and header. -/
def setFinal (a : Address) (st : TransactionState) (O L : U256) (pay : ByteArray) :
    TransactionState :=
  if L.toNat < 32 then
    sstoreState (cleanState a st O L) a (U256.toBeBytes 0) (solidityShortBytesWord pay)
  else
    sstoreState (solidityDataWordsForwardFrom a (cleanState a st O L) 0 pay 0 ((L.toNat + 31) / 32))
      a (U256.toBeBytes 0) (L * 2 + 1)

/-- The argument decodes (the Stele decoder's success conditions). -/
structure SetOk (cd : ByteArray) : Prop where
  sz36 : 36 ≤ cd.size
  sign : cd.size < 2 ^ 255
  off : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat
  lenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size
  lenMax : ¬ ABI.solcMaxU64 < (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat
  payload : (setPayload cd).length = (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat

theorem SetOk.lenLe {cd : ByteArray} (h : SetOk cd) : (setLen cd).toNat ≤ ABI.solcMaxU64 := by
  rw [show setLen cd = calldataWord cd (4 + (calldataWord cd 4).toNat) from
    calldataLengthWord_eq_abi cd h.off]
  exact Nat.le_of_not_gt h.lenMax

theorem SetOk.paySize {cd : ByteArray} : (setPay cd).size = (setLen cd).toNat :=
  EthLib.Execution.Evm.Logic.size_bufferRead _ _ _

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {state : TransactionState}
  {substate : Substate}
include hF

/-- Head too short (`size < 36`) or negative (`size ≥ 2^255 + 4`). -/
theorem setX_head (ha : SetArm msg g) (h : msg.data.size < 36 ∨ 2 ^ 255 + 4 ≤ msg.data.size) :
    RDrev fork msg (startFrame msg state substate g) :=
  setX_headFail hF ha (by
    rcases h with h | h
    · exact solcDecodeLenCheckShort_4_32 ha.sz4 h ha.size
    · exact solcDecodeLenCheckHuge_4_32 h ha.size)

/-- The length word is not in the call data (or the call data is `2^255` bytes or more). -/
theorem setX_lenShort (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (h : msg.data.size < 4 + (calldataWord msg.data 4).toNat + 32 ∨ 2 ^ 255 ≤ msg.data.size) :
    RDrev fork msg (startFrame msg state substate g) := by
  refine setX_lengthShort hF ha hsz36 hbig hoff ?_
  by_cases hs : msg.data.size < 2 ^ 255
  · have h' := h.resolve_right (by omega)
    have h31 := calldataStartPlus31_toNat msg.data hoff
    unfold ABI.solcMaxU64 at hoff
    exact slt_lit_zero hs (by rw [h31]; omega) (by rw [h31]; omega)
  · exact calldataStart_slt_zero_of_size_high msg.data hoff ha.size hs

/-- From the dispatcher to the cleanup (pc 1394), on a well-formed old header of length `n`. -/
theorem setTo1394 (ha : SetArm msg g) (hok : SetOk msg.data) {n : Nat}
    (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .ok n) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 1394
      [BitVec.ofNat 256 n, setLen msg.data, 0, 128, 261, 0, 128, 0, setLen msg.data,
        setPtr msg.data, 93, solcSelectorWord msg]
      (setMem msg.data) .empty state C := by
  obtain ⟨_, r1350⟩ := setTo1350 hF (state := state) (substate := substate) ha hok.sz36
    (by have := hok.sign; omega) hok.off
    (calldataStart_slt_one msg.data hok.off hok.lenWord hok.sign)
    (calldataLengthMaxWord_of_abi msg.data hok.off hok.lenMax)
    (calldataPayloadWord_zero_of_payload msg.data ha.size hok.off hok.lenWord hok.lenMax hok.payload)
  obtain ⟨_, r869⟩ := writeTo869 hF (by simp) (setMem_smem msg.data hok.lenLe) hok.lenLe r1350
  exact lenRoutine_ok hF (by simp) (by jump_dest) hd r869

/-- A malformed old header: the write panics. -/
theorem setX_hdrRev (ha : SetArm msg g) (hok : SetOk msg.data)
    (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .revert) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, r1350⟩ := setTo1350 hF (state := state) (substate := substate) ha hok.sz36
    (by have := hok.sign; omega) hok.off
    (calldataStart_slt_one msg.data hok.off hok.lenWord hok.sign)
    (calldataLengthMaxWord_of_abi msg.data hok.off hok.lenMax)
    (calldataPayloadWord_zero_of_payload msg.data ha.size hok.off hok.lenWord hok.lenMax hok.payload)
  obtain ⟨_, r869⟩ := writeTo869 hF (by simp) (setMem_smem msg.data hok.lenLe) hok.lenLe r1350
  exact lenRoutine_rev hF (by simp) hd r869

/-- `set` succeeds: `setFinal`, and the new length returned. -/
theorem setX_ok (ha : SetArm msg g) (hok : SetOk msg.data) (hstatic : msg.isStatic = false)
    {n : Nat} (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .ok n) :
    RDret fork msg (startFrame msg state substate g)
      (setFinal msg.currentTarget state (BitVec.ofNat 256 n) (setLen msg.data) (setPay msg.data))
      (wordBytes (setLen msg.data)) := by
  obtain ⟨_, r1394⟩ := setTo1394 hF (substate := substate) ha hok hd
  have hn := decodeHeader_lt hd
  obtain ⟨_, _, hm, r1405⟩ := cleanRun hF (by simp) hstatic (setMem_smem msg.data hok.lenLe)
    (by rw [ulit_toNat' _ (by omega)]; exact hn) hok.lenLe r1394
  unfold setFinal
  by_cases hs : (setLen msg.data).toNat < 32
  · rw [ite_eq_left hs]
    exact shortWrite hF (by simp) hstatic hm SetOk.paySize hs r1405
  · rw [ite_eq_right hs]
    exact longWrite hF (by simp) hstatic hm SetOk.paySize hs hok.lenLe r1405

/-- `set` in static mode halts at its first `SSTORE`. -/
theorem setX_static (ha : SetArm msg g) (hok : SetOk msg.data) (hstatic : msg.isStatic = true)
    {n : Nat} (hd : solidityDecodeBytesLengthHeader (hdr0 state msg) = .ok n) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, r1394⟩ := setTo1394 hF (substate := substate) ha hok hd
  have hn := decodeHeader_lt hd
  rcases cleanRunStatic hF (by simp) hstatic (setMem_smem msg.data hok.lenLe)
    (by rw [ulit_toNat' _ (by omega)]; exact hn) hok.lenLe r1394 with hs | ⟨_, _, hm, r1405⟩
  · exact hs
  by_cases hs : (setLen msg.data).toNat < 32
  · exact shortWriteStatic hF (by simp) hstatic hm SetOk.paySize hs r1405
  · exact longWriteStatic hF (by simp) hstatic hm SetOk.paySize hs hok.lenLe r1405

end Runs

end StringStoreLite
