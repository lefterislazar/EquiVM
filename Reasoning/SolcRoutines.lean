import Reasoning.PackedStorage
import Reasoning.Solc
import Reasoning.HeapMemory
import Reasoning.WordArithmetic

/-!
# Solc routines

Reusable compiler routines for external entries, mapping and packed getters, checked arithmetic,
and construction and forwarding of revert data. Every routine is parameterized by bytecode and
consumes explicit instruction-decode facts.
-/

set_option autoImplicit false
set_option maxRecDepth 2000000

namespace Reasoning.Reach

open ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory
open EthLib.Execution.Evm.Logic (Holds holds_memoryWrite size_bufferRead)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

@[reducible] def solcZeroSlotMappingGetterWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 0
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 32
  ∧ opAt fork code p5 = some (.dup 1)
  ∧ opAt fork code p6 = some (.swap 0)
  ∧ opAt fork code p7 = some .mstore
  ∧ opAt fork code p8 = some (.swap 0)
  ∧ opAt fork code p9 = some (.dup 1)
  ∧ opAt fork code p10 = some .mstore
  ∧ opAt fork code p11 = some (.push 1)
  ∧ pushData code p11 1 = 64
  ∧ opAt fork code p13 = some (.swap 0)
  ∧ opAt fork code p14 = some .keccak256
  ∧ opAt fork code p15 = some .sload
  ∧ opAt fork code p16 = some (.dup 1)
  ∧ opAt fork code p17 = some .jump

theorem RD.solcZeroSlotMappingGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {key ret : U256} {R : List U256}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcZeroSlotMappingGetterWf fork code pc)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (solcSlotWord σ ee (solcMappingSlot 0 key) :: ret :: R)
      (solcMappingHashMem 0 key) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, hd6, hd7, hd8, hd9, hd10, hd11, ha11, hd13,
    hd14, hd15, hd16, hd17⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 0 hd1 ha1 (by rd_ov)
  have rd5 := rd3.push1 32 hd3 ha3 (by rd_ov)
  have rd6 := rd5.dup2 hd5 (by rd_ov)
  have rd7 := rd6.swap1 hd6
  have rd8 := rd7.mstoreW hd7
  have rd9 := rd8.swap1 hd8
  have rd10 := rd9.dup2 hd9 (by rd_ov)
  have rd11 := rd10.mstoreW hd10
  have rd13 := rd11.push1 64 hd11 ha11 (by rd_ov)
  have rd14 := rd13.swap1 hd13
  have rd15 := rd14.keccakHolds hd14 (solcMappingHashMem_holds0_64 0 key) (by simp) rfl
  obtain ⟨_, _, rd16⟩ := rd15.sload hd15 (by rd_ov)
  have rd17 := rd16.dup2 hd16 (by rd_ov)
  exact ⟨_, rd17.jump hd17 hret⟩

@[reducible] def solcNoArgsExternalEntryWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (ret routine : U256) : Prop :=
  let p1 := pc + 1
  let p4 := p1 + 3
  let p7 := p4 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 2)
  ∧ pushData code p1 2 = ret
  ∧ opAt fork code p4 = some (.push 2)
  ∧ pushData code p4 2 = routine
  ∧ opAt fork code p7 = some .jump

theorem RD.solcNoArgsExternalEntry {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {ret routine sel : U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc [sel] mem rdata acc C)
    (hwf : solcNoArgsExternalEntryWf fork code pc ret routine)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true) :
    ∃ C', RD fork code ee g s0 routine.toNat [ret, sel] mem rdata acc C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd4, ha4, hd7⟩
  have rd1 := h.jumpdest hd0
  have rd4 := rd1.push2 ret hd1 ha1 (by rd_ov)
  have rd7 := rd4.push2 routine hd4 ha4 (by rd_ov)
  exact ⟨_, rd7.jump hd7 hroutine⟩

@[reducible] def solcWordSlotGetterSwapJumpWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p5 := p4 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.swap 0)
  ∧ opAt fork code p5 = some .jump

theorem RD.solcWordSlotGetterSwapJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot ret : U256} {R : List U256}
    {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcWordSlotGetterSwapJumpWf fork code pc slot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat (solcSlotWord σ ee slot :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd2, hd3, hd4⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4⟩ := rd3.sload hd2 (by rd_ov)
  have rd5 := rd4.swap1 hd3
  exact ⟨_, rd5.jump hd4 hret⟩

/-- Legacy solc callvalue-nonzero revert for `PUSH1 0; DUP1; REVERT` stubs. -/
theorem solcGuardCallvalueNonzeroRevertLegacy {σ : TransactionState} {A : Substate}
    {I : Message fork} {g : Nat} {code : ByteArray} {ctgt : U256} {wC : Fin 33} {C0 : Nat}
    (h : RD fork code I g (startFrame I σ A g) 8 [isZero I.value, I.value] solcFreePtrMem
          ByteArray.empty σ C0)
    (hwv : I.value ≠ 0) (hwC : wC.val ≠ 0)
    (hpushC : opAt fork code 8 = some (.push wC)) (hargC : pushData code 8 wC = ctgt)
    (hjumpi : opAt fork code (8 + (1 + wC.val)) = some .jumpi)
    (hr0 : opAt fork code (8 + (1 + wC.val) + 1) = some (.push 1))
    (hr0a : pushData code (8 + (1 + wC.val) + 1) 1 = 0)
    (hr1 : opAt fork code (8 + (1 + wC.val) + 1 + 2) = some (.dup 0))
    (hr2 : opAt fork code (8 + (1 + wC.val) + 1 + 2 + 1) = some .revert) :
    RDrev fork I (startFrame I σ A g) :=
  (h.pushConst ctgt hpushC hwC hargC (by rd_ov)
    |>.jumpiNT hjumpi (isZero_eq_zero_of_ne hwv)).solcPush1Dup1Revert0 hr0 hr0a hr1 hr2
    (by rd_ov)

/-- Legacy solc short-calldata revert for `PUSH1 0; DUP1; REVERT` stubs. -/
theorem solcCalldataShortRevertLegacy {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {code : ByteArray} {bodyPc : Nat} {rtgt : U256} {wR : Fin 33} {C0 : Nat}
    (h : RD fork code I g (startFrame I σ A g) bodyPc [] solcFreePtrMem ByteArray.empty σ C0)
    (hsz : I.data.size < 4)
    (hd_p4 : opAt fork code bodyPc = some (.push 1)) (ha_p4 : pushData code bodyPc 1 = 4)
    (hd_cds : opAt fork code (bodyPc + 2) = some .calldatasize)
    (hd_lt : opAt fork code (bodyPc + 2 + 1) = some .lt)
    (hwR : wR.val ≠ 0)
    (hd_pR : opAt fork code (bodyPc + 2 + 1 + 1) = some (.push wR))
    (ha_pR : pushData code (bodyPc + 2 + 1 + 1) wR = rtgt)
    (hd_ji : opAt fork code (bodyPc + 2 + 1 + 1 + (1 + wR.val)) = some .jumpi)
    (hd_jd : opAt fork code rtgt.toNat = some .jumpdest)
    (hjd : isValidJumpDest (validJumpDestinations code) rtgt.toNat = true)
    (hr0 : opAt fork code (rtgt.toNat + 1) = some (.push 1))
    (hr0a : pushData code (rtgt.toNat + 1) 1 = 0)
    (hr1 : opAt fork code (rtgt.toNat + 1 + 2) = some (.dup 0))
    (hr2 : opAt fork code (rtgt.toNat + 1 + 2 + 1) = some .revert) :
    RDrev fork I (startFrame I σ A g) :=
  (h.push1 4 hd_p4 ha_p4 (by rd_ov)
    |>.calldatasize hd_cds (by rd_ov)
    |>.lt hd_lt
    |>.pushConst rtgt hd_pR hwR ha_pR (by rd_ov)
    |>.jumpiT hd_ji (lt_four_ne_zero_of_lt hsz) hjd
    |>.jumpdest hd_jd).solcPush1Dup1Revert0 hr0 hr0a hr1 hr2 (by rd_ov)

/-- Non-payable callvalue guard, `callvalue == 0` branch: peel
    `JUMPDEST; CALLVALUE; DUP1; ISZERO; PUSH2 gt; JUMPI; …; JUMPDEST gt; POP`, reaching `gt + 2`
    with the selector word still on the stack.
    LIBRARY CANDIDATE: `Reasoning.Solc` — per-function analogue of `solcGuardCallvalueZero`. -/
theorem solcFunctionGuardPeelOk {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {entry : Nat} {gt sel : U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 entry [sel] mem rdata acc C)
    (hcv : ee.value = 0)
    (hd0 : opAt fork code entry = some .jumpdest)
    (hd1 : opAt fork code (entry + 1) = some .callvalue)
    (hd2 : opAt fork code (entry + 1 + 1) = some (.dup 0))
    (hd3 : opAt fork code (entry + 1 + 1 + 1) = some .iszero)
    (hd4 : opAt fork code (entry + 1 + 1 + 1 + 1) = some (.push 2))
    (ha4 : pushData code (entry + 1 + 1 + 1 + 1) 2 = gt)
    (hd7 : opAt fork code (entry + 1 + 1 + 1 + 1 + 3) = some .jumpi)
    (hgtjd : isValidJumpDest (validJumpDestinations code) gt.toNat = true)
    (hdgt : opAt fork code gt.toNat = some .jumpdest)
    (hdpop : opAt fork code (gt.toNat + 1) = some .pop) :
    ∃ C', RD fork code ee g s0 (gt.toNat + 1 + 1) [sel] mem rdata acc C' := by
  have hcond : isZero ee.value ≠ 0 := by rw [hcv, isZero_zero]; decide
  exact ⟨_, h.jumpdest hd0
    |>.callvalue hd1 (by rd_ov)
    |>.dup1 hd2 (by rd_ov)
    |>.iszero hd3
    |>.push2 gt hd4 ha4 (by rd_ov)
    |>.jumpiT hd7 hcond hgtjd
    |>.jumpdest hdgt
    |>.pop hdpop⟩

/-- Non-payable callvalue guard, `callvalue != 0` branch: the `JUMPI` is not taken and control falls
    into the `PUSH1 0; DUP1; REVERT` stub.
    LIBRARY CANDIDATE: `Reasoning.Solc` — per-function analogue of `solcGuardCallvalueNonzeroRevert`. -/
theorem solcFunctionGuardPeelRev {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {entry : Nat} {gt sel : U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 entry [sel] mem rdata acc C)
    (hcv : ee.value ≠ 0)
    (hd0 : opAt fork code entry = some .jumpdest)
    (hd1 : opAt fork code (entry + 1) = some .callvalue)
    (hd2 : opAt fork code (entry + 1 + 1) = some (.dup 0))
    (hd3 : opAt fork code (entry + 1 + 1 + 1) = some .iszero)
    (hd4 : opAt fork code (entry + 1 + 1 + 1 + 1) = some (.push 2))
    (ha4 : pushData code (entry + 1 + 1 + 1 + 1) 2 = gt)
    (hd7 : opAt fork code (entry + 1 + 1 + 1 + 1 + 3) = some .jumpi)
    (hd8 : opAt fork code (entry + 1 + 1 + 1 + 1 + 3 + 1) = some (.push 1))
    (ha8 : pushData code (entry + 1 + 1 + 1 + 1 + 3 + 1) 1 = 0)
    (hd10 : opAt fork code (entry + 1 + 1 + 1 + 1 + 3 + 1 + 2) = some (.dup 0))
    (hd11 : opAt fork code (entry + 1 + 1 + 1 + 1 + 3 + 1 + 2 + 1) = some .revert) :
    RDrev fork ee s0 := by
  have hcond : isZero ee.value = 0 := isZero_eq_zero_of_ne hcv
  exact (h.jumpdest hd0
    |>.callvalue hd1 (by rd_ov)
    |>.dup1 hd2 (by rd_ov)
    |>.iszero hd3
    |>.push2 gt hd4 ha4 (by rd_ov)
    |>.jumpiNT hd7 hcond).solcPush1Dup1Revert0 hd8 ha8 hd10 hd11 (by rd_ov)

/-- Combined nested-mapping getter (chains the library inner-hash / outer-hash / load-and-jump).
    LIBRARY CANDIDATE: `Reasoning.Solc` — the nested analogue of `RD.solcSingleMappingGetter`. -/
theorem solcNestedMappingGetter {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {C : Nat} {pc : Nat} {baseSlot owner spender ret : U256} {R : List U256}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (spender :: owner :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcNestedMappingGetterWf fork code pc baseSlot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (solcSlotWord σ ee (solcMappingSlot (solcMappingSlot baseSlot owner) spender) :: ret :: R)
      (solcNestedMappingHashMem baseSlot owner spender) rdata σ C' := by
  obtain ⟨_, hinner⟩ := RD.solcNestedMappingInnerHash h hwf hov
  obtain ⟨_, houter⟩ := RD.solcNestedMappingOuterHash hinner hwf hov
  exact RD.solcNestedMappingLoadAndJump houter hwf hret (by omega)

@[reducible] def solcPackedUintSlotGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot mask : U256) (n : Fin 33) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let pMaskOut := p4 + (1 + n.val)
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ n.val ≠ 0
  ∧ opAt fork code p4 = some (.push n)
  ∧ pushData code p4 n = mask
  ∧ opAt fork code pMaskOut = some .and
  ∧ opAt fork code (pMaskOut + 1) = some (.dup 1)
  ∧ opAt fork code (pMaskOut + 1 + 1) = some .jump

theorem solcPackedUintSlotGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot mask ret : U256} {n : Fin 33}
    {R : List U256} {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcPackedUintSlotGetterWf fork code pc slot mask n)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (bitwiseAnd (solcSlotWord σ ee slot) mask :: ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hn, hd4, ha4, hdMaskOut, hdAndOut, hdJump⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4⟩ := rd3.sload hd3 (by rd_ov)
  have rdMask := rd4.pushConst mask hd4 hn ha4 (by rd_ov)
  have rdAndOut := rdMask.and hdMaskOut
  have rdJump := rdAndOut.dup2 hdAndOut (by rd_ov)
  have rdRet := rdJump.jump hdJump hret
  rw [u256_land_comm] at rdRet
  exact ⟨_, rdRet⟩

@[reducible] def solcReturnMaskedFromMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (mask : U256) (n : Fin 33) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p5 := p4 + 1
  let pMaskOut := p5 + (1 + n.val)
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 64
  ∧ opAt fork code p3 = some (.dup 0)
  ∧ opAt fork code p4 = some .mload
  ∧ n.val ≠ 0
  ∧ opAt fork code p5 = some (.push n)
  ∧ pushData code p5 n = mask
  ∧ opAt fork code pMaskOut = some (.swap 0)
  ∧ opAt fork code (pMaskOut + 1) = some (.swap 2)
  ∧ opAt fork code (pMaskOut + 1 + 1) = some .and
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1) = some (.dup 2)
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1) = some .mstore
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1) = some .mload
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.dup 1)
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .sub
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1)
  ∧ pushData code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some (.swap 0)
  ∧ opAt fork code (pMaskOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) =
      some .return

theorem solcReturnMaskedFromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret mask : U256} {n : Fin 33}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: ret :: R) mem rdata acc C)
    (hwf : solcReturnMaskedFromMemWf fork code pc mask n)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 9 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes (bitwiseAnd val mask)) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, hn, hd5, ha5, hdMaskOut, hdSwap3, hdAnd, hdDup3,
    hdMstore, hdMload, hdSwap1, hdDup2, hdSwap1b, hdSub, hdPush32, haPush32, hdAdd, hdSwap1c,
    hdRet⟩
  exact h
      |>.jumpdest hd0
      |>.push1 64 hd1 ha1 (by rd_ov)
      |>.dup1 hd3 (by rd_ov)
      |>.mloadHolds hd4 hfp
      |>.pushConst mask hd5 hn ha5 (by rd_ov)
      |>.swap1 hdMaskOut
      |>.swap3 hdSwap3
      |>.and hdAnd
      |>.dup3 hdDup3 (by rd_ov)
      |>.mstoreW hdMstore
      |>.mloadHolds hdMload (solcLogFreePtr hmod hfp _)
      |>.swap1 hdSwap1
      |>.dup2 hdDup2 (by rd_ov)
      |>.swap1 hdSwap1b
      |>.sub hdSub
      |>.push1 32 hdPush32 haPush32 (by rd_ov)
      |>.add hdAdd
      |>.swap1 hdSwap1c
      |>.retHolds hdRet (by ret_holds) (by rw [size_wordBytes]; decide)

/-- `x &&& mask &&& mask = x &&& mask`. -/
theorem bitwiseAnd_mask_idem (x mask : U256) :
    bitwiseAnd (bitwiseAnd x mask) mask = bitwiseAnd x mask := by
  simp [bitwiseAnd, BitVec.and_assoc]

theorem solcPackedUintGetterExternal {code : ByteArray} {σ : TransactionState} {A : Substate}
    {I : Message fork} {g : Nat} {sel slot returnPc routine mask : U256} {entry : Nat}
    {n : Fin 33}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcPackedUintSlotGetterWf fork code routine.toNat slot mask n)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnMaskedFromMemWf fork code returnPc.toNat mask n) :
    RDret fork I (startFrame I σ A g) σ (wordBytes (bitwiseAnd (solcSlotWord σ I slot) mask)) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := solcPackedUintSlotGetter (R := [sel]) rdRoutine hgetter hret
    (by simp)
  have hrd := solcReturnMaskedFromMem rdReturn hreturn solcFreePtrMem_mod
    solcFreePtrMem_holds64 (by simp)
  rwa [bitwiseAnd_mask_idem] at hrd

@[reducible] def solcPackedUintOffsetSlotGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot shiftBits bits : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p6 := p4 + 2
  let p8 := p6 + 2
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p15 := p13 + 2
  let p17 := p15 + 2
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p21 := p20 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = 1
  ∧ opAt fork code p6 = some (.push 1)
  ∧ pushData code p6 1 = shiftBits
  ∧ opAt fork code p8 = some .shl
  ∧ opAt fork code p9 = some (.swap 0)
  ∧ opAt fork code p10 = some .div
  ∧ opAt fork code p11 = some (.push 1)
  ∧ pushData code p11 1 = 1
  ∧ opAt fork code p13 = some (.push 1)
  ∧ pushData code p13 1 = 1
  ∧ opAt fork code p15 = some (.push 1)
  ∧ pushData code p15 1 = bits
  ∧ opAt fork code p17 = some .shl
  ∧ opAt fork code p18 = some .sub
  ∧ opAt fork code p19 = some .and
  ∧ opAt fork code p20 = some (.dup 1)
  ∧ opAt fork code p21 = some .jump

/-- The mask `(1 << bits) - 1` solc computes with `PUSH1 1; PUSH1 1; PUSH1 bits; SHL; SUB`. -/
abbrev solcBitsMask (bits : U256) : U256 := bitwiseShl bits 1 - 1

set_option maxHeartbeats 1000000 in
theorem solcPackedUintOffsetSlotGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot shiftBits bits ret : U256}
    {R : List U256} {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcPackedUintOffsetSlotGetterWf fork code pc slot shiftBits bits)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (bitwiseAnd (div (solcSlotWord σ ee slot) (bitwiseShl shiftBits 1)) (solcBitsMask bits) ::
        ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, ha4, hd6, ha6, hd8, hd9, hd10, hd11, ha11, hd13,
    ha13, hd15, ha15, hd17, hd18, hd19, hd20, hd21⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4⟩ := rd3.sload hd3 (by rd_ov)
  have rd20 := rd4
    |>.push1 1 hd4 ha4 (by rd_ov)
    |>.push1 shiftBits hd6 ha6 (by rd_ov)
    |>.shl hd8
    |>.swap1 hd9
    |>.div hd10
    |>.push1 1 hd11 ha11 (by rd_ov)
    |>.push1 1 hd13 ha13 (by rd_ov)
    |>.push1 bits hd15 ha15 (by rd_ov)
    |>.shl hd17
    |>.sub hd18
    |>.and hd19
  have rdRet := (rd20.dup2 hd20 (by rd_ov)).jump hd21 hret
  rw [u256_land_comm] at rdRet
  exact ⟨_, rdRet⟩

@[reducible] def solcReturnComputedMaskFromMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (bits : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p7 := p5 + 2
  let p9 := p7 + 2
  let p11 := p9 + 2
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p25 := p23 + 2
  let p26 := p25 + 1
  let p27 := p26 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 64
  ∧ opAt fork code p3 = some (.dup 0)
  ∧ opAt fork code p4 = some .mload
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 1
  ∧ opAt fork code p7 = some (.push 1)
  ∧ pushData code p7 1 = 1
  ∧ opAt fork code p9 = some (.push 1)
  ∧ pushData code p9 1 = bits
  ∧ opAt fork code p11 = some .shl
  ∧ opAt fork code p12 = some .sub
  ∧ opAt fork code p13 = some (.swap 0)
  ∧ opAt fork code p14 = some (.swap 2)
  ∧ opAt fork code p15 = some .and
  ∧ opAt fork code p16 = some (.dup 2)
  ∧ opAt fork code p17 = some .mstore
  ∧ opAt fork code p18 = some .mload
  ∧ opAt fork code p19 = some (.swap 0)
  ∧ opAt fork code p20 = some (.dup 1)
  ∧ opAt fork code p21 = some (.swap 0)
  ∧ opAt fork code p22 = some .sub
  ∧ opAt fork code p23 = some (.push 1)
  ∧ pushData code p23 1 = 32
  ∧ opAt fork code p25 = some .add
  ∧ opAt fork code p26 = some (.swap 0)
  ∧ opAt fork code p27 = some .return

set_option maxHeartbeats 1000000 in
theorem solcReturnComputedMaskFromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret bits : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: ret :: R) mem rdata acc C)
    (hwf : solcReturnComputedMaskFromMemWf fork code pc bits)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 9 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes (bitwiseAnd val (solcBitsMask bits))) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, hd5, ha5, hd7, ha7, hd9, ha9, hd11, hd12, hd13,
    hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23, ha23, hd25, hd26, hd27⟩
  exact h
      |>.jumpdest hd0
      |>.push1 64 hd1 ha1 (by rd_ov)
      |>.dup1 hd3 (by rd_ov)
      |>.mloadHolds hd4 hfp
      |>.push1 1 hd5 ha5 (by rd_ov)
      |>.push1 1 hd7 ha7 (by rd_ov)
      |>.push1 bits hd9 ha9 (by rd_ov)
      |>.shl hd11
      |>.sub hd12
      |>.swap1 hd13
      |>.swap3 hd14
      |>.and hd15
      |>.dup3 hd16 (by rd_ov)
      |>.mstoreW hd17
      |>.mloadHolds hd18 (solcLogFreePtr hmod hfp _)
      |>.swap1 hd19
      |>.dup2 hd20 (by rd_ov)
      |>.swap1 hd21
      |>.sub hd22
      |>.push1 32 hd23 ha23 (by rd_ov)
      |>.add hd25
      |>.swap1 hd26
      |>.retHolds hd27 (by ret_holds) (by rw [size_wordBytes]; decide)

theorem solcPackedUintOffsetGetterExternal {code : ByteArray} {σ : TransactionState}
    {A : Substate} {I : Message fork} {g : Nat} {sel slot returnPc routine shiftBits bits : U256}
    {entry : Nat}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcPackedUintOffsetSlotGetterWf fork code routine.toNat slot shiftBits bits)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnComputedMaskFromMemWf fork code returnPc.toNat bits) :
    RDret fork I (startFrame I σ A g) σ
      (wordBytes (bitwiseAnd (div (solcSlotWord σ I slot) (bitwiseShl shiftBits 1))
        (solcBitsMask bits))) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := solcPackedUintOffsetSlotGetter (R := [sel]) rdRoutine hgetter hret
    (by simp)
  have hrd := solcReturnComputedMaskFromMem rdReturn hreturn solcFreePtrMem_mod
    solcFreePtrMem_holds64 (by simp)
  rwa [bitwiseAnd_mask_idem] at hrd

@[reducible] def solcZeroSlotSingleMappingGetterWf (fork : Fork) (code : ByteArray) (pc : Nat) :
    Prop :=
  solcZeroSlotMappingGetterWf fork code pc

theorem solcZeroSlotSingleMappingGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {key ret : U256} {R : List U256}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcZeroSlotSingleMappingGetterWf fork code pc)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (solcSlotWord σ ee (solcMappingSlot 0 key) :: ret :: R)
      (solcMappingHashMem 0 key) rdata σ C' :=
  RD.solcZeroSlotMappingGetter h hwf hret hov

/-- The pc of the one-word decoder block, right after the entry's length check and its
    `PUSH1 0; DUP1; REVERT` stub. -/
@[reducible] def solcOneAddressExternalDecodedPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p4 := p1 + 3
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p11 := p9 + 2
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p17 := p14 + 3
  let p18 := p17 + 1
  let p20 := p18 + 2
  let p21 := p20 + 1
  p21 + 1

/-- The jump target pushed by the length check is read from the code; it must be the pc of the
    decoder block (stated on `toNat`, so no bound on the pc is needed). -/
@[reducible] def solcOneAddressExternalEntryWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (ret routine : U256) : Prop :=
  let p1 := pc + 1
  let p4 := p1 + 3
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p11 := p9 + 2
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p17 := p14 + 3
  let p18 := p17 + 1
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p22 := solcOneAddressExternalDecodedPc pc
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p25 := p24 + 1
  let p27 := p25 + 2
  let p29 := p27 + 2
  let p31 := p29 + 2
  let p32 := p31 + 1
  let p33 := p32 + 1
  let p34 := p33 + 1
  let p37 := p34 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 2)
  ∧ pushData code p1 2 = ret
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = 4
  ∧ opAt fork code p6 = some (.dup 0)
  ∧ opAt fork code p7 = some .calldatasize
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.push 1)
  ∧ pushData code p9 1 = 32
  ∧ opAt fork code p11 = some (.dup 1)
  ∧ opAt fork code p12 = some .lt
  ∧ opAt fork code p13 = some .iszero
  ∧ opAt fork code p14 = some (.push 2)
  ∧ (pushData code p14 2).toNat = p22
  ∧ opAt fork code p17 = some .jumpi
  ∧ opAt fork code p18 = some (.push 1)
  ∧ pushData code p18 1 = 0
  ∧ opAt fork code p20 = some (.dup 0)
  ∧ opAt fork code p21 = some .revert
  ∧ opAt fork code p22 = some .jumpdest
  ∧ opAt fork code p23 = some .pop
  ∧ opAt fork code p24 = some .calldataload
  ∧ opAt fork code p25 = some (.push 1)
  ∧ pushData code p25 1 = 1
  ∧ opAt fork code p27 = some (.push 1)
  ∧ pushData code p27 1 = 1
  ∧ opAt fork code p29 = some (.push 1)
  ∧ pushData code p29 1 = 160
  ∧ opAt fork code p31 = some .shl
  ∧ opAt fork code p32 = some .sub
  ∧ opAt fork code p33 = some .and
  ∧ opAt fork code p34 = some (.push 2)
  ∧ pushData code p34 2 = routine
  ∧ opAt fork code p37 = some .jump

set_option maxHeartbeats 1000000 in
theorem solcOneAddressExternalLenOk {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {sel : U256} {code : ByteArray} {entry : Nat} {ret routine : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hwf : solcOneAddressExternalEntryWf fork code entry ret routine)
    (hdecoded : isValidJumpDest (validJumpDestinations code)
      (solcOneAddressExternalDecodedPc entry) = true)
    (hsz36 : 36 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256) :
    ∃ C, RD fork code I g (startFrame I σ A g) (solcOneAddressExternalDecodedPc entry)
      ((BitVec.ofNat 256 I.data.size - 4) :: 4 :: ret :: [sel]) solcFreePtrMem
      ByteArray.empty σ C := by
  rcases hwf with ⟨hd0, hd1, ha1, hd4, ha4, hd6, hd7, hd8, hd9, ha9, hd11, hd12, hd13, hd14,
    ha14, hd17, -⟩
  rw [← ha14] at hdecoded ⊢
  exact RD.solcOneAddressExternalLenOk hreach hd0 hd1 ha1 hd4 ha4 hd6 hd7 hd8 hd9 ha9 hd11 hd12
    hd13 hd14 rfl hd17 hdecoded hsz36 hsize

set_option maxHeartbeats 1000000 in
theorem solcOneAddressExternalMaskAndJumpMasked {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {entry : Nat} {ret routine de : U256}
    {R : List U256} {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 (solcOneAddressExternalDecodedPc entry)
      (de :: 4 :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcOneAddressExternalEntryWf fork code entry ret routine)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat
      (bitwiseAnd solcAddrMask (calldataWord ee.data 4) :: ret :: R) solcFreePtrMem rdata σ C' := by
  rcases hwf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd22, hd23, hd24,
    hd25, ha25, hd27, ha27, hd29, ha29, hd31, hd32, hd33, hd34, ha34, hd37⟩
  exact RD.solcOneAddressExternalMaskAndJumpMasked h hd22 hd23 hd24 hd25 ha25 hd27 ha27 hd29
    ha29 hd31 hd32 hd33 hd34 ha34 hd37 hroutine hov

/-- `calldatasize - 4 < 32` when `4 ≤ calldatasize < 36`. -/
theorem lt_32_of_short {n : Nat} (hsz4 : 4 ≤ n) (hsize : n < 2 ^ 256) (hshort : n < 36) :
    lessThan (BitVec.ofNat 256 n - 4) 32 = 1 := by
  apply ult_one
  rw [usub_ofNat_word_toNat (c := (4 : U256)) (by simpa using hsz4) hsize]
  simp only [show (4 : U256).toNat = 4 from rfl, show (32 : U256).toNat = 32 from rfl]
  omega

set_option maxHeartbeats 1000000 in
theorem solcOneAddressExternalShort {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {sel ret routine : U256} {entry : Nat} {code : ByteArray}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hwf : solcOneAddressExternalEntryWf fork code entry ret routine)
    (hsz4 : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hshort : I.data.size < 36) :
    RDrev fork I (startFrame I σ A g) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd4, ha4, hd6, hd7, hd8, hd9, ha9, hd11, hd12, hd13, hd14,
    -, hd17, hd18, ha18, hd20, hd21, -⟩
  exact RD.solcExternalStaticArgsShortReverts hreach hd0 hd1 ha1 hd4 ha4 hd6 hd7 hd8 hd9 ha9
    hd11 hd12 hd13 hd14 rfl hd17 hd18 ha18 hd20 hd21 (lt_32_of_short hsz4 hsize hshort)

theorem solcAddressConstGetterExternal {code : ByteArray} {σ : TransactionState}
    {A : Substate} {I : Message fork} {g : Nat} {sel returnPc routine val : U256} {entry : Nat}
    {n : Fin 33}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcConstGetterWf fork code routine.toNat val n)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnAddressFromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ (wordBytes (bitwiseAnd val solcAddrMask)) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := RD.solcConstGetter (R := [sel]) rdRoutine hgetter hret (by simp)
  exact RD.solcReturnAddressFromMem rdReturn hreturn solcFreePtrMem_mod solcFreePtrMem_holds64
    (by simp)

@[reducible] def solcOneUintExternalDecodedPc (pc : Nat) : Nat :=
  solcOneAddressExternalDecodedPc pc

@[reducible] def solcOneUintExternalEntryWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (ret routine : U256) : Prop :=
  let p1 := pc + 1
  let p4 := p1 + 3
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p11 := p9 + 2
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p17 := p14 + 3
  let p18 := p17 + 1
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p22 := solcOneUintExternalDecodedPc pc
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p25 := p24 + 1
  let p28 := p25 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 2)
  ∧ pushData code p1 2 = ret
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = 4
  ∧ opAt fork code p6 = some (.dup 0)
  ∧ opAt fork code p7 = some .calldatasize
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.push 1)
  ∧ pushData code p9 1 = 32
  ∧ opAt fork code p11 = some (.dup 1)
  ∧ opAt fork code p12 = some .lt
  ∧ opAt fork code p13 = some .iszero
  ∧ opAt fork code p14 = some (.push 2)
  ∧ (pushData code p14 2).toNat = p22
  ∧ opAt fork code p17 = some .jumpi
  ∧ opAt fork code p18 = some (.push 1)
  ∧ pushData code p18 1 = 0
  ∧ opAt fork code p20 = some (.dup 0)
  ∧ opAt fork code p21 = some .revert
  ∧ opAt fork code p22 = some .jumpdest
  ∧ opAt fork code p23 = some .pop
  ∧ opAt fork code p24 = some .calldataload
  ∧ opAt fork code p25 = some (.push 2)
  ∧ pushData code p25 2 = routine
  ∧ opAt fork code p28 = some .jump

set_option maxHeartbeats 1000000 in
theorem solcOneUintExternalLenOk {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {sel : U256} {code : ByteArray} {entry : Nat} {ret routine : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hwf : solcOneUintExternalEntryWf fork code entry ret routine)
    (hdecoded : isValidJumpDest (validJumpDestinations code)
      (solcOneUintExternalDecodedPc entry) = true)
    (hsz36 : 36 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256) :
    ∃ C, RD fork code I g (startFrame I σ A g) (solcOneUintExternalDecodedPc entry)
      ((BitVec.ofNat 256 I.data.size - 4) :: 4 :: ret :: [sel]) solcFreePtrMem
      ByteArray.empty σ C := by
  rcases hwf with ⟨hd0, hd1, ha1, hd4, ha4, hd6, hd7, hd8, hd9, ha9, hd11, hd12, hd13, hd14,
    ha14, hd17, -⟩
  rw [← ha14] at hdecoded ⊢
  exact RD.solcOneAddressExternalLenOk hreach hd0 hd1 ha1 hd4 ha4 hd6 hd7 hd8 hd9 ha9 hd11 hd12
    hd13 hd14 rfl hd17 hdecoded hsz36 hsize

set_option maxHeartbeats 1000000 in
theorem solcOneUintExternalLoadAndJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {entry : Nat} {ret routine de : U256}
    {R : List U256} {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 (solcOneUintExternalDecodedPc entry)
      (de :: 4 :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcOneUintExternalEntryWf fork code entry ret routine)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 4 :: ret :: R) solcFreePtrMem
      rdata σ C' := by
  rcases hwf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd22, hd23, hd24,
    hd25, ha25, hd28⟩
  have rd := h.jumpdest hd22 |>.pop hd23 |>.calldataload hd24
    |>.push2 routine hd25 ha25 (by rd_ov) |>.jump hd28 hroutine
  exact ⟨_, by simpa [calldataWord, show (4 : U256).toNat = 4 from rfl] using rd⟩

set_option maxHeartbeats 1000000 in
theorem solcOneUintExternalShort {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {sel ret routine : U256} {entry : Nat} {code : ByteArray}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hwf : solcOneUintExternalEntryWf fork code entry ret routine)
    (hsz4 : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hshort : I.data.size < 36) :
    RDrev fork I (startFrame I σ A g) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd4, ha4, hd6, hd7, hd8, hd9, ha9, hd11, hd12, hd13, hd14,
    -, hd17, hd18, ha18, hd20, hd21, -⟩
  exact RD.solcExternalStaticArgsShortReverts hreach hd0 hd1 ha1 hd4 ha4 hd6 hd7 hd8 hd9 ha9
    hd11 hd12 hd13 hd14 rfl hd17 hd18 ha18 hd20 hd21 (lt_32_of_short hsz4 hsize hshort)

@[reducible] def solcCheckedAddEmptyRevertWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (okPc : U256) : Prop :=
  solcCheckedAddSuccessWf fork code pc okPc
  ∧ opAt fork code (solcCheckedArithmeticRevertPc pc) = some (.push 1)
  ∧ pushData code (solcCheckedArithmeticRevertPc pc) 1 = 0
  ∧ opAt fork code (solcCheckedArithmeticRevertPc pc + 2) = some (.dup 0)
  ∧ opAt fork code (solcCheckedArithmeticRevertPc pc + 2 + 1) = some .revert

/-- An overflowing `a + b` makes solc's `LT(a + b, a)` guard `1`. -/
theorem lt_add_self_of_overflow {a b : U256} (hover : 2 ^ 256 ≤ a.toNat + b.toNat) :
    lessThan (a + b) a = 1 := by
  have ha : a.toNat < 2 ^ 256 := a.isLt
  have hb : b.toNat < 2 ^ 256 := b.isLt
  have hmod : (a.toNat + b.toNat) % 2 ^ 256 = a.toNat + b.toNat - 2 ^ 256 := by
    rw [Nat.mod_eq_sub_mod hover]
    exact Nat.mod_eq_of_lt (by omega)
  apply ult_one
  rw [BitVec.toNat_add, hmod]
  omega

/-- An underflowing `a - b` makes solc's `GT(a - b, a)` guard `1`. -/
theorem gt_sub_self_of_underflow {a b : U256} (hlt : a.toNat < b.toNat) :
    greaterThan (a - b) a = 1 := by
  have hsubNat : (a - b).toNat = 2 ^ 256 + a.toNat - b.toNat := usub_toNat_underflow hlt
  apply ugt_one
  rw [hsubNat]
  have hb : b.toNat < 2 ^ 256 := b.isLt
  omega

set_option maxHeartbeats 1000000 in
theorem RD.solcCheckedAddEmptyRevert {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc a b ret : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hwf : solcCheckedAddEmptyRevertWf fork code pc okPc)
    (hover : 2 ^ 256 ≤ a.toNat + b.toNat)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hwf with ⟨hadd, hdRev0, haRev0, hdRev2, hdRev3⟩
  rcases hadd with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, ha8, hd11, -⟩
  have rd7 := h
      |>.jumpdest hd0
      |>.dup1 hd1 (by rd_ov)
      |>.dup3 hd2 (by rd_ov)
      |>.add hd3
      |>.dup3 hd4 (by rd_ov)
      |>.dup2 hd5 (by rd_ov)
      |>.lt hd6
  rw [lt_add_self_of_overflow hover] at rd7
  have rd8 := rd7.iszero hd7
  rw [show isZero (1 : U256) = (0 : U256) from by decide] at rd8
  exact (rd8.push2 okPc hd8 ha8 (by rd_ov) |>.jumpiNT hd11 rfl).solcPush1Dup1Revert0
    hdRev0 haRev0 hdRev2 hdRev3 (by rd_ov)

@[reducible] def solcCheckedSubEmptyRevertWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (okPc : U256) : Prop :=
  solcCheckedSubSuccessWf fork code pc okPc
  ∧ opAt fork code (solcCheckedArithmeticRevertPc pc) = some (.push 1)
  ∧ pushData code (solcCheckedArithmeticRevertPc pc) 1 = 0
  ∧ opAt fork code (solcCheckedArithmeticRevertPc pc + 2) = some (.dup 0)
  ∧ opAt fork code (solcCheckedArithmeticRevertPc pc + 2 + 1) = some .revert

set_option maxHeartbeats 1000000 in
theorem RD.solcCheckedSubEmptyRevert {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc a b ret : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hwf : solcCheckedSubEmptyRevertWf fork code pc okPc)
    (hlt : a.toNat < b.toNat)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hwf with ⟨hsub, hdRev0, haRev0, hdRev2, hdRev3⟩
  rcases hsub with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, ha8, hd11, -⟩
  have rd7 := h
      |>.jumpdest hd0
      |>.dup1 hd1 (by rd_ov)
      |>.dup3 hd2 (by rd_ov)
      |>.sub hd3
      |>.dup3 hd4 (by rd_ov)
      |>.dup2 hd5 (by rd_ov)
      |>.gt hd6
  rw [gt_sub_self_of_underflow hlt] at rd7
  have rd8 := rd7.iszero hd7
  rw [show isZero (1 : U256) = (0 : U256) from by decide] at rd8
  exact (rd8.push2 okPc hd8 ha8 (by rd_ov) |>.jumpiNT hd11 rfl).solcPush1Dup1Revert0
    hdRev0 haRev0 hdRev2 hdRev3 (by rd_ov)

/-- LIBRARY CANDIDATE: the Shanghai `PUSH0; DUP1; REVERT` terminal. -/
theorem RD.solcPush0Dup1Revert0 {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {stk : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 pc stk mem rdata acc C)
    (hd0 : opAt fork code pc = some (.push 0))
    (hd1 : opAt fork code (pc + 1) = some (.dup 0))
    (hd2 : opAt fork code (pc + 1 + 1) = some .revert)
    (hov : stk.length + 2 ≤ 1024) : RDrev fork ee s0 :=
  h.push0 hd0 (by rd_ov)
    |>.dup1 hd1 (by rd_ov)
    |>.rev hd2

def calldataHeadWf (fork : Fork) (code : ByteArray) (pc : Nat) (target need : U256) : Prop :=
  let p0 := pc
  let p1 := p0 + 1
  let p2 := p1 + 1
  let p3 := p2 + 2
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 3
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  opAt fork code p0 = some .jumpdest ∧
  opAt fork code p1 = some (.push 0) ∧
  opAt fork code p2 = some (.push 1) ∧
  pushData code p2 1 = need ∧
  opAt fork code p3 = some (.dup 2) ∧
  opAt fork code p4 = some (.dup 4) ∧
  opAt fork code p5 = some .sub ∧
  opAt fork code p6 = some .slt ∧
  opAt fork code p7 = some .iszero ∧
  opAt fork code p8 = some (.push 2) ∧
  pushData code p8 2 = target ∧
  opAt fork code p9 = some .jumpi ∧
  opAt fork code p10 = some (.push 0) ∧
  opAt fork code p11 = some (.dup 0) ∧
  opAt fork code p12 = some .revert ∧
  isValidJumpDest (validJumpDestinations code) target.toNat = true

theorem calldataHeadOk {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {target need off sz ret : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code I g s0 pc (off :: sz :: ret :: R) mem rdata acc C)
    (hwf : calldataHeadWf fork code pc target need)
    (hcheck : signedLessThan (sz - off) need = 0)
    (hov : R.length + 8 ≤ 1024) :
    ∃ C', RD fork code I g s0 target.toNat (0 :: off :: sz :: ret :: R) mem rdata acc C' := by
  obtain ⟨h0, h1, h2, a2, h3, h4, h5, h6, h7, h8, a8, h9, -, -, -, hd⟩ := hwf
  exact ⟨_, h.jumpdest h0 |>.push0 h1 (by rd_ov) |>.push1 need h2 a2 (by rd_ov)
    |>.dup3 h3 (by rd_ov) |>.dup5 h4 (by rd_ov) |>.sub h5 |>.slt h6 |>.iszero h7
    |>.push2 target h8 a8 (by rd_ov) |>.jumpiT h9 (by rw [hcheck]; decide) hd⟩

theorem calldataHeadFail {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {target need off sz ret : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code I g s0 pc (off :: sz :: ret :: R) mem rdata acc C)
    (hwf : calldataHeadWf fork code pc target need)
    (hcheck : signedLessThan (sz - off) need = 1)
    (hov : R.length + 8 ≤ 1024) : RDrev fork I s0 := by
  obtain ⟨h0, h1, h2, a2, h3, h4, h5, h6, h7, h8, a8, h9, h10, h11, h12, -⟩ := hwf
  have rd := h.jumpdest h0 |>.push0 h1 (by rd_ov) |>.push1 need h2 a2 (by rd_ov)
    |>.dup3 h3 (by rd_ov) |>.dup5 h4 (by rd_ov) |>.sub h5 |>.slt h6
  rw [hcheck] at rd
  exact (rd.iszero h7 |>.push2 target h8 a8 (by rd_ov) |>.jumpiNT h9 (by decide)
    ).solcPush0Dup1Revert0 h10 h11 h12 (by rd_ov)

def errorHeaderEnd (pc : Nat) : Nat :=
  pc + 2 + 1 + 4 + 2 + 1 + 1 + 1 + 2 + 2 + 1 + 1 + 1 + 2 + 2 + 1 + 1 + 1

def errorHeaderWf (fork : Fork) (code : ByteArray) (pc : Nat) (len : U256) : Prop :=
  let p2 := pc + 2
  let p3 := p2 + 1
  let p7 := p3 + 4
  let p9 := p7 + 2
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p16 := p14 + 2
  let p17 := p16 + 1
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p21 := p19 + 2
  let p23 := p21 + 2
  let p24 := p23 + 1
  let p25 := p24 + 1
  opAt fork code pc = some (.push 1) ∧ pushData code pc 1 = 64 ∧
  opAt fork code p2 = some .mload ∧
  opAt fork code p3 = some (.push 3) ∧ pushData code p3 3 = 4594637 ∧
  opAt fork code p7 = some (.push 1) ∧ pushData code p7 1 = 229 ∧
  opAt fork code p9 = some .shl ∧
  opAt fork code p10 = some (.dup 1) ∧
  opAt fork code p11 = some .mstore ∧
  opAt fork code p12 = some (.push 1) ∧ pushData code p12 1 = 32 ∧
  opAt fork code p14 = some (.push 1) ∧ pushData code p14 1 = 4 ∧
  opAt fork code p16 = some (.dup 2) ∧
  opAt fork code p17 = some .add ∧
  opAt fork code p18 = some .mstore ∧
  opAt fork code p19 = some (.push 1) ∧ pushData code p19 1 = len ∧
  opAt fork code p21 = some (.push 1) ∧ pushData code p21 1 = 36 ∧
  opAt fork code p23 = some (.dup 2) ∧
  opAt fork code p24 = some .add ∧
  opAt fork code p25 = some .mstore

theorem errorHeader {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {len : U256} {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    {C : Nat}
    (h : RD fork code I g s0 pc R mem rdata acc C)
    (hwf : errorHeaderWf fork code pc len) (hov : R.length + 6 ≤ 1024) :
    ∃ ptr mem' C', RD fork code I g s0 (errorHeaderEnd pc) (ptr :: R) mem' rdata acc C' := by
  obtain ⟨d0, a0, d2, d3, a3, d7, a7, d9, d10, d11, d12, a12, d14, a14, d16, d17, d18, d19,
    a19, d21, a21, d23, d24, d25⟩ := hwf
  exact ⟨_, _, _, h.push1 64 d0 a0 (by rd_ov) |>.mloadWord d2 rfl
    |>.push3 4594637 d3 a3 (by rd_ov) |>.push1 229 d7 a7 (by rd_ov) |>.shl d9
    |>.dup2 d10 (by rd_ov) |>.mstoreW d11 |>.push1 32 d12 a12 (by rd_ov)
    |>.push1 4 d14 a14 (by rd_ov) |>.dup3 d16 (by rd_ov) |>.add d17 |>.mstoreW d18
    |>.push1 len d19 a19 (by rd_ov) |>.push1 36 d21 a21 (by rd_ov) |>.dup3 d23 (by rd_ov)
    |>.add d24 |>.mstoreW d25⟩

def errorWordTailWf (fork : Fork) (code : ByteArray) (pc : Nat) (ret : U256) : Prop :=
  let pDup := pc + 2
  let pAdd := pDup + 1
  let pStore := pAdd + 1
  let p100 := pStore + 1
  let pEnd := p100 + 2
  let pRet := pEnd + 1
  let pJump := pRet + 3
  opAt fork code pc = some (.push 1) ∧ pushData code pc 1 = 68 ∧
  opAt fork code pDup = some (.dup 2) ∧
  opAt fork code pAdd = some .add ∧
  opAt fork code pStore = some .mstore ∧
  opAt fork code p100 = some (.push 1) ∧ pushData code p100 1 = 100 ∧
  opAt fork code pEnd = some .add ∧
  opAt fork code pRet = some (.push 2) ∧ pushData code pRet 2 = ret ∧
  opAt fork code pJump = some .jump ∧
  isValidJumpDest (validJumpDestinations code) ret.toNat = true

theorem errorWordTail {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {ret word ptr : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code I g s0 pc (word :: ptr :: R) mem rdata acc C)
    (hwf : errorWordTailWf fork code pc ret) (hov : R.length + 4 ≤ 1024) :
    ∃ finish mem' C', RD fork code I g s0 ret.toNat (finish :: R) mem' rdata acc C' := by
  obtain ⟨d68, a68, dDup, dAdd, dStore, d100, a100, dEnd, dRet, aRet, dJump, hret⟩ := hwf
  exact ⟨_, _, _, h.push1 68 d68 a68 (by rd_ov) |>.dup3 dDup (by rd_ov) |>.add dAdd
    |>.mstoreW dStore |>.push1 100 d100 a100 (by rd_ov) |>.add dEnd
    |>.push2 ret dRet aRet (by rd_ov) |>.jump dJump hret⟩

def shortErrorWf (fork : Fork) (code : ByteArray) (pc : Nat) (ret len word shift : U256)
    (n : Fin 33) : Prop :=
  let pWord := errorHeaderEnd pc + (1 + n.val)
  errorHeaderWf fork code pc len ∧
  opAt fork code (errorHeaderEnd pc) = some (.push n) ∧
  pushData code (errorHeaderEnd pc) n = word ∧
  opAt fork code pWord = some (.push 1) ∧ pushData code pWord 1 = shift ∧
  opAt fork code (pWord + 2) = some .shl ∧
  errorWordTailWf fork code (pWord + 2 + 1) ret

theorem shortError {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {ret len word shift : U256} {n : Fin 33} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code I g s0 pc R mem rdata acc C)
    (hwf : shortErrorWf fork code pc ret len word shift n) (hn : n.val ≠ 0)
    (hov : R.length + 6 ≤ 1024) :
    ∃ finish mem' C', RD fork code I g s0 ret.toNat (finish :: R) mem' rdata acc C' := by
  obtain ⟨hhead, dWord, aWord, dShift, aShift, dShl, htail⟩ := hwf
  obtain ⟨_, _, _, rdWord⟩ := errorHeader h hhead hov
  exact errorWordTail (rdWord.pushConst word dWord hn aWord (by rd_ov)
    |>.push1 shift dShift aShift (by rd_ov) |>.shl dShl) htail (by omega)

def literalErrorWf (fork : Fork) (code : ByteArray) (pc : Nat) (ret len word : U256) : Prop :=
  errorHeaderWf fork code pc len ∧
  opAt fork code (errorHeaderEnd pc) = some (.push 32) ∧
  pushData code (errorHeaderEnd pc) 32 = word ∧
  errorWordTailWf fork code (errorHeaderEnd pc + 33) ret

theorem literalError {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {ret len word : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code I g s0 pc R mem rdata acc C)
    (hwf : literalErrorWf fork code pc ret len word) (hov : R.length + 6 ≤ 1024) :
    ∃ finish mem' C', RD fork code I g s0 ret.toNat (finish :: R) mem' rdata acc C' := by
  obtain ⟨hhead, dWord, aWord, htail⟩ := hwf
  obtain ⟨_, _, _, rdWord⟩ := errorHeader h hhead hov
  exact errorWordTail (rdWord.push32 word dWord aWord (by rd_ov)) htail (by omega)

def revertDataWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .returndatasize ∧
  opAt fork code (pc + 1) = some (.push 0) ∧
  opAt fork code (pc + 2) = some (.dup 0) ∧
  opAt fork code (pc + 3) = some .returndatacopy ∧
  opAt fork code (pc + 4) = some .returndatasize ∧
  opAt fork code (pc + 5) = some (.push 0) ∧
  opAt fork code (pc + 6) = some .revert

/-- Forward the return data as revert data: `RETURNDATASIZE; PUSH0; DUP1; RETURNDATACOPY;
    RETURNDATASIZE; PUSH0; REVERT`. -/
theorem RD.revertData {code : ByteArray} {I : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {R : List U256} {mem out : ByteArray} {acc : TransactionState} {C : Nat}
    (h : RD fork code I g s0 pc R mem out acc C) (hwf : revertDataWf fork code pc)
    (hov : R.length + 3 ≤ 1024) : RDrev fork I s0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hwf
  have rd3 := h.returndatasize h0 (by rd_ov) |>.push0 h1 (by rd_ov) |>.dup1 h2 (by rd_ov)
  have hfit : (0 : U256).toNat + (BitVec.ofNat 256 out.size).toNat ≤ out.size := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.zero_add _ ▸ Nat.mod_le _ _
  exact rd3.genReturndatacopy h3 hfit |>.returndatasize h4 (by rd_ov) |>.push0 h5 (by rd_ov)
    |>.genRev h6

/-- The bytecode of solc's `Error(string)` revert whose message is CODECOPYed from the code. -/
structure SolcErrorStringCopyWf (fork : Fork) (code : ByteArray) (pc : Nat) (source len : U256) :
    Prop where
  d0 : opAt fork code pc = some (.push 1)
  a0 : pushData code pc 1 = 64
  d2 : opAt fork code (pc + 2) = some .mload
  d3 : opAt fork code (pc + 3) = some (.push 3)
  a3 : pushData code (pc + 3) 3 = 4594637
  d7 : opAt fork code (pc + 7) = some (.push 1)
  a7 : pushData code (pc + 7) 1 = 229
  d9 : opAt fork code (pc + 9) = some .shl
  d10 : opAt fork code (pc + 10) = some (.dup 1)
  d11 : opAt fork code (pc + 11) = some .mstore
  d12 : opAt fork code (pc + 12) = some (.push 1)
  a12 : pushData code (pc + 12) 1 = 4
  d14 : opAt fork code (pc + 14) = some .add
  d15 : opAt fork code (pc + 15) = some (.dup 0)
  d16 : opAt fork code (pc + 16) = some (.dup 0)
  d17 : opAt fork code (pc + 17) = some (.push 1)
  a17 : pushData code (pc + 17) 1 = 32
  d19 : opAt fork code (pc + 19) = some .add
  d20 : opAt fork code (pc + 20) = some (.dup 2)
  d21 : opAt fork code (pc + 21) = some (.dup 1)
  d22 : opAt fork code (pc + 22) = some .sub
  d23 : opAt fork code (pc + 23) = some (.dup 2)
  d24 : opAt fork code (pc + 24) = some .mstore
  d25 : opAt fork code (pc + 25) = some (.push 1)
  a25 : pushData code (pc + 25) 1 = len
  d27 : opAt fork code (pc + 27) = some (.dup 1)
  d28 : opAt fork code (pc + 28) = some .mstore
  d29 : opAt fork code (pc + 29) = some (.push 1)
  a29 : pushData code (pc + 29) 1 = 32
  d31 : opAt fork code (pc + 31) = some .add
  d32 : opAt fork code (pc + 32) = some (.dup 0)
  d33 : opAt fork code (pc + 33) = some (.push 2)
  a33 : pushData code (pc + 33) 2 = source
  d36 : opAt fork code (pc + 36) = some (.push 1)
  a36 : pushData code (pc + 36) 1 = len
  d38 : opAt fork code (pc + 38) = some (.swap 1)
  d39 : opAt fork code (pc + 39) = some .codecopy
  d40 : opAt fork code (pc + 40) = some (.push 1)
  a40 : pushData code (pc + 40) 1 = 64
  d42 : opAt fork code (pc + 42) = some .add
  d43 : opAt fork code (pc + 43) = some (.swap 1)
  d44 : opAt fork code (pc + 44) = some .pop
  d45 : opAt fork code (pc + 45) = some .pop
  d46 : opAt fork code (pc + 46) = some (.push 1)
  a46 : pushData code (pc + 46) 1 = 64
  d48 : opAt fork code (pc + 48) = some .mload
  d49 : opAt fork code (pc + 49) = some (.dup 0)
  d50 : opAt fork code (pc + 50) = some (.swap 1)
  d51 : opAt fork code (pc + 51) = some .sub
  d52 : opAt fork code (pc + 52) = some (.swap 0)
  d53 : opAt fork code (pc + 53) = some .revert

set_option maxHeartbeats 1000000 in
/-- The `Error(string)` revert with a CODECOPYed message reverts, whatever memory holds. -/
theorem RD.solcErrorStringCopyReverts {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {I : Message fork} {acc : TransactionState} {mem rdata : ByteArray} {pc : Nat}
    {source len : U256} {R : List U256} {C : Nat}
    (rd : RD fork code I g s0 pc R mem rdata acc C)
    (hwf : SolcErrorStringCopyWf fork code pc source len)
    (hov : R.length + 10 ≤ 1024) : RDrev fork I s0 := by
  have rdCopy := rd
    |>.push1 64 hwf.d0 hwf.a0 (by rd_ov)
    |>.mloadWord hwf.d2 rfl
    |>.push3 4594637 hwf.d3 hwf.a3 (by rd_ov)
    |>.push1 229 hwf.d7 hwf.a7 (by rd_ov)
    |>.shl hwf.d9
    |>.dup2 hwf.d10 (by rd_ov)
    |>.mstoreW hwf.d11
    |>.push1 4 hwf.d12 hwf.a12 (by rd_ov)
    |>.add hwf.d14
    |>.dup1 hwf.d15 (by rd_ov)
    |>.dup1 hwf.d16 (by rd_ov)
    |>.push1 32 hwf.d17 hwf.a17 (by rd_ov)
    |>.add hwf.d19
    |>.dup3 hwf.d20 (by rd_ov)
    |>.dup2 hwf.d21 (by rd_ov)
    |>.sub hwf.d22
    |>.dup3 hwf.d23 (by rd_ov)
    |>.mstoreW hwf.d24
    |>.push1 len hwf.d25 hwf.a25 (by rd_ov)
    |>.dup2 hwf.d27 (by rd_ov)
    |>.mstoreW hwf.d28
    |>.push1 32 hwf.d29 hwf.a29 (by rd_ov)
    |>.add hwf.d31
    |>.dup1 hwf.d32 (by rd_ov)
    |>.push2 source hwf.d33 hwf.a33 (by rd_ov)
    |>.push1 len hwf.d36 hwf.a36 (by rd_ov)
    |>.swap2 hwf.d38
    |>.genCodecopy hwf.d39
  exact rdCopy
    |>.push1 64 hwf.d40 hwf.a40 (by rd_ov)
    |>.add hwf.d42
    |>.swap2 hwf.d43
    |>.pop hwf.d44
    |>.pop hwf.d45
    |>.push1 64 hwf.d46 hwf.a46 (by rd_ov)
    |>.mloadWord hwf.d48 rfl
    |>.dup1 hwf.d49 (by rd_ov)
    |>.swap2 hwf.d50
    |>.sub hwf.d51
    |>.swap1 hwf.d52
    |>.genRev hwf.d53

/-! ## Packed `uint48` getters -/

/-- `PUSH1 slot; SLOAD; PUSH6 0xffffffffffff; AND; DUP2; JUMP`: the packed getter with the
    `uint48` mask. -/
@[reducible] def solcUint48Offset0SlotGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot : U256) : Prop :=
  solcPackedUintSlotGetterWf fork code pc slot uint48Mask 6

@[reducible] def solcUint48Offset6SlotGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p6 := p4 + 2
  let p8 := p6 + 2
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p18 := p11 + 7
  let p19 := p18 + 1
  let p20 := p19 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = 1
  ∧ opAt fork code p6 = some (.push 1)
  ∧ pushData code p6 1 = 48
  ∧ opAt fork code p8 = some .shl
  ∧ opAt fork code p9 = some (.swap 0)
  ∧ opAt fork code p10 = some .div
  ∧ opAt fork code p11 = some (.push 6)
  ∧ pushData code p11 6 = uint48Mask
  ∧ opAt fork code p18 = some .and
  ∧ opAt fork code p19 = some (.dup 1)
  ∧ opAt fork code p20 = some .jump

theorem RD.solcUint48Offset0SlotGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot ret : U256} {R : List U256}
    {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcUint48Offset0SlotGetterWf fork code pc slot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (bitwiseAnd (solcSlotWord σ ee slot) uint48Mask :: ret :: R) mem rdata σ C' :=
  solcPackedUintSlotGetter h hwf hret hov

theorem shl_48_one : bitwiseShl (48 : U256) 1 = BitVec.ofNat 256 (256 ^ 6) := by decide

theorem RD.solcUint48Offset6SlotGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot ret : U256} {R : List U256}
    {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcUint48Offset6SlotGetterWf fork code pc slot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (bitwiseAnd uint48Mask (EthLib.Execution.Evm.div (solcSlotWord σ ee slot) (BitVec.ofNat 256 (256 ^ 6))) ::
        ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, ha4, hd6, ha6, hd8, hd9, hd10, hd11, ha11, hd18,
    hd19, hd20⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4⟩ := rd3.sload hd3 (by rd_ov)
  have rdRet := rd4
    |>.push1 1 hd4 ha4 (by rd_ov)
    |>.push1 48 hd6 ha6 (by rd_ov)
    |>.shl hd8
    |>.swap1 hd9
    |>.div hd10
    |>.push6 uint48Mask hd11 ha11 (by rd_ov)
    |>.and hd18
    |>.dup2 hd19 (by rd_ov)
    |>.jump hd20 hret
  rw [shl_48_one] at rdRet
  exact ⟨_, rdRet⟩

/-- The one-word return of a value masked to `uint48`. -/
@[reducible] def solcReturnUint48FromMemWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  solcReturnMaskedFromMemWf fork code pc uint48Mask 6

theorem RD.solcReturnUint48FromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: ret :: R) mem rdata acc C)
    (hwf : solcReturnUint48FromMemWf fork code pc)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 9 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes (bitwiseAnd val uint48Mask)) :=
  solcReturnMaskedFromMem h hwf hmod hfp hov

theorem RD.solcUint48Offset0GetterExternal {code : ByteArray} {σ : TransactionState}
    {A : Substate} {I : Message fork} {g : Nat} {sel returnPc routine slot : U256} {entry : Nat}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcUint48Offset0SlotGetterWf fork code routine.toNat slot)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hreturnJd : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnUint48FromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ (wordBytes (uint48Offset0Word slot σ I)) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ :=
    RD.solcUint48Offset0SlotGetter (R := [sel]) rdRoutine hgetter hreturnJd (by simp)
  have hret := RD.solcReturnUint48FromMem rdReturn hreturn solcFreePtrMem_mod
    solcFreePtrMem_holds64 (by simp)
  rwa [uint48Mask_clean] at hret

theorem RD.solcUint48Offset6GetterExternal {code : ByteArray} {σ : TransactionState}
    {A : Substate} {I : Message fork} {g : Nat} {sel returnPc routine slot : U256} {entry : Nat}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcUint48Offset6SlotGetterWf fork code routine.toNat slot)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hreturnJd : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnUint48FromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ (wordBytes (uint48Offset6Word slot σ I)) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ :=
    RD.solcUint48Offset6SlotGetter (R := [sel]) rdRoutine hgetter hreturnJd (by simp)
  have hret := RD.solcReturnUint48FromMem rdReturn hreturn solcFreePtrMem_mod
    solcFreePtrMem_holds64 (by simp)
  rwa [u256_land_comm uint48Mask, uint48Mask_clean, u256_land_comm] at hret

/-! ## Authorization check `wards[msg.sender] == 1` -/

@[reducible] def solcAuthTailPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p4 := p2 + 2
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p9 := p7 + 2
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p20 := p19 + 1
  let p23 := p20 + 3
  p23 + 1

@[reducible] def solcAuthCheckWf (fork : Fork) (code : ByteArray) (pc : Nat) (okPc : U256) :
    Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p4 := p2 + 2
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p9 := p7 + 2
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p20 := p19 + 1
  let p23 := p20 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some .caller
  ∧ opAt fork code p2 = some (.push 1)
  ∧ pushData code p2 1 = 0
  ∧ opAt fork code p4 = some (.swap 0)
  ∧ opAt fork code p5 = some (.dup 1)
  ∧ opAt fork code p6 = some .mstore
  ∧ opAt fork code p7 = some (.push 1)
  ∧ pushData code p7 1 = 32
  ∧ opAt fork code p9 = some (.dup 1)
  ∧ opAt fork code p10 = some (.swap 0)
  ∧ opAt fork code p11 = some .mstore
  ∧ opAt fork code p12 = some (.push 1)
  ∧ pushData code p12 1 = 64
  ∧ opAt fork code p14 = some (.swap 0)
  ∧ opAt fork code p15 = some .keccak256
  ∧ opAt fork code p16 = some .sload
  ∧ opAt fork code p17 = some (.push 1)
  ∧ pushData code p17 1 = 1
  ∧ opAt fork code p19 = some .eq
  ∧ opAt fork code p20 = some (.push 2)
  ∧ pushData code p20 2 = okPc
  ∧ opAt fork code p23 = some .jumpi

/-- The auth check up to its `JUMPI`: hash the caller under mapping slot 0 and compare the
    stored word with 1. -/
theorem RD.solcAuthCheckPrefix {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc key ret : U256} {R : List U256}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcAuthCheckWf fork code pc okPc)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcAuthTailPc pc - 1)
      (okPc :: equal 1 (solcSlotWord σ ee (solcMappingSlot 0 (solcSourceWord ee))) ::
        key :: ret :: R)
      (twoWordHashMem (solcSourceWord ee) 0 solcFreePtrMem) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, hd2, ha2, hd4, hd5, hd6, hd7, ha7, hd9, hd10, hd11, hd12, ha12,
    hd14, hd15, hd16, hd17, ha17, hd19, hd20, ha20, -⟩
  have rd15 := h
    |>.jumpdest hd0
    |>.caller hd1 (by rd_ov)
    |>.push1 0 hd2 ha2 (by rd_ov)
    |>.swap1 hd4
    |>.dup2 hd5 (by rd_ov)
    |>.mstoreW hd6
    |>.push1 32 hd7 ha7 (by rd_ov)
    |>.dup2 hd9 (by rd_ov)
    |>.swap1 hd10
    |>.mstoreW hd11
    |>.push1 64 hd12 ha12 (by rd_ov)
    |>.swap1 hd14
    |>.keccakHolds hd15 (holds_twoWordHashMem solcFreePtrMem_mod) (by simp) rfl
  obtain ⟨_, _, rd16⟩ := rd15.sload hd16 (by rd_ov)
  exact ⟨_, rd16
    |>.push1 1 hd17 ha17 (by rd_ov)
    |>.eq hd19
    |>.push2 okPc hd20 ha20 (by rd_ov)⟩

theorem RD.solcAuthCheckOk {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc key ret : U256} {R : List U256}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcAuthCheckWf fork code pc okPc)
    (hauth : solcSlotWord σ ee (solcMappingSlot 0 (solcSourceWord ee)) = 1)
    (hok : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 okPc.toNat (key :: ret :: R)
      (twoWordHashMem (solcSourceWord ee) 0 solcFreePtrMem) rdata σ C' := by
  have hd23 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, rd⟩ := RD.solcAuthCheckPrefix h hwf hov
  rw [hauth] at rd
  exact ⟨_, rd.jumpiT hd23 (by decide) hok⟩

@[reducible] def solcMapping0StoreZeroWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p12 := p10 + 2
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p17 := p15 + 2
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p22 := p20 + 2
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p25 := p24 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1) ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1) ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1) ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some .and
  ∧ opAt fork code p10 = some (.push 1) ∧ pushData code p10 1 = 0
  ∧ opAt fork code p12 = some (.swap 0)
  ∧ opAt fork code p13 = some (.dup 1)
  ∧ opAt fork code p14 = some .mstore
  ∧ opAt fork code p15 = some (.push 1) ∧ pushData code p15 1 = 32
  ∧ opAt fork code p17 = some (.dup 1)
  ∧ opAt fork code p18 = some (.swap 0)
  ∧ opAt fork code p19 = some .mstore
  ∧ opAt fork code p20 = some (.push 1) ∧ pushData code p20 1 = 64
  ∧ opAt fork code p22 = some (.dup 1)
  ∧ opAt fork code p23 = some .keccak256
  ∧ opAt fork code p24 = some .sstore
  ∧ opAt fork code p25 = some .jump

theorem solcAddrMask_literal : bitwiseShl (160 : U256) 1 - 1 = solcAddrMask := by decide

theorem RD.solcMapping0StoreZeroSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {key ret : U256} {R : List U256}
    {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) mem rdata σ C)
    (hwf : solcMapping0StoreZeroWf fork code pc)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hmod : mem.size % 32 = 0)
    (hcanonKey : key.toNat < 2 ^ 160)
    (hov : R.length + 6 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 ret.toNat R (twoWordHashMem key 0 mem) rdata
      (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot 0 key)) 0) C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, ha10, hd12, hd13,
    hd14, hd15, ha15, hd17, hd18, hd19, hd20, ha20, hd22, hd23, hd24, hd25⟩
  have rdMasked := h
    |>.jumpdest hd0
    |>.push1 1 hd1 ha1 (by rd_ov)
    |>.push1 1 hd3 ha3 (by rd_ov)
    |>.push1 160 hd5 ha5 (by rd_ov)
    |>.shl hd7
    |>.sub hd8
    |>.and hd9
  rw [solcAddrMask_literal, solcAddrMask_clean_left hcanonKey] at rdMasked
  have rdSlot := rdMasked
    |>.push1 0 hd10 ha10 (by rd_ov)
    |>.swap1 hd12
    |>.dup2 hd13 (by rd_ov)
    |>.mstoreW hd14
    |>.push1 32 hd15 ha15 (by rd_ov)
    |>.dup2 hd17 (by rd_ov)
    |>.swap1 hd18
    |>.mstoreW hd19
    |>.push1 64 hd20 ha20 (by rd_ov)
    |>.dup2 hd22 (by rd_ov)
    |>.keccakHolds hd23 (holds_twoWordHashMem hmod) (by simp) rfl
  by_cases hperm : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hperm, rdSlot.sstoreStatic hd24 (by simpa using hperm)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdOut⟩ := rdSlot.sstore hd24 hperm
  exact ⟨_, rdOut.jump hd25 hret⟩

@[reducible] def solcMapping0StoreOneWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p12 := p10 + 2
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p17 := p15 + 2
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p22 := p20 + 2
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p26 := p24 + 2
  let p27 := p26 + 1
  let p28 := p27 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1) ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1) ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1) ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some .and
  ∧ opAt fork code p10 = some (.push 1) ∧ pushData code p10 1 = 0
  ∧ opAt fork code p12 = some (.swap 0)
  ∧ opAt fork code p13 = some (.dup 1)
  ∧ opAt fork code p14 = some .mstore
  ∧ opAt fork code p15 = some (.push 1) ∧ pushData code p15 1 = 32
  ∧ opAt fork code p17 = some (.dup 1)
  ∧ opAt fork code p18 = some (.swap 0)
  ∧ opAt fork code p19 = some .mstore
  ∧ opAt fork code p20 = some (.push 1) ∧ pushData code p20 1 = 64
  ∧ opAt fork code p22 = some (.swap 0)
  ∧ opAt fork code p23 = some .keccak256
  ∧ opAt fork code p24 = some (.push 1) ∧ pushData code p24 1 = 1
  ∧ opAt fork code p26 = some (.swap 0)
  ∧ opAt fork code p27 = some .sstore
  ∧ opAt fork code p28 = some .jump

theorem RD.solcMapping0StoreOneSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {key ret : U256} {R : List U256}
    {mem rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) mem rdata σ C)
    (hwf : solcMapping0StoreOneWf fork code pc)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hmod : mem.size % 32 = 0)
    (hcanonKey : key.toNat < 2 ^ 160)
    (hov : R.length + 6 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 ret.toNat R (twoWordHashMem key 0 mem) rdata
      (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot 0 key)) 1) C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, ha10, hd12, hd13,
    hd14, hd15, ha15, hd17, hd18, hd19, hd20, ha20, hd22, hd23, hd24, ha24, hd26, hd27, hd28⟩
  have rdMasked := h
    |>.jumpdest hd0
    |>.push1 1 hd1 ha1 (by rd_ov)
    |>.push1 1 hd3 ha3 (by rd_ov)
    |>.push1 160 hd5 ha5 (by rd_ov)
    |>.shl hd7
    |>.sub hd8
    |>.and hd9
  rw [solcAddrMask_literal, solcAddrMask_clean_left hcanonKey] at rdMasked
  have rdStore := rdMasked
    |>.push1 0 hd10 ha10 (by rd_ov)
    |>.swap1 hd12
    |>.dup2 hd13 (by rd_ov)
    |>.mstoreW hd14
    |>.push1 32 hd15 ha15 (by rd_ov)
    |>.dup2 hd17 (by rd_ov)
    |>.swap1 hd18
    |>.mstoreW hd19
    |>.push1 64 hd20 ha20 (by rd_ov)
    |>.swap1 hd22
    |>.keccakHolds hd23 (holds_twoWordHashMem hmod) (by simp) rfl
    |>.push1 1 hd24 ha24 (by rd_ov)
    |>.swap1 hd26
  by_cases hperm : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hperm, rdStore.sstoreStatic hd27 (by simpa using hperm)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdOut⟩ := rdStore.sstore hd27 hperm
  exact ⟨_, rdOut.jump hd28 hret⟩

/-- The auth check fails into an 18-byte `Error(string)` revert. -/
theorem RD.solcAuthCheckRevert18 {rawWord : U256} {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {pc : Nat} {okPc key ret : U256}
    {R : List U256} {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcAuthCheckWf fork code pc okPc)
    (htail : solcErrorStringRevertTailWf fork code (solcAuthTailPc pc) 18 rawWord 114 18)
    (hauth : solcSlotWord σ ee (solcMappingSlot 0 (solcSourceWord ee)) ≠ 1)
    (hov : R.length + 7 ≤ 1024) :
    RDrev fork ee s0 := by
  have hd23 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, rd⟩ := RD.solcAuthCheckPrefix h hwf hov
  have heq0 : equal 1 (solcSlotWord σ ee (solcMappingSlot 0 (solcSourceWord ee))) = 0 := by
    unfold equal
    split_ifs with h1
    · exact absurd h1.symm hauth
    · rfl
  rw [heq0] at rd
  exact RD.solcErrorStringRevertTail (rd.jumpiNT hd23 rfl) htail (by rd_ov)

/-- The `Error(string)` revert tail with the message word pushed directly (no shift). -/
@[reducible] def solcErrorStringRevertTailDirectWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (len word : U256) (n : Fin 33) : Prop :=
  let p2 := pc + 2
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p8 := p4 + 4
  let p10 := p8 + 2
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p15 := p13 + 2
  let p17 := p15 + 2
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p22 := p20 + 2
  let p24 := p22 + 2
  let p25 := p24 + 1
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p68 := p27 + (1 + n.val)
  let pDup3 := p68 + 2
  let pAdd := pDup3 + 1
  let pMstore3 := pAdd + 1
  let pSwap := pMstore3 + 1
  let pMload := pSwap + 1
  let pSwap2 := pMload + 1
  let pDup2 := pSwap2 + 1
  let pSwap3 := pDup2 + 1
  let pSub := pSwap3 + 1
  let p100 := pSub + 1
  let pAdd2 := p100 + 2
  let pSwap4 := pAdd2 + 1
  let pRev := pSwap4 + 1
  opAt fork code pc = some (.push 1)
  ∧ pushData code pc 1 = 64
  ∧ opAt fork code p2 = some (.dup 0)
  ∧ opAt fork code p3 = some .mload
  ∧ opAt fork code p4 = some (.push 3)
  ∧ pushData code p4 3 = 4594637
  ∧ opAt fork code p8 = some (.push 1)
  ∧ pushData code p8 1 = 229
  ∧ opAt fork code p10 = some .shl
  ∧ opAt fork code p11 = some (.dup 1)
  ∧ opAt fork code p12 = some .mstore
  ∧ opAt fork code p13 = some (.push 1)
  ∧ pushData code p13 1 = 32
  ∧ opAt fork code p15 = some (.push 1)
  ∧ pushData code p15 1 = 4
  ∧ opAt fork code p17 = some (.dup 2)
  ∧ opAt fork code p18 = some .add
  ∧ opAt fork code p19 = some .mstore
  ∧ opAt fork code p20 = some (.push 1)
  ∧ pushData code p20 1 = len
  ∧ opAt fork code p22 = some (.push 1)
  ∧ pushData code p22 1 = 36
  ∧ opAt fork code p24 = some (.dup 2)
  ∧ opAt fork code p25 = some .add
  ∧ opAt fork code p26 = some .mstore
  ∧ opAt fork code p27 = some (.push n)
  ∧ n.val ≠ 0
  ∧ pushData code p27 n = word
  ∧ opAt fork code p68 = some (.push 1)
  ∧ pushData code p68 1 = 68
  ∧ opAt fork code pDup3 = some (.dup 2)
  ∧ opAt fork code pAdd = some .add
  ∧ opAt fork code pMstore3 = some .mstore
  ∧ opAt fork code pSwap = some (.swap 0)
  ∧ opAt fork code pMload = some .mload
  ∧ opAt fork code pSwap2 = some (.swap 0)
  ∧ opAt fork code pDup2 = some (.dup 1)
  ∧ opAt fork code pSwap3 = some (.swap 0)
  ∧ opAt fork code pSub = some .sub
  ∧ opAt fork code p100 = some (.push 1)
  ∧ pushData code p100 1 = 100
  ∧ opAt fork code pAdd2 = some .add
  ∧ opAt fork code pSwap4 = some (.swap 0)
  ∧ opAt fork code pRev = some .revert

/-- The direct tail reverts; as with `RD.solcErrorStringRevertTail`, no memory facts are needed. -/
theorem RD.solcErrorStringRevertTailDirect {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {len word : U256} {n : Fin 33}
    {stk : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc stk mem rdata acc C)
    (hwf : solcErrorStringRevertTailDirectWf fork code pc len word n)
    (hov : stk.length + 5 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hwf with
    ⟨hd0, ha0, hd2, hd3, hd4, ha4, hd8, ha8, hd10, hd11, hd12, hd13, ha13, hd15, ha15, hd17,
      hd18, hd19, hd20, ha20, hd22, ha22, hd24, hd25, hd26, hd27, hn, ha27, hd68, ha68, hdDup3,
      hdAdd, hdMstore3, hdSwap, hdMload, hdSwap2, hdDup2, hdSwap3, hdSub, hd100, ha100, hdAdd2,
      hdSwap4, hdRev⟩
  exact h
      |>.push1 64 hd0 ha0 (by rd_ov)
      |>.dup1 hd2 (by rd_ov)
      |>.mloadWord hd3 rfl
      |>.push3 4594637 hd4 ha4 (by rd_ov)
      |>.push1 229 hd8 ha8 (by rd_ov)
      |>.shl hd10
      |>.dup2 hd11 (by rd_ov)
      |>.mstoreW hd12
      |>.push1 32 hd13 ha13 (by rd_ov)
      |>.push1 4 hd15 ha15 (by rd_ov)
      |>.dup3 hd17 (by rd_ov)
      |>.add hd18
      |>.mstoreW hd19
      |>.push1 len hd20 ha20 (by rd_ov)
      |>.push1 36 hd22 ha22 (by rd_ov)
      |>.dup3 hd24 (by rd_ov)
      |>.add hd25
      |>.mstoreW hd26
      |>.pushConst word hd27 hn ha27 (by rd_ov)
      |>.push1 68 hd68 ha68 (by rd_ov)
      |>.dup3 hdDup3 (by rd_ov)
      |>.add hdAdd
      |>.mstoreW hdMstore3
      |>.swap1 hdSwap
      |>.mloadWord hdMload rfl
      |>.swap1 hdSwap2
      |>.dup2 hdDup2 (by rd_ov)
      |>.swap1 hdSwap3
      |>.sub hdSub
      |>.push1 100 hd100 ha100 (by rd_ov)
      |>.add hdAdd2
      |>.swap1 hdSwap4
      |>.genRev hdRev

theorem RD.solcAddressConstGetterExternal {code : ByteArray} {σ : TransactionState}
    {A : Substate} {I : Message fork} {g : Nat} {sel returnPc routine val : U256} {entry : Nat}
    {n : Fin 33}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem
      ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcConstGetterWf fork code routine.toNat val n)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnAddressFromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ (wordBytes (bitwiseAnd val solcAddrMask)) :=
  Reasoning.Reach.solcAddressConstGetterExternal hreach hentry hgetter hroutine hret hreturn

/-- `JUMPDEST; POP; CALLDATALOAD; PUSH2 routine; JUMP`: load the `bytes32` argument at 4. -/
theorem RD.solcOneBytes32ExternalJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: 4 :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some .calldataload)
    (hd3 : opAt fork code (decoded + 1 + 1 + 1) = some (.push 2))
    (ha3 : pushData code (decoded + 1 + 1 + 1) 2 = routine)
    (hd6 : opAt fork code ((decoded + 1 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 4 :: ret :: R)
      mem rdata acc C' := by
  have rd := h.jumpdest hd0 |>.pop hd1 |>.calldataload hd2
    |>.push2 routine hd3 ha3 (by rd_ov) |>.jump hd6 hroutine
  exact ⟨_, by simpa [calldataWord, show (4 : U256).toNat = 4 from rfl] using rd⟩

/-- **checked-`sub` underflow → empty `revert(0,0)`.** solc 0.6.12 compiles the DSMath `sub`
underflow guard's false branch as `PUSH1 0; DUP1; REVERT` (empty revert), NOT an error string
(unlike `RD.solcCheckedSubStringRevert`). Same success-guard prefix; the tail fires
`RD.solcPush1Dup1Revert0`. -/
theorem RD.solcCheckedSubEmptyRevertFromDecodes {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {pc : Nat} {okPc a b ret : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hsub : solcCheckedSubSuccessWf fork code pc okPc)
    (hd0 : opAt fork code (solcCheckedArithmeticRevertPc pc) = some (.push 1))
    (ha0 : pushData code (solcCheckedArithmeticRevertPc pc) 1 = 0)
    (hd1 : opAt fork code (solcCheckedArithmeticRevertPc pc + 2) = some (.dup 0))
    (hd2 : opAt fork code (solcCheckedArithmeticRevertPc pc + 2 + 1) = some .revert)
    (hlt : a.toNat < b.toNat) (hov : R.length + 9 ≤ 1024) :
    RDrev fork ee s0 :=
  RD.solcCheckedSubEmptyRevert h ⟨hsub, hd0, ha0, hd1, hd2⟩ hlt hov

/-- `JUMPDEST; POP; CALLDATALOAD; PUSH2 routine; JUMP`: load the one-word argument at 4. -/
theorem RD.solcOneWordExternalJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: 4 :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some .calldataload)
    (hd3 : opAt fork code (decoded + 1 + 1 + 1) = some (.push 2))
    (ha3 : pushData code (decoded + 1 + 1 + 1) 2 = routine)
    (hd6 : opAt fork code ((decoded + 1 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 4 :: ret :: R)
      mem rdata acc C' := by
  have rd := h.jumpdest hd0 |>.pop hd1 |>.calldataload hd2
    |>.push2 routine hd3 ha3 (by rd_ov) |>.jump hd6 hroutine
  exact ⟨_, by simpa [calldataWord, show (4 : U256).toNat = 4 from rfl] using rd⟩

theorem RD.solcNestedMappingGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {baseSlot owner spender ret : U256}
    {R : List U256} {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (spender :: owner :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcNestedMappingGetterWf fork code pc baseSlot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat
      (solcSlotWord σ ee (solcMappingSlot (solcMappingSlot baseSlot owner) spender) :: ret :: R)
      (solcNestedMappingHashMem baseSlot owner spender) rdata σ C' :=
  Reasoning.Reach.solcNestedMappingGetter h hwf hret hov

set_option maxHeartbeats 1000000 in
/-- Decode `(bytes32, address)`: load the word at 4, then the word at 36 masked to an address. -/
theorem RD.solcBytes32AddressExternalMaskAndJump {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: 4 :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.dup 0))
    (hd3 : opAt fork code (decoded + 1 + 1 + 1) = some .calldataload)
    (hd4 : opAt fork code (decoded + 1 + 1 + 1 + 1) = some (.swap 0))
    (hd5 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha5 : pushData code (decoded + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd7 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd8 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd9 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 1))
    (ha9 : pushData code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) 1 = 1)
    (hd11 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2) = some (.push 1))
    (ha11 : pushData code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2) 1 = 1)
    (hd13 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2) = some (.push 1))
    (ha13 : pushData code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2) 1 = 160)
    (hd15 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd16 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1) =
      some .sub)
    (hd17 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1) =
      some .and)
    (hd18 : opAt fork code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) =
      some (.push 2))
    (ha18 : pushData code (decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) 2 =
      routine)
    (hd21 : opAt fork code
      ((decoded + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat
      (bitwiseAnd solcAddrMask (calldataWord ee.data 36) :: calldataWord ee.data 4 :: ret :: R)
      mem rdata acc C' := by
  have rd := h
    |>.jumpdest hd0
    |>.pop hd1
    |>.dup1 hd2 (by rd_ov)
    |>.calldataload hd3
    |>.swap1 hd4
    |>.push1 32 hd5 ha5 (by rd_ov)
    |>.add hd7
    |>.calldataload hd8
    |>.push1 1 hd9 ha9 (by rd_ov)
    |>.push1 1 hd11 ha11 (by rd_ov)
    |>.push1 160 hd13 ha13 (by rd_ov)
    |>.shl hd15
    |>.sub hd16
    |>.and hd17
    |>.push2 routine hd18 ha18 (by rd_ov)
    |>.jump hd21 hroutine
  rw [solcAddrMask_literal] at rd
  exact ⟨_, by simpa [calldataWord, show (4 : U256).toNat = 4 from rfl,
    show ((32 : U256) + 4).toNat = 36 from rfl] using rd⟩

set_option maxHeartbeats 2000000 in
/-- The solc high-level-call uint256 return decoder when the free pointer is a general `ptr`:
    with at least 32 bytes of return data, the word at `ptr` is loaded. -/
theorem RD.solcUint256ReturnWordDecodeDynamicOk {code : ByteArray} {ee : Message fork}
    {g : Nat} {s0 : Evm fork Nat} {pc : Nat} {okPc ptr : U256} {mem o : ByteArray}
    {acc : TransactionState} {C : Nat} {d0 d1 d2 retWord : U256} {R : List U256}
    (h : RD fork code ee g s0 pc (d0 :: d1 :: d2 :: R) mem o acc C)
    (hlo : 32 ≤ o.size) (hhi : o.size < 2 ^ 256)
    (hfp : Holds mem 64 (wordBytes ptr)) (hword : Holds mem ptr.toNat (wordBytes retWord))
    (hPop0 : opAt fork code pc = some .pop)
    (hPop1 : opAt fork code (pc + 1) = some .pop)
    (hPop2 : opAt fork code (pc + 1 + 1) = some .pop)
    (hPush64 : opAt fork code (pc + 1 + 1 + 1) = some (.push 1))
    (hPush64a : pushData code (pc + 1 + 1 + 1) 1 = 64)
    (hMload64 : opAt fork code (pc + 1 + 1 + 1 + 2) = some .mload)
    (hReturndatasize : opAt fork code (pc + 1 + 1 + 1 + 2 + 1) = some .returndatasize)
    (hPush32 : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 1))
    (hPush32a : pushData code (pc + 1 + 1 + 1 + 2 + 1 + 1) 1 = 32)
    (hDup2 : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2) = some (.dup 1))
    (hLt : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1) = some .lt)
    (hIszero : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1) = some .iszero)
    (hPushOk : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (hPushOka : pushData code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jumpi)
    (hjd : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hJumpdest : opAt fork code okPc.toNat = some .jumpdest)
    (hPopLen : opAt fork code (okPc.toNat + 1) = some .pop)
    (hMloadPtr : opAt fork code (okPc.toNat + 1 + 1) = some .mload)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (okPc.toNat + 1 + 1 + 1) (retWord :: R) mem o acc C' := by
  have hlt : lessThan (BitVec.ofNat 256 o.size) (32 : U256) = (0 : U256) :=
    ult_zero (by rw [ulit_toNat' o.size hhi]; exact hlo)
  have rd := h
      |>.pop hPop0
      |>.pop hPop1
      |>.pop hPop2
      |>.push1 64 hPush64 hPush64a (by rd_ov)
      |>.mloadHolds hMload64 hfp
      |>.returndatasize hReturndatasize (by rd_ov)
      |>.push1 32 hPush32 hPush32a (by rd_ov)
      |>.dup2 hDup2 (by rd_ov)
      |>.lt hLt
  rw [hlt] at rd
  exact ⟨_, rd
      |>.iszero hIszero
      |>.push2 okPc hPushOk hPushOka (by rd_ov)
      |>.jumpiT hJumpi (by decide) hjd
      |>.jumpdest hJumpdest
      |>.pop hPopLen
      |>.mloadHolds hMloadPtr hword⟩

set_option maxHeartbeats 2000000 in
/-- With fewer than 32 bytes of return data the decoder reverts with empty data, whatever the
    free pointer is. -/
theorem RD.solcUint256ReturnWordDecodeDynamicShortReverts {code : ByteArray}
    {ee : Message fork} {g : Nat} {s0 : Evm fork Nat} {pc : Nat} {okPc : U256}
    {mem o : ByteArray} {acc : TransactionState} {C : Nat} {d0 d1 d2 : U256} {R : List U256}
    (h : RD fork code ee g s0 pc (d0 :: d1 :: d2 :: R) mem o acc C)
    (hshort : o.size < 32)
    (hPop0 : opAt fork code pc = some .pop)
    (hPop1 : opAt fork code (pc + 1) = some .pop)
    (hPop2 : opAt fork code (pc + 1 + 1) = some .pop)
    (hPush64 : opAt fork code (pc + 1 + 1 + 1) = some (.push 1))
    (hPush64a : pushData code (pc + 1 + 1 + 1) 1 = 64)
    (hMload64 : opAt fork code (pc + 1 + 1 + 1 + 2) = some .mload)
    (hReturndatasize : opAt fork code (pc + 1 + 1 + 1 + 2 + 1) = some .returndatasize)
    (hPush32 : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 1))
    (hPush32a : pushData code (pc + 1 + 1 + 1 + 2 + 1 + 1) 1 = 32)
    (hDup2 : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2) = some (.dup 1))
    (hLt : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1) = some .lt)
    (hIszero : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1) = some .iszero)
    (hPushOk : opAt fork code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (hPushOka : pushData code (pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jumpi)
    (hPush0 : opAt fork code (((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) =
      some (.push 1))
    (hPush0a : pushData code (((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) 1 = 0)
    (hDupZero : opAt fork code ((((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) + 2) =
      some (.dup 0))
    (hRevert : opAt fork code
      (((((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) + 2) + 1) = some .revert)
    (hov : R.length + 4 ≤ 1024) :
    RDrev fork ee s0 :=
  RD.solcUint256ReturnWordDecodeShortReverts h hshort hPop0 hPop1 hPop2 hPush64 hPush64a
    hMload64 hReturndatasize hPush32 hPush32a hDup2 hLt hIszero hPushOk hPushOka hJumpi hPush0
    hPush0a hDupZero hRevert hov

end Reasoning.Reach
