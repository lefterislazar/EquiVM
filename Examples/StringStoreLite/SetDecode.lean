import Examples.StringStoreLite.Runs

/-!
# StringStoreLite — `set(string)`: the calldata decoder

solc's `abi_decode_tuple_t_string_memory_ptr` (pc 645, with the string decoder at pc 560) and the
copy of the argument into memory (pc 175).  Each of its five revert checks (head too short or
negative, offset past `2^64 − 1`, length word past the call data, length past `2^64 − 1`, payload
past the call data) is matched with the Stele decoder's rejection of the same call data
(`decodeCalldata_set_none_*`); on success the bytecode is at the storage write (pc 1350) with the
string's length at `0x80` and its bytes from `0xa0`.
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.StringStoreLite.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The decoder's length check operand: `end − head` as `(4 + (size − 4)) − 4`. -/
theorem setLenWord (s : U256) : ((4 : U256) + (s - 4)) - 4 = sub s 4 := by
  rw [sub_eq_sub]; bv_omega

theorem setEndWord (s : U256) : (4 : U256) + (s - 4) = s := by bv_omega

/-- The string's start in call data: `4 + offset`. -/
abbrev setStart (cd : ByteArray) : U256 := (4 : U256) + calldataWord cd 4

/-- The string's length word. -/
abbrev setLen (cd : ByteArray) : U256 := loadWord cd (setStart cd).toNat 32

/-- The string's payload start in call data. -/
abbrev setPtr (cd : ByteArray) : U256 := setStart cd + 32

/-- The memory after the copy of the argument (pc 175): free pointer, length at `0x80`, payload
    from `0xa0`, a zero word after it. -/
abbrev setMem (cd : ByteArray) : ByteArray :=
  writeWord (memoryWrite (grow (solcBytesReturnLengthMem (setLen cd))
      [((32 : U256) + 128, setLen cd)]) ((32 : U256) + 128).toNat
      ⟨(bufferRead cd (setPtr cd).toNat (setLen cd).toNat).toArray⟩)
    (((32 : U256) + 128) + setLen cd) 0

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {state : TransactionState}
  {substate : Substate}
include hF

/-- Hypotheses of the `set` arm. -/
structure SetArm (msg : Message fork) (g : Nat) : Prop where
  code : msg.code = stringStoreLiteBytecode
  gas : g ≤ msg.gas
  value : msg.value = 0
  sz4 : 4 ≤ msg.data.size
  size : msg.data.size < 2 ^ 256
  sel : (stringStoreLiteSelBytes 0 == msg.data.extract 0 4) = true

omit hF in
theorem SetArm.sz {msg : Message fork} {g : Nat} (h : SetArm msg g) : msg.data.size < 2 ^ 256 :=
  h.size

/-- At the decoder's head check (pc 645). -/
theorem setTo645 (ha : SetArm msg g) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 645
      [4, (4 : U256) + (BitVec.ofNat 256 msg.data.size - 4), 88, 93, solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := sslX_dispSet hF (state := state) (substate := substate) ha.code ha.gas ha.value
    ha.sz4 ha.size ha.sel
  ⟨_, ssl_block_67 hF (by simp) h⟩

/-- The head check fails (`size − 4` short of a word, or negative): revert. -/
theorem setX_headFail (ha : SetArm msg g)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := setTo645 hF (state := state) (substate := substate) ha
  ssl_block_540 hF (by simp) (ssl_block_659 hF (by simp)
    (ssl_block_645_fallthrough hF (by simp) (by rw [setLenWord, hslt]; decide) h))

/-- Past the head check, at the offset check (pc 667). -/
theorem setTo667 (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 667
      [0, 0, 4, (4 : U256) + (BitVec.ofNat 256 msg.data.size - 4), 88, 93, solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := setTo645 hF (state := state) (substate := substate) ha
  ⟨_, ssl_block_645_taken hF (by simp)
    (by rw [setLenWord, solcDecodeLenCheckOk_4_32 hsz36 hbig ha.size, isZero_zero]; decide) h⟩

omit hF in
theorem offWord (cd : ByteArray) : loadWord cd ((4 : U256) + 0).toNat 32 = calldataWord cd 4 := rfl

/-- The offset is past `2^64 − 1`: revert. -/
theorem setX_offsetHuge (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ABI.solcMaxU64 < (calldataWord msg.data 4).toNat) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := setTo667 hF (state := state) (substate := substate) ha hsz36 hbig
  ssl_block_544 hF (by simp) (ssl_block_688 hF (by simp)
    (ssl_block_667_fallthrough hF (by simp) (by
      rw [offWord, ugt_one (by rw [show (0xffffffffffffffff : U256).toNat = ABI.solcMaxU64 by decide]; exact hoff)]
      decide) h))

/-- Past the offset check, at the length-word check (pc 560). -/
theorem setTo560 (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 560
      [setStart msg.data, BitVec.ofNat 256 msg.data.size, 708, calldataWord msg.data 4, 0, 0, 4,
        BitVec.ofNat 256 msg.data.size, 88, 93, solcSelectorWord msg]
      solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := setTo667 hF (state := state) (substate := substate) ha hsz36 hbig
  have r := ssl_block_696 hF (by simp) (ssl_block_667_taken hF (by simp) (by
      rw [offWord, ugt_zero (by rw [show (0xffffffffffffffff : U256).toNat = ABI.solcMaxU64 by decide]; omega), isZero_zero]
      decide) h)
  simp only [ssl_block_696_stack, offWord, setEndWord] at r
  exact ⟨_, r⟩

/-- The length word lies past the call data: revert. -/
theorem setX_lengthShort (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (hslt : signedLessThan (setStart msg.data + 31) (BitVec.ofNat 256 msg.data.size) = 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := setTo560 hF (state := state) (substate := substate) ha hsz36 hbig hoff
  ssl_block_548 hF (by simp) (ssl_block_573 hF (by simp)
    (ssl_block_560_fallthrough hF (by simp) hslt h))

/-- Past the length-word check, at the length check (pc 581). -/
theorem setTo581 (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (hslt : signedLessThan (setStart msg.data + 31) (BitVec.ofNat 256 msg.data.size) = 1) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 581
      [0, 0, setStart msg.data, BitVec.ofNat 256 msg.data.size, 708, calldataWord msg.data 4, 0, 0,
        4, BitVec.ofNat 256 msg.data.size, 88, 93, solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := setTo560 hF (state := state) (substate := substate) ha hsz36 hbig hoff
  ⟨_, ssl_block_560_taken hF (by simp) (by rw [hslt]; decide) h⟩

/-- The length is past `2^64 − 1`: revert. -/
theorem setX_lengthHuge (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (hslt : signedLessThan (setStart msg.data + 31) (BitVec.ofNat 256 msg.data.size) = 1)
    (hlen : greaterThan (setLen msg.data) 0xffffffffffffffff = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := setTo581 hF (state := state) (substate := substate) ha hsz36 hbig hoff hslt
  ssl_block_552 hF (by simp) (ssl_block_602 hF (by simp)
    (ssl_block_581_fallthrough hF (by simp) (by rw [hlen]; decide) h))

/-- Past the length check, at the payload check (pc 610). -/
theorem setTo610 (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (hslt : signedLessThan (setStart msg.data + 31) (BitVec.ofNat 256 msg.data.size) = 1)
    (hlen : greaterThan (setLen msg.data) 0xffffffffffffffff = 0) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 610
      [setLen msg.data, 0, setStart msg.data, BitVec.ofNat 256 msg.data.size, 708,
        calldataWord msg.data 4, 0, 0, 4, BitVec.ofNat 256 msg.data.size, 88, 93,
        solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := setTo581 hF (state := state) (substate := substate) ha hsz36 hbig hoff hslt
  ⟨_, ssl_block_581_taken hF (by simp) (by rw [hlen, isZero_zero]; decide) h⟩

/-- The payload runs past the call data: revert. -/
theorem setX_payloadShort (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (hslt : signedLessThan (setStart msg.data + 31) (BitVec.ofNat 256 msg.data.size) = 1)
    (hlen : greaterThan (setLen msg.data) 0xffffffffffffffff = 0)
    (hpay : greaterThan ((setStart msg.data + 32) + setLen msg.data * 1)
      (BitVec.ofNat 256 msg.data.size) = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := setTo610 hF (state := state) (substate := substate) ha hsz36 hbig hoff hslt hlen
  ssl_block_556 hF (by simp) (ssl_block_630 hF (by simp)
    (ssl_block_610_fallthrough hF (by simp) (by rw [hpay]; decide) h))

/-- **Decoded and copied**: at the storage write (pc 1350), the string in memory. -/
theorem setTo1350 (ha : SetArm msg g) (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4)
    (hoff : ¬ ABI.solcMaxU64 < (calldataWord msg.data 4).toNat)
    (hslt : signedLessThan (setStart msg.data + 31) (BitVec.ofNat 256 msg.data.size) = 1)
    (hlen : greaterThan (setLen msg.data) 0xffffffffffffffff = 0)
    (hpay : greaterThan ((setStart msg.data + 32) + setLen msg.data * 1)
      (BitVec.ofNat 256 msg.data.size) = 0) :
    ∃ C, RD fork stringStoreLiteBytecode msg g (startFrame msg state substate g) 1350
      [0, 128, 261, 0, 128, 0, setLen msg.data, setPtr msg.data, 93, solcSelectorWord msg]
      (setMem msg.data) .empty state C := by
  obtain ⟨_, h⟩ := setTo610 hF (state := state) (substate := substate) ha hsz36 hbig hoff hslt hlen
  have r638 := ssl_block_610_taken hF (by simp) (by rw [hpay, isZero_zero]; decide) h
  have r708 := ssl_block_638 hF (by jump_dest) r638
  have r88 := ssl_block_708 hF (by jump_dest) r708
  have r175 := ssl_block_88 hF (by simp) r88
  have r247 := ssl_block_175 hF (by simp) solcFreePtrMem_holds64 r175
  exact ⟨_, ssl_block_247 hF (by simp) r247⟩

end Runs

end StringStoreLite
