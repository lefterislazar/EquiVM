import Reasoning.ABI
import Reasoning.Memory
import Reasoning.Reach
import Reasoning.MemCascade

variable {fork : Fork}

/-!
# Solc — reusable boilerplate shared by every solc-compiled contract

Solidity's compiler emits the same code shapes in every contract; this file proves them once,
generically, so per-contract proofs only instantiate them.  Contents:

- the **4-byte selector dispatch** (selector word, big-endian decode, the generic dispatch lemma,
  the dispatcher scaffold and one-level binary dispatch);
- ABI decoder length checks for calldata and returndata tuples;
- the recurring memory shapes: free-memory-pointer store, `Error(string)` revert memory, mapping
  scratch memory, dynamic bytes/string return and calldata-copy memory;
- the 160-bit **address-cleanup mask** and its canonicality facts;
- getter thunks, mapping getter/store routines, reentrancy-lock prefixes, checked-arithmetic
  success tails, boolean-success continuations, event-log suffixes, one-word return wrappers;
- high-level external-call combinators (EXTCODESIZE guard, call-success guard, STATICCALL).

Everything in this file is contract-agnostic.
-/

namespace Reasoning.Theory

open ABI EthLib.Base EthLib.Execution.Evm Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds holds_memoryWrite size_bufferRead)
open EthLib.Execution.State (TransactionState)

/-! ## Selector word -/

/-- The 4-byte selector word computed by solc's `CALLDATALOAD(0); SHR 224` sequence. -/
abbrev solcSelectorWord (msg : Message fork) : U256 :=
  bitwiseShr (224 : U256) (calldataWord msg.data 0)

/-- The selector word is the big-endian number of the first four bytes of call data. -/
theorem solcSelectorWord_eq (msg : Message fork) :
    solcSelectorWord msg = BitVec.ofNat 256 (ByteOrder.ofBE (bufferRead msg.data 0 4)) :=
  selector_loadWord msg.data

/-- Four bytes of call data that are the selector's bytes make the selector word that number. -/
theorem solcSelectorWord_eq_of_bytes (msg : Message fork) (hsz : 4 ≤ msg.data.size)
    {sel : U256} {bytes : List UInt8} (hbytes : msg.data.data.toList.take 4 = bytes)
    (hsel : ByteOrder.ofBE bytes = sel.toNat) :
    solcSelectorWord msg = sel := by
  rw [solcSelectorWord_eq]
  have hb : msg.data = ⟨msg.data.data.toList.toArray⟩ := by simp
  rw [hb, bufferRead_of_le (by simpa using hsz)]
  simp only [List.drop_zero, List.toList_toArray]
  rw [hbytes, hsel]
  simp

/-! ## Solc ABI decoder length checks

Solc's ABI decoders check static calldata/returndata availability with a signed comparison of the
form `SLT(dataEnd - headStart, neededBytes)`.  These lemmas expose that compiler pattern directly,
so contract proofs do not need to spell out the `U256`/`Nat` subtraction bridge.
-/

/-- The solc decoder length check passes when `head + need ≤ size` and the length word is below the
    signed boundary. -/
theorem solcDecodeLenCheckOk {sz : Nat} {head need : U256}
    (hlen : head.toNat + need.toNat ≤ sz)
    (hhi : sz < 2 ^ 255 + head.toNat)
    (hsz : sz < 2 ^ 256)
    (hneed : need.toNat < 2 ^ 255) :
    signedLessThan (sub (BitVec.ofNat 256 sz) head) need = (0 : U256) := by
  rw [← u256_ofNat_toNat need]
  apply slt_lit_zero hneed
  · rw [sub_eq_sub, usub_ofNat_word_toNat (by omega : head.toNat ≤ sz) hsz]
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hlen)
  · rw [sub_eq_sub, usub_ofNat_word_toNat (by omega : head.toNat ≤ sz) hsz]
    exact Nat.sub_lt_right_of_lt_add (by omega : head.toNat ≤ sz) hhi

/-- Unsigned variant of `solcDecodeLenCheckOk`, for compiler guards emitted as `LT`. -/
theorem solcDecodeLenCheckOkUnsigned {sz : Nat} {head need : U256}
    (hlen : head.toNat + need.toNat ≤ sz)
    (hsz : sz < 2 ^ 256) :
    lessThan (sub (BitVec.ofNat 256 sz) head) need = (0 : U256) := by
  apply ult_zero
  rw [sub_eq_sub, usub_ofNat_word_toNat (by omega : head.toNat ≤ sz) hsz]
  exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hlen)

/-- The solc decoder length check fails in the ordinary short-buffer case:
    `head ≤ size < head + need`. -/
theorem solcDecodeLenCheckShort {sz : Nat} {head need : U256}
    (hhead : head.toNat ≤ sz)
    (hshort : sz < head.toNat + need.toNat)
    (hsz : sz < 2 ^ 256)
    (hneed : need.toNat < 2 ^ 255) :
    signedLessThan (sub (BitVec.ofNat 256 sz) head) need = (1 : U256) := by
  rw [← u256_ofNat_toNat need]
  apply slt_lit_one_low hneed
  rw [sub_eq_sub, usub_ofNat_word_toNat hhead hsz]
  exact Nat.sub_lt_right_of_lt_add hhead (by simpa [Nat.add_comm] using hshort)

/-- The solc decoder length check also fails when `size - head` has the sign bit set. -/
theorem solcDecodeLenCheckHuge {sz : Nat} {head need : U256}
    (hbig : 2 ^ 255 + head.toNat ≤ sz)
    (hsz : sz < 2 ^ 256)
    (hneed : need.toNat < 2 ^ 255) :
    signedLessThan (sub (BitVec.ofNat 256 sz) head) need = (1 : U256) := by
  rw [← u256_ofNat_toNat need]
  apply slt_lit_one_high hneed
  rw [sub_eq_sub, usub_ofNat_word_toNat (by omega : head.toNat ≤ sz) hsz]
  exact Nat.le_sub_of_add_le hbig

/-! ### Static calldata tuple length checks

External function calldata has a 4-byte selector followed by ABI words.  A static tuple of
`words` ABI words needs `32 * words` bytes after the selector.
-/

theorem solcCalldataStaticLenCheckOk {sz words : Nat}
    (hlen : 4 + 32 * words ≤ sz)
    (hhi : sz < 2 ^ 255 + 4)
    (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (BitVec.ofNat 256 (32 * words)) = (0 : U256) := by
  have hneed : 32 * words < 2 ^ 255 := by omega
  have h4 : ((4 : U256).toNat = 4) := by decide
  have hneedNat : (BitVec.ofNat 256 (32 * words)).toNat = 32 * words :=
    ulit_toNat' _ (lt_size_of_lt_sign hneed)
  exact solcDecodeLenCheckOk
    (head := (4 : U256)) (need := BitVec.ofNat 256 (32 * words))
    (by rw [h4, hneedNat]; exact hlen)
    (by simpa [h4] using hhi)
    hsz
    (by rw [hneedNat]; exact hneed)

theorem solcCalldataStaticLenCheckShort {sz words : Nat}
    (hhead : 4 ≤ sz)
    (hshort : sz < 4 + 32 * words)
    (hsz : sz < 2 ^ 256)
    (hneed : 32 * words < 2 ^ 255) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (BitVec.ofNat 256 (32 * words)) = (1 : U256) := by
  have h4 : ((4 : U256).toNat = 4) := by decide
  have hneedNat : (BitVec.ofNat 256 (32 * words)).toNat = 32 * words :=
    ulit_toNat' _ (lt_size_of_lt_sign hneed)
  exact solcDecodeLenCheckShort
    (head := (4 : U256)) (need := BitVec.ofNat 256 (32 * words))
    (by rw [h4]; exact hhead)
    (by rw [h4, hneedNat]; exact hshort)
    hsz
    (by rw [hneedNat]; exact hneed)

theorem solcCalldataStaticLenCheckHuge {sz words : Nat}
    (hbig : 2 ^ 255 + 4 ≤ sz)
    (hsz : sz < 2 ^ 256)
    (hneed : 32 * words < 2 ^ 255) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (BitVec.ofNat 256 (32 * words)) = (1 : U256) := by
  have h4 : ((4 : U256).toNat = 4) := by decide
  have hneedNat : (BitVec.ofNat 256 (32 * words)).toNat = 32 * words :=
    ulit_toNat' _ (lt_size_of_lt_sign hneed)
  exact solcDecodeLenCheckHuge
    (head := (4 : U256)) (need := BitVec.ofNat 256 (32 * words))
    (by simpa [h4] using hbig)
    hsz
    (by rw [hneedNat]; exact hneed)

/-! ### Common solc ABI calldata specializations

These are the usual external-call decoder checks after the 4-byte selector: one static word needs
`32` bytes and two static words need `64` bytes.
-/

theorem solcDecodeLenCheckOk_4_32 {sz : Nat}
    (hlen : 36 ≤ sz) (hhi : sz < 2 ^ 255 + 4) (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (32 : U256) = (0 : U256) := by
  exact solcCalldataStaticLenCheckOk (words := 1) (by simpa using hlen) hhi hsz

theorem solcDecodeLenCheckShort_4_32 {sz : Nat}
    (hhead : 4 ≤ sz) (hshort : sz < 36) (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (32 : U256) = (1 : U256) := by
  exact solcCalldataStaticLenCheckShort (words := 1) hhead (by simpa using hshort) hsz
    (by norm_num)

theorem solcDecodeLenCheckHuge_4_32 {sz : Nat}
    (hbig : 2 ^ 255 + 4 ≤ sz) (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (32 : U256) = (1 : U256) := by
  exact solcCalldataStaticLenCheckHuge (words := 1) hbig hsz (by norm_num)

theorem solcDecodeLenCheckOk_4_64 {sz : Nat}
    (hlen : 68 ≤ sz) (hhi : sz < 2 ^ 255 + 4) (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (64 : U256) = (0 : U256) := by
  exact solcCalldataStaticLenCheckOk (words := 2) (by simpa using hlen) hhi hsz

theorem solcDecodeLenCheckShort_4_64 {sz : Nat}
    (hhead : 4 ≤ sz) (hshort : sz < 68) (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (64 : U256) = (1 : U256) := by
  exact solcCalldataStaticLenCheckShort (words := 2) hhead (by simpa using hshort) hsz
    (by norm_num)

theorem solcDecodeLenCheckHuge_4_64 {sz : Nat}
    (hbig : 2 ^ 255 + 4 ≤ sz) (hsz : sz < 2 ^ 256) :
    signedLessThan (sub (BitVec.ofNat 256 sz) (4 : U256)) (64 : U256) = (1 : U256) := by
  exact solcCalldataStaticLenCheckHuge (words := 2) hbig hsz (by norm_num)

/-! ### Static returndata tuple length checks -/

theorem solcReturnStaticLenCheckOk {base len words : Nat}
    (hlen : 32 * words ≤ len)
    (hhi : len < 2 ^ 255)
    (hbase : base < 2 ^ 256)
    (hadd : base + len < 2 ^ 256) :
    signedLessThan
      (sub (add (BitVec.ofNat 256 base) (BitVec.ofNat 256 len)) (BitVec.ofNat 256 base))
      (BitVec.ofNat 256 (32 * words)) = (0 : U256) := by
  have hneed : 32 * words < 2 ^ 255 := lt_of_le_of_lt hlen hhi
  have hsub :
      sub (add (BitVec.ofNat 256 base) (BitVec.ofNat 256 len)) (BitVec.ofNat 256 base)
        = BitVec.ofNat 256 len :=
    usub_uadd_lit_cancel_mod
  rw [hsub, slt_ofNat_lit_zero hneed hlen hhi]

theorem solcReturnStaticLenCheckShort {base len words : Nat}
    (hshort : len < 32 * words)
    (hbase : base < 2 ^ 256)
    (hadd : base + len < 2 ^ 256)
    (hneed : 32 * words < 2 ^ 255) :
    signedLessThan
      (sub (add (BitVec.ofNat 256 base) (BitVec.ofNat 256 len)) (BitVec.ofNat 256 base))
      (BitVec.ofNat 256 (32 * words)) = (1 : U256) := by
  have hhi : len < 2 ^ 255 := lt_trans hshort hneed
  have hsub :
      sub (add (BitVec.ofNat 256 base) (BitVec.ofNat 256 len)) (BitVec.ofNat 256 base)
        = BitVec.ofNat 256 len :=
    usub_uadd_lit_cancel_mod
  rw [hsub, slt_ofNat_lit_one_low hneed hshort]

theorem solcReturnStaticLenCheckHuge {base len words : Nat}
    (hhi : 2 ^ 255 ≤ len)
    (hlo : len < 2 ^ 256)
    (hbase : base < 2 ^ 256)
    (hneed : 32 * words < 2 ^ 255) :
    signedLessThan
      (sub (add (BitVec.ofNat 256 base) (BitVec.ofNat 256 len)) (BitVec.ofNat 256 base))
      (BitVec.ofNat 256 (32 * words)) = (1 : U256) := by
  have hsub :
      sub (add (BitVec.ofNat 256 base) (BitVec.ofNat 256 len)) (BitVec.ofNat 256 base)
        = BitVec.ofNat 256 len :=
    usub_uadd_lit_cancel_mod
  rw [hsub]
  apply slt_lit_one_high hneed
  rw [ulit_toNat' len hlo]
  exact hhi

/-! ### Common solc ABI returndata specialization -/

theorem solcDecodeEndLenCheckOk_128_32 {len : Nat}
    (hlen : 32 ≤ len) (hhi : len < 2 ^ 255) :
    signedLessThan (sub (add (128 : U256) (BitVec.ofNat 256 len)) (128 : U256)) (32 : U256)
      = (0 : U256) := by
  exact solcReturnStaticLenCheckOk (base := 128) (words := 1) (by simpa using hlen) hhi
    (by norm_num)
    (by
      have hcap : (2 : Nat) ^ 255 + 128 < 2 ^ 256 := by norm_num
      omega)

theorem solcDecodeEndLenCheckShort_128_32 {len : Nat} (hshort : len < 32) :
    signedLessThan (sub (add (128 : U256) (BitVec.ofNat 256 len)) (128 : U256)) (32 : U256)
      = (1 : U256) := by
  exact solcReturnStaticLenCheckShort (base := 128) (words := 1) (by simpa using hshort)
    (by norm_num)
    (by
      have hcap : (2 : Nat) ^ 255 + 128 < 2 ^ 256 := by norm_num
      omega)
    (by norm_num)

theorem solcDecodeEndLenCheckHuge_128_32 {len : Nat}
    (hhi : 2 ^ 255 ≤ len) (hlo : len < 2 ^ 256) :
    signedLessThan (sub (add (128 : U256) (BitVec.ofNat 256 len)) (128 : U256)) (32 : U256)
      = (1 : U256) := by
  exact solcReturnStaticLenCheckHuge (base := 128) (words := 1) hhi
    hlo
    (by norm_num)
    (by norm_num)

/-! ## The free-memory-pointer memory

Every solc contract opens with `PUSH1 0x80; PUSH1 0x40; MSTORE`, storing the initial free pointer
`0x80` at `0x40`.  Every memory below is built by MSTOREs from this one, so it is a multiple of 32
bytes long and is described by the words it holds (`Holds mem a (wordBytes v)`); `Holds.mload`
turns a held word into the value an MLOAD pushes. -/

/-- Memory after solc stores the free pointer `0x80` at `0x40`. -/
def solcFreePtrMem : ByteArray := writeWord .empty 64 128

theorem solcFreePtrMem_size : solcFreePtrMem.size = 96 := by
  rw [solcFreePtrMem, size_writeWord rfl]; decide

theorem solcFreePtrMem_mod : solcFreePtrMem.size % 32 = 0 := by rw [solcFreePtrMem_size]

/-- The free-pointer memory holds `0x80` at `0x40`. -/
theorem solcFreePtrMem_holds64 : Holds solcFreePtrMem 64 (wordBytes 128) :=
  holds_writeWord rfl 64 128

/-- `MLOAD 0x40` over the initial solc free-pointer memory pushes `0x80`. -/
theorem solcFreePtrMem_mload64 :
    loadWord (memoryReadBytes (grow solcFreePtrMem [(64, 32)]) (64 : U256).toNat 32) 0 32 = 128 :=
  solcFreePtrMem_holds64.mload

/-- Memory after solc stores a 32-byte return word `val` at `0x80`, over the free-pointer memory —
    the shape every solc ABI-encoder's epilogue produces (its `RETURN`s `mem[0x80 .. 0xa0] = val`). -/
def solcReturnMem (val : U256) : ByteArray := writeWord solcFreePtrMem 128 val

theorem solcReturnMem_size (val : U256) : (solcReturnMem val).size = 160 := by
  rw [solcReturnMem, size_writeWord solcFreePtrMem_mod, solcFreePtrMem_size]; decide

theorem solcReturnMem_mod (val : U256) : (solcReturnMem val).size % 32 = 0 := by
  rw [solcReturnMem_size]

theorem solcReturnMem_holds64 (val : U256) : Holds (solcReturnMem val) 64 (wordBytes 128) :=
  solcFreePtrMem_holds64.writeWord solcFreePtrMem_mod val (by simp)

theorem solcReturnMem_holds128 (val : U256) : Holds (solcReturnMem val) 128 (wordBytes val) :=
  holds_writeWord solcFreePtrMem_mod 128 val

/-- `MLOAD 0x40` over solc return memory still pushes the free pointer `0x80`. -/
theorem solcReturnMem_mload64 (val : U256) :
    loadWord (memoryReadBytes (grow (solcReturnMem val) [(64, 32)]) (64 : U256).toNat 32) 0 32
      = 128 :=
  (solcReturnMem_holds64 val).mload

/-- RETURN of the 32 bytes at `0x80` returns the word. -/
theorem solcReturnMem_output (val : U256) :
    memoryReadBytes (grow (solcReturnMem val) [(128, 32)]) (128 : U256).toNat (32 : U256).toNat
      = wordBytes val := by
  have h := solcReturnMem_holds128 val
  rw [h.grow_word]; simpa using h.2

/-! ## `Error(string)` revert memory

`revert("...")` with a string of at most 32 bytes: the selector of `Error(string)` at `0x80`, the
offset `0x20` at `0x84`, the length at `0xa4` and the string's word at `0xc4`.  The writes after the
first one overlap it, so only the free pointer and the last three words are held. -/

def solcErrorStringSelector : U256 := bitwiseShl 229 4594637

def solcErrorStringMem0 (mem : ByteArray) : ByteArray := writeWord mem 128 solcErrorStringSelector

def solcErrorStringMem1 (mem : ByteArray) : ByteArray := writeWord (solcErrorStringMem0 mem) 132 32

def solcErrorStringMem2 (len : U256) (mem : ByteArray) : ByteArray :=
  writeWord (solcErrorStringMem1 mem) 164 len

def solcErrorStringMem3 (len word : U256) (mem : ByteArray) : ByteArray :=
  writeWord (solcErrorStringMem2 len mem) 196 word

section ErrorString

variable {mem : ByteArray} (hmod : mem.size % 32 = 0)
include hmod

theorem solcErrorStringMem0_mod : (solcErrorStringMem0 mem).size % 32 = 0 :=
  size_writeWord_mod hmod _ _

theorem solcErrorStringMem1_mod : (solcErrorStringMem1 mem).size % 32 = 0 :=
  size_writeWord_mod (solcErrorStringMem0_mod hmod) _ _

theorem solcErrorStringMem2_mod (len : U256) : (solcErrorStringMem2 len mem).size % 32 = 0 :=
  size_writeWord_mod (solcErrorStringMem1_mod hmod) _ _

theorem solcErrorStringMem3_mod (len word : U256) :
    (solcErrorStringMem3 len word mem).size % 32 = 0 :=
  size_writeWord_mod (solcErrorStringMem2_mod hmod len) _ _

/-- From a memory of at most 256 bytes, the revert memory is 256 bytes long. -/
theorem solcErrorStringMem3_size (len word : U256) (hle : mem.size ≤ 256) :
    (solcErrorStringMem3 len word mem).size = 256 := by
  rw [solcErrorStringMem3, size_writeWord (solcErrorStringMem2_mod hmod len), solcErrorStringMem2,
    size_writeWord (solcErrorStringMem1_mod hmod), solcErrorStringMem1,
    size_writeWord (solcErrorStringMem0_mod hmod), solcErrorStringMem0, size_writeWord hmod]
  simp only [show (128 : U256).toNat = 128 from rfl, show (132 : U256).toNat = 132 from rfl,
    show (164 : U256).toNat = 164 from rfl, show (196 : U256).toNat = 196 from rfl,
    show ceil32 (128 + 32) = 160 from rfl, show ceil32 (132 + 32) = 192 from rfl,
    show ceil32 (164 + 32) = 224 from rfl, show ceil32 (196 + 32) = 256 from rfl]
  omega

/-- The revert memory keeps the free pointer. -/
theorem solcErrorStringMem3_holds64 (len word : U256) (hfp : Holds mem 64 (wordBytes 128)) :
    Holds (solcErrorStringMem3 len word mem) 64 (wordBytes 128) :=
  (((hfp.writeWord hmod _ (by simp)).writeWord (solcErrorStringMem0_mod hmod) _
    (by simp)).writeWord (solcErrorStringMem1_mod hmod) _ (by simp)).writeWord
    (solcErrorStringMem2_mod hmod len) _ (by simp)

theorem solcErrorStringMem3_mload64 (len word : U256) (hfp : Holds mem 64 (wordBytes 128)) :
    loadWord (memoryReadBytes (grow (solcErrorStringMem3 len word mem) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = 128 :=
  (solcErrorStringMem3_holds64 hmod len word hfp).mload

theorem solcErrorStringMem3_holds132 (len word : U256) :
    Holds (solcErrorStringMem3 len word mem) 132 (wordBytes 32) :=
  ((holds_writeWord (solcErrorStringMem0_mod hmod) 132 32).writeWord
    (solcErrorStringMem1_mod hmod) _ (by simp)).writeWord
    (solcErrorStringMem2_mod hmod len) _ (by simp)

theorem solcErrorStringMem3_holds164 (len word : U256) :
    Holds (solcErrorStringMem3 len word mem) 164 (wordBytes len) :=
  (holds_writeWord (solcErrorStringMem1_mod hmod) 164 len).writeWord
    (solcErrorStringMem2_mod hmod len) _ (by simp)

theorem solcErrorStringMem3_holds196 (len word : U256) :
    Holds (solcErrorStringMem3 len word mem) 196 (wordBytes word) :=
  holds_writeWord (solcErrorStringMem2_mod hmod len) 196 word

end ErrorString

/-! ## Mapping scratch memory

A mapping read stores the mapping's slot at `0x20` and the key at `0`, then hashes the 64 bytes.
-/

def solcMappingBaseSlotMem (baseSlot : U256) : ByteArray := writeWord solcFreePtrMem 32 baseSlot

def solcMappingHashMem (baseSlot key : U256) : ByteArray :=
  writeWord (solcMappingBaseSlotMem baseSlot) 0 key

theorem solcMappingBaseSlotMem_size (baseSlot : U256) :
    (solcMappingBaseSlotMem baseSlot).size = 96 := by
  rw [solcMappingBaseSlotMem, size_writeWord solcFreePtrMem_mod, solcFreePtrMem_size]; decide

theorem solcMappingBaseSlotMem_mod (baseSlot : U256) :
    (solcMappingBaseSlotMem baseSlot).size % 32 = 0 := by rw [solcMappingBaseSlotMem_size]

theorem solcMappingHashMem_size (baseSlot key : U256) :
    (solcMappingHashMem baseSlot key).size = 96 := by
  rw [solcMappingHashMem, size_writeWord (solcMappingBaseSlotMem_mod baseSlot),
    solcMappingBaseSlotMem_size]; decide

theorem solcMappingHashMem_mod (baseSlot key : U256) :
    (solcMappingHashMem baseSlot key).size % 32 = 0 := by rw [solcMappingHashMem_size]

theorem solcMappingBaseSlotMem_holds64 (baseSlot : U256) :
    Holds (solcMappingBaseSlotMem baseSlot) 64 (wordBytes 128) :=
  solcFreePtrMem_holds64.writeWord solcFreePtrMem_mod _ (by simp)

theorem solcMappingHashMem_holds0 (baseSlot key : U256) :
    Holds (solcMappingHashMem baseSlot key) 0 (wordBytes key) :=
  holds_writeWord (solcMappingBaseSlotMem_mod baseSlot) 0 key

theorem solcMappingHashMem_holds32 (baseSlot key : U256) :
    Holds (solcMappingHashMem baseSlot key) 32 (wordBytes baseSlot) :=
  (holds_writeWord solcFreePtrMem_mod 32 baseSlot).writeWord
    (solcMappingBaseSlotMem_mod baseSlot) _ (by simp)

theorem solcMappingHashMem_holds64 (baseSlot key : U256) :
    Holds (solcMappingHashMem baseSlot key) 64 (wordBytes 128) :=
  (solcMappingBaseSlotMem_holds64 baseSlot).writeWord (solcMappingBaseSlotMem_mod baseSlot) _
    (by simp)

theorem solcMappingHashMem_mload64 (baseSlot key : U256) :
    loadWord (memoryReadBytes (grow (solcMappingHashMem baseSlot key) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = 128 :=
  (solcMappingHashMem_holds64 baseSlot key).mload

/-- The 64 bytes hashed are the key's bytes then the slot's. -/
theorem solcMappingHashMem_holds0_64 (baseSlot key : U256) :
    Holds (solcMappingHashMem baseSlot key) 0 (wordBytes key ++ wordBytes baseSlot) :=
  (solcMappingHashMem_holds0 baseSlot key).append
    (by rw [size_wordBytes]; exact solcMappingHashMem_holds32 baseSlot key)

/-- The storage slot of `mapping[key]` for a mapping at `baseSlot`. -/
def solcMappingSlot (baseSlot key : U256) : U256 := keccak (wordBytes key ++ wordBytes baseSlot)

/-- A held 64-byte range at 0 is what `KECCAK256(0, 64)` hashes, and it grows nothing. -/
theorem keccak_holds0_64 {mem bytes : ByteArray} (h : Holds mem 0 bytes) (hsz : bytes.size = 64) :
    grow mem [(0, 64)] = mem ∧
      keccak (memoryReadBytes (grow mem [(0, 64)]) (0 : U256).toNat (64 : U256).toNat)
        = keccak bytes := by
  have hle := h.1
  rw [hsz] at hle
  have hg : grow mem [(0, 64)] = mem := grow_of_le (by simpa using hle)
  refine ⟨hg, ?_⟩
  rw [hg]; have := h.2; rw [hsz] at this; simp [this]

theorem solcMappingKeccakSlot (baseSlot key : U256) :
    keccak (memoryReadBytes (grow (solcMappingHashMem baseSlot key) [(0, 64)]) (0 : U256).toNat
      (64 : U256).toNat) = solcMappingSlot baseSlot key :=
  (keccak_holds0_64 (solcMappingHashMem_holds0_64 baseSlot key) (by simp)).2

theorem solcMappingHashMem_grow64 (baseSlot key : U256) :
    grow (solcMappingHashMem baseSlot key) [(0, 64)] = solcMappingHashMem baseSlot key :=
  (keccak_holds0_64 (solcMappingHashMem_holds0_64 baseSlot key) (by simp)).1

def solcNestedMappingOuterBaseMem (baseSlot owner : U256) : ByteArray :=
  writeWord (solcMappingHashMem baseSlot owner) 32 (solcMappingSlot baseSlot owner)

def solcNestedMappingHashMem (baseSlot owner spender : U256) : ByteArray :=
  writeWord (solcNestedMappingOuterBaseMem baseSlot owner) 0 spender

theorem solcNestedMappingOuterBaseMem_size (baseSlot owner : U256) :
    (solcNestedMappingOuterBaseMem baseSlot owner).size = 96 := by
  rw [solcNestedMappingOuterBaseMem, size_writeWord (solcMappingHashMem_mod _ _),
    solcMappingHashMem_size]; decide

theorem solcNestedMappingOuterBaseMem_mod (baseSlot owner : U256) :
    (solcNestedMappingOuterBaseMem baseSlot owner).size % 32 = 0 := by
  rw [solcNestedMappingOuterBaseMem_size]

theorem solcNestedMappingHashMem_size (baseSlot owner spender : U256) :
    (solcNestedMappingHashMem baseSlot owner spender).size = 96 := by
  rw [solcNestedMappingHashMem, size_writeWord (solcNestedMappingOuterBaseMem_mod _ _),
    solcNestedMappingOuterBaseMem_size]; decide

theorem solcNestedMappingHashMem_mod (baseSlot owner spender : U256) :
    (solcNestedMappingHashMem baseSlot owner spender).size % 32 = 0 := by
  rw [solcNestedMappingHashMem_size]

theorem solcNestedMappingHashMem_holds64 (baseSlot owner spender : U256) :
    Holds (solcNestedMappingHashMem baseSlot owner spender) 64 (wordBytes 128) :=
  ((solcMappingHashMem_holds64 baseSlot owner).writeWord (solcMappingHashMem_mod _ _) _
    (by simp)).writeWord (solcNestedMappingOuterBaseMem_mod _ _) _ (by simp)

theorem solcNestedMappingHashMem_mload64 (baseSlot owner spender : U256) :
    loadWord (memoryReadBytes (grow (solcNestedMappingHashMem baseSlot owner spender) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = 128 :=
  (solcNestedMappingHashMem_holds64 baseSlot owner spender).mload

theorem solcNestedMappingHashMem_holds0_64 (baseSlot owner spender : U256) :
    Holds (solcNestedMappingHashMem baseSlot owner spender) 0
      (wordBytes spender ++ wordBytes (solcMappingSlot baseSlot owner)) :=
  (holds_writeWord (solcNestedMappingOuterBaseMem_mod _ _) 0 spender).append
    (by
      rw [size_wordBytes]
      exact (holds_writeWord (solcMappingHashMem_mod _ _) 32 _).writeWord
        (solcNestedMappingOuterBaseMem_mod _ _) _ (by simp))

theorem solcNestedMappingKeccakSlot (baseSlot owner spender : U256) :
    keccak (memoryReadBytes (grow (solcNestedMappingHashMem baseSlot owner spender) [(0, 64)])
      (0 : U256).toNat (64 : U256).toNat)
      = solcMappingSlot (solcMappingSlot baseSlot owner) spender :=
  (keccak_holds0_64 (solcNestedMappingHashMem_holds0_64 baseSlot owner spender) (by simp)).2

theorem solcNestedMappingHashMem_grow64 (baseSlot owner spender : U256) :
    grow (solcNestedMappingHashMem baseSlot owner spender) [(0, 64)]
      = solcNestedMappingHashMem baseSlot owner spender :=
  (keccak_holds0_64 (solcNestedMappingHashMem_holds0_64 baseSlot owner spender) (by simp)).1

/-- A one-word return written at `0x80` over 96 bytes of scratch memory. -/
def solcScratchReturnMem (scratch : ByteArray) (val : U256) : ByteArray := writeWord scratch 128 val

theorem solcScratchReturnMem_size {scratch : ByteArray} (val : U256) (hscratch : scratch.size = 96) :
    (solcScratchReturnMem scratch val).size = 160 := by
  rw [solcScratchReturnMem, size_writeWord (by rw [hscratch]), hscratch]; decide

theorem solcScratchReturnMem_holds64 {scratch : ByteArray} (val : U256)
    (hscratch : scratch.size = 96) (hfp : Holds scratch 64 (wordBytes 128)) :
    Holds (solcScratchReturnMem scratch val) 64 (wordBytes 128) :=
  hfp.writeWord (by rw [hscratch]) _ (by simp)

theorem solcScratchReturnMem_mload64 {scratch : ByteArray} (val : U256)
    (hscratch : scratch.size = 96) (hfp : Holds scratch 64 (wordBytes 128)) :
    loadWord (memoryReadBytes (grow (solcScratchReturnMem scratch val) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = 128 :=
  (solcScratchReturnMem_holds64 val hscratch hfp).mload

theorem solcScratchReturnMem_holds128 {scratch : ByteArray} (val : U256)
    (hscratch : scratch.size = 96) :
    Holds (solcScratchReturnMem scratch val) 128 (wordBytes val) :=
  holds_writeWord (by rw [hscratch]) 128 val

/-! ## Dynamic bytes/string return memory

Returning a `bytes`/`string` of length `len`: solc bumps the free pointer by the rounded-up size,
then writes the length at `0x80` and the payload from `0xa0`; the ABI encoder then writes the
length again at `0xc0`. -/

def solcBytesReturnAllocSize (len : U256) : U256 := 32 + div (31 + len) 32 * 32

def solcBytesReturnFreePtr (len : U256) : U256 := 128 + solcBytesReturnAllocSize len

def solcBytesReturnAllocMem (len : U256) : ByteArray :=
  writeWord solcFreePtrMem 64 (solcBytesReturnFreePtr len)

def solcBytesReturnLengthMem (len : U256) : ByteArray :=
  writeWord (solcBytesReturnAllocMem len) 128 len

def solcBytesReturnPayloadMem (len payloadWord : U256) : ByteArray :=
  writeWord (solcBytesReturnLengthMem len) 160 payloadWord

def solcBytesReturnPayloadReturnMem (len payloadWord : U256) : ByteArray :=
  writeWord (solcBytesReturnPayloadMem len payloadWord) 192 len

theorem solcBytesReturnAllocMem_size (len : U256) : (solcBytesReturnAllocMem len).size = 96 := by
  rw [solcBytesReturnAllocMem, size_writeWord solcFreePtrMem_mod, solcFreePtrMem_size]; decide

theorem solcBytesReturnAllocMem_mod (len : U256) : (solcBytesReturnAllocMem len).size % 32 = 0 := by
  rw [solcBytesReturnAllocMem_size]

theorem solcBytesReturnLengthMem_size (len : U256) : (solcBytesReturnLengthMem len).size = 160 := by
  rw [solcBytesReturnLengthMem, size_writeWord (solcBytesReturnAllocMem_mod len),
    solcBytesReturnAllocMem_size]; decide

theorem solcBytesReturnLengthMem_mod (len : U256) : (solcBytesReturnLengthMem len).size % 32 = 0 := by
  rw [solcBytesReturnLengthMem_size]

theorem solcBytesReturnPayloadMem_size (len payloadWord : U256) :
    (solcBytesReturnPayloadMem len payloadWord).size = 192 := by
  rw [solcBytesReturnPayloadMem, size_writeWord (solcBytesReturnLengthMem_mod len),
    solcBytesReturnLengthMem_size]; decide

theorem solcBytesReturnPayloadMem_mod (len payloadWord : U256) :
    (solcBytesReturnPayloadMem len payloadWord).size % 32 = 0 := by
  rw [solcBytesReturnPayloadMem_size]

theorem solcBytesReturnPayloadReturnMem_size (len payloadWord : U256) :
    (solcBytesReturnPayloadReturnMem len payloadWord).size = 224 := by
  rw [solcBytesReturnPayloadReturnMem, size_writeWord (solcBytesReturnPayloadMem_mod len payloadWord),
    solcBytesReturnPayloadMem_size]; decide

theorem solcBytesReturnAllocMem_holds64 (len : U256) :
    Holds (solcBytesReturnAllocMem len) 64 (wordBytes (solcBytesReturnFreePtr len)) :=
  holds_writeWord solcFreePtrMem_mod 64 _

theorem solcBytesReturnLengthMem_holds64 (len : U256) :
    Holds (solcBytesReturnLengthMem len) 64 (wordBytes (solcBytesReturnFreePtr len)) :=
  (solcBytesReturnAllocMem_holds64 len).writeWord (solcBytesReturnAllocMem_mod len) _
    (by simp)

theorem solcBytesReturnLengthMem_holds128 (len : U256) :
    Holds (solcBytesReturnLengthMem len) 128 (wordBytes len) :=
  holds_writeWord (solcBytesReturnAllocMem_mod len) 128 len

theorem solcBytesReturnPayloadMem_holds64 (len payloadWord : U256) :
    Holds (solcBytesReturnPayloadMem len payloadWord) 64 (wordBytes (solcBytesReturnFreePtr len)) :=
  (solcBytesReturnLengthMem_holds64 len).writeWord (solcBytesReturnLengthMem_mod len) _
    (by simp)

theorem solcBytesReturnPayloadMem_holds128 (len payloadWord : U256) :
    Holds (solcBytesReturnPayloadMem len payloadWord) 128 (wordBytes len) :=
  (solcBytesReturnLengthMem_holds128 len).writeWord (solcBytesReturnLengthMem_mod len) _
    (by simp)

theorem solcBytesReturnPayloadMem_holds160 (len payloadWord : U256) :
    Holds (solcBytesReturnPayloadMem len payloadWord) 160 (wordBytes payloadWord) :=
  holds_writeWord (solcBytesReturnLengthMem_mod len) 160 payloadWord

theorem solcBytesReturnPayloadMem_mload64 (len payloadWord : U256) :
    loadWord (memoryReadBytes (grow (solcBytesReturnPayloadMem len payloadWord) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = solcBytesReturnFreePtr len :=
  (solcBytesReturnPayloadMem_holds64 len payloadWord).mload

theorem solcBytesReturnPayloadMem_mload128 (len payloadWord : U256) :
    loadWord (memoryReadBytes (grow (solcBytesReturnPayloadMem len payloadWord) [(128, 32)])
      (128 : U256).toNat 32) 0 32 = len :=
  (solcBytesReturnPayloadMem_holds128 len payloadWord).mload

theorem solcBytesReturnPayloadReturnMem_holds64 (len payloadWord : U256) :
    Holds (solcBytesReturnPayloadReturnMem len payloadWord) 64
      (wordBytes (solcBytesReturnFreePtr len)) :=
  (solcBytesReturnPayloadMem_holds64 len payloadWord).writeWord
    (solcBytesReturnPayloadMem_mod len payloadWord) _ (by simp)

theorem solcBytesReturnPayloadReturnMem_holds160 (len payloadWord : U256) :
    Holds (solcBytesReturnPayloadReturnMem len payloadWord) 160 (wordBytes payloadWord) :=
  (solcBytesReturnPayloadMem_holds160 len payloadWord).writeWord
    (solcBytesReturnPayloadMem_mod len payloadWord) _ (by simp)

theorem solcBytesReturnPayloadReturnMem_holds192 (len payloadWord : U256) :
    Holds (solcBytesReturnPayloadReturnMem len payloadWord) 192 (wordBytes len) :=
  holds_writeWord (solcBytesReturnPayloadMem_mod len payloadWord) 192 len

theorem solcBytesReturnPayloadReturnMem_mload64 (len payloadWord : U256) :
    loadWord (memoryReadBytes (grow (solcBytesReturnPayloadReturnMem len payloadWord) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = solcBytesReturnFreePtr len :=
  (solcBytesReturnPayloadReturnMem_holds64 len payloadWord).mload

/-- A short, non-empty `bytes` takes one word after its length: the free pointer becomes `0xc0`. -/
theorem solcBytesReturnFreePtr_eq_192_of_short_nonzero {len : U256}
    (hnonzero : len ≠ 0) (hlt32 : len.toNat < 32) :
    solcBytesReturnFreePtr len = 192 := by
  have hpos : 0 < len.toNat := by
    rcases Nat.eq_zero_or_pos len.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hnonzero
    · exact h
  apply BitVec.eq_of_toNat_eq
  simp only [solcBytesReturnFreePtr, solcBytesReturnAllocSize, BitVec.toNat_add, BitVec.toNat_mul,
    udiv_toNat]
  simp only [show (31 : U256).toNat = 31 from rfl, show (32 : U256).toNat = 32 from rfl,
    show (128 : U256).toNat = 128 from rfl, show (192 : U256).toNat = 192 from rfl]
  have h31 : (31 + len.toNat) % 2 ^ 256 = 31 + len.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h31]
  have hdiv : (31 + len.toNat) / 32 = 1 := by omega
  rw [hdiv]

/-! ## Dynamic bytes/string calldata copy memory

Storing a `bytes` argument: CALLDATACOPY of its `len` bytes from `payloadStart` to `0xa0`, over the
length memory, then a zero word after them for the padding. -/

/-- The payload bytes that CALLDATACOPY reads. -/
abbrev solcBytesPayload (cd : ByteArray) (len payloadStart : U256) : ByteArray :=
  ⟨(bufferRead cd payloadStart.toNat len.toNat).toArray⟩

def solcBytesSetCalldataMem (cd : ByteArray) (len payloadStart : U256) : ByteArray :=
  memoryWrite (grow (solcBytesReturnLengthMem len) [(160, len)]) (160 : U256).toNat
    (solcBytesPayload cd len payloadStart)

def solcBytesSetPaddedMem (cd : ByteArray) (len payloadStart : U256) : ByteArray :=
  writeWord (solcBytesSetCalldataMem cd len payloadStart) (160 + len) 0

section BytesSet

variable (cd : ByteArray) {len : U256} (payloadStart : U256)

theorem le_size_grow_bytesSet (hlen : len ≠ 0) :
    160 + len.toNat ≤ (grow (solcBytesReturnLengthMem len) [(160, len)]).size :=
  le_size_grow (a := 160) (solcBytesReturnLengthMem_mod len) hlen

theorem solcBytesSetCalldataMem_size (hlen : len ≠ 0) :
    (solcBytesSetCalldataMem cd len payloadStart).size = ceil32 (160 + len.toNat) := by
  unfold solcBytesSetCalldataMem
  rw [size_memoryWrite (by rw [size_bufferRead]; exact le_size_grow_bytesSet hlen),
    size_grow (solcBytesReturnLengthMem_mod len) hlen, solcBytesReturnLengthMem_size]
  have hpos : 0 < len.toNat := by
    rcases Nat.eq_zero_or_pos len.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hlen
    · exact h
  have := le_ceil32 (160 + len.toNat)
  simp only [show (160 : U256).toNat = 160 from rfl]
  omega

theorem solcBytesSetCalldataMem_mod (hlen : len ≠ 0) :
    (solcBytesSetCalldataMem cd len payloadStart).size % 32 = 0 := by
  rw [solcBytesSetCalldataMem_size cd payloadStart hlen]; exact ceil32_mod _

theorem solcBytesSetCalldataMem_holds_payload (hlen : len ≠ 0) :
    Holds (solcBytesSetCalldataMem cd len payloadStart) 160 (solcBytesPayload cd len payloadStart) :=
  holds_memoryWrite (by rw [size_bufferRead]; exact le_size_grow_bytesSet hlen)

theorem solcBytesSetCalldataMem_holds64 (hlen : len ≠ 0) :
    Holds (solcBytesSetCalldataMem cd len payloadStart) 64 (wordBytes (solcBytesReturnFreePtr len)) :=
  ((solcBytesReturnLengthMem_holds64 len).grow _).memoryWrite_of_disjoint
    (by rw [size_bufferRead]; exact le_size_grow_bytesSet hlen) (by simp)

theorem solcBytesSetCalldataMem_holds128 (hlen : len ≠ 0) :
    Holds (solcBytesSetCalldataMem cd len payloadStart) 128 (wordBytes len) :=
  ((solcBytesReturnLengthMem_holds128 len).grow _).memoryWrite_of_disjoint
    (by rw [size_bufferRead]; exact le_size_grow_bytesSet hlen) (by simp)

variable (hlen : len ≠ 0) (hadd : (160 + len).toNat = 160 + len.toNat)
include hlen hadd

theorem solcBytesSetPaddedMem_size :
    (solcBytesSetPaddedMem cd len payloadStart).size = ceil32 (192 + len.toNat) := by
  unfold solcBytesSetPaddedMem
  rw [size_writeWord (solcBytesSetCalldataMem_mod cd payloadStart hlen),
    solcBytesSetCalldataMem_size cd payloadStart hlen, hadd]
  rw [show 160 + len.toNat + 32 = 192 + len.toNat by omega]
  exact Nat.max_eq_right (ceil32_mono (by omega))

theorem solcBytesSetPaddedMem_holds64 :
    Holds (solcBytesSetPaddedMem cd len payloadStart) 64 (wordBytes (solcBytesReturnFreePtr len)) :=
  (solcBytesSetCalldataMem_holds64 cd payloadStart hlen).writeWord
    (solcBytesSetCalldataMem_mod cd payloadStart hlen) _ (by simp only [hadd, size_wordBytes]; omega)

theorem solcBytesSetPaddedMem_holds128 :
    Holds (solcBytesSetPaddedMem cd len payloadStart) 128 (wordBytes len) :=
  (solcBytesSetCalldataMem_holds128 cd payloadStart hlen).writeWord
    (solcBytesSetCalldataMem_mod cd payloadStart hlen) _ (by simp only [hadd, size_wordBytes]; omega)

theorem solcBytesSetPaddedMem_holds_payload :
    Holds (solcBytesSetPaddedMem cd len payloadStart) 160 (solcBytesPayload cd len payloadStart) :=
  (solcBytesSetCalldataMem_holds_payload cd payloadStart hlen).writeWord
    (solcBytesSetCalldataMem_mod cd payloadStart hlen) _ (by simp only [hadd, size_bufferRead]; omega)

/-- Word `i` of the payload, for a word wholly inside it. -/
theorem solcBytesSetPaddedMem_holds_payload_word (i : Nat) (hi : 32 * i + 32 ≤ len.toNat) :
    Holds (solcBytesSetPaddedMem cd len payloadStart) (160 + 32 * i)
      (memoryReadBytes (solcBytesPayload cd len payloadStart) (32 * i) 32) :=
  (solcBytesSetPaddedMem_holds_payload cd payloadStart hlen hadd).read
    (by rw [size_bufferRead]; exact hi)

/-- A short payload, then the zero padding, fills the word at `0xa0`. -/
theorem solcBytesSetPaddedMem_holds160_short (hshort : len.toNat < 32) :
    Holds (solcBytesSetPaddedMem cd len payloadStart) 160
      (solcBytesPayload cd len payloadStart ++ memoryReadBytes (wordBytes 0) 0 (32 - len.toNat)) :=
  (solcBytesSetPaddedMem_holds_payload cd payloadStart hlen hadd).append (by
    rw [size_bufferRead]
    have hz := (holds_writeWord (solcBytesSetCalldataMem_mod cd payloadStart hlen) (160 + len) 0).read
      (offset := 0) (length := 32 - len.toNat) (by rw [size_wordBytes]; omega)
    rwa [hadd, Nat.add_zero] at hz)

end BytesSet

/-! ## The solc guard prologue -/

/-- MSTORE of `0x80` at `0x40` over empty memory makes the free-pointer memory, for 9 gas of
    growth. -/
theorem growCost_freePtr : growCost .empty [((64 : U256), (32 : U256))] = 9 := by decide

/-- **The solc guard prologue** (`PUSH1 0x80; PUSH1 0x40; MSTORE; CALLVALUE; DUP1; ISZERO`, byte-
    identical for every solc contract) as a producer of the `RD` invariant from the frame's start,
    so a dispatcher fold can chain straight off it. -/
theorem solcGuardPrologueRD {code : ByteArray} {msg : Message fork} {g : Nat}
    {state : TransactionState} {substate : Substate}
    (hcode : msg.code = code) (hg : g ≤ msg.gas)
    (hd0 : opAt fork code 0 = some (.push 1)) (ha0 : pushData code 0 1 = 128)
    (hd2 : opAt fork code 2 = some (.push 1)) (ha2 : pushData code 2 1 = 64)
    (hd4 : opAt fork code 4 = some .mstore)
    (hd5 : opAt fork code 5 = some .callvalue)
    (hd6 : opAt fork code 6 = some (.dup 0))
    (hd7 : opAt fork code 7 = some .iszero) :
    RD fork code msg g (startFrame msg state substate g) 8 [isZero msg.value, msg.value]
      solcFreePtrMem .empty state 26 :=
  (((((RD.initState hcode hg).push1 128 hd0 ha0 (by simp)).push1 64 hd2 ha2 (by simp)).mstoreWord
      hd4).callvalue hd5 (by simp)).dup1 hd6 (by simp) |>.iszero hd7
    |>.normalizeCounters (by rw [growCost_freePtr])


end Reasoning.Theory
