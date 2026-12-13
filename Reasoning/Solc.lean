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

/-- Solc's selector `EQ`: the 4-byte selector `sel` pushed as a number equals the selector word
    exactly when `sel` is the first four bytes of call data, Stele's dispatch comparison. -/
theorem solcSelectorWord_equal (msg : Message fork) (hsz : 4 ≤ msg.data.size) {sel : ByteArray}
    (hsel : sel.size = 4) :
    equal (BitVec.ofNat 256 (ByteOrder.ofBE sel.data.toList)) (solcSelectorWord msg) =
      if (sel == msg.data.extract 0 4) then 1 else 0 := by
  have hread : bufferRead msg.data 0 4 = (msg.data.extract 0 4).data.toList := by
    have hb : msg.data = ⟨msg.data.data.toList.toArray⟩ := by simp
    rw [hb, bufferRead_of_le (by simpa using hsz)]
    simp
  rw [solcSelectorWord_eq, hread]
  have hl1 : sel.data.toList.length = 4 := by simpa using hsel
  have hl2 : (msg.data.extract 0 4).data.toList.length = 4 := by simp; omega
  have hlt1 := ByteOrder.ofBE_lt sel.data.toList
  have hlt2 := ByteOrder.ofBE_lt (msg.data.extract 0 4).data.toList
  rw [hl1] at hlt1; rw [hl2] at hlt2
  cases hb : (sel == msg.data.extract 0 4)
  · simp only [equal, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
    intro hc
    have hn := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at hn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    have hl := ByteOrder.ofBE_inj (hl1.trans hl2.symm) hn
    have : sel = msg.data.extract 0 4 := by
      cases sel; cases h : msg.data.extract 0 4; simp_all
    rw [this] at hb
    simp at hb
  · rw [eq_of_beq hb]
    simp [equal]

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

/-! ## solc address cleanup (the 160-bit mask)

Every solc-compiled function masks `address` values with the 160-bit mask `0xff…ff` (built by the
optimizer as `PUSH1 1; PUSH1 160; SHL; SUB`) to clean the high 96 bits.  These facts couple that
mask to address canonicality (`< 2^160`). -/

/-- The address-cleanup mask literal `2^160 - 1`, shared by every solc contract. -/
def solcAddrMask : U256 := 1461501637330902918203684832716283019655932542975

theorem solcAddrMask_toNat : solcAddrMask.toNat = 2 ^ 160 - 1 := by decide

/-- `PUSH1 1; PUSH1 160; SHL; SUB` builds the mask. -/
@[simp] theorem solcAddrMask_build : bitwiseShl 160#256 1#256 - 1#256 = solcAddrMask := by decide

@[simp] theorem solcAddrMask_build' : bitwiseShl (160 : U256) (1 : U256) - (1 : U256) = solcAddrMask := by
  decide

/-- The word `CALLER` pushes. -/
abbrev solcSourceWord (msg : Message fork) : U256 := msg.caller.toU256

theorem solcSourceWord_canonical (msg : Message fork) : (solcSourceWord msg).toNat < 2 ^ 160 :=
  Address.toNat_toU256_lt _

theorem solcSource_toAddressMasked (msg : Message fork) :
    toAddressMasked (solcSourceWord msg) = msg.caller :=
  toAddressMasked_toU256 _

/-- The mask keeps the low 160 bits. -/
theorem solcAddrMask_and_toNat (w : U256) : (bitwiseAnd w solcAddrMask).toNat = w.toNat % 2 ^ 160 := by
  rw [uland_toNat, solcAddrMask_toNat]; exact nat_land_mask_eq_mod _ _

theorem solcMaskedAddress_eq_source_of_word_eq {w : U256} {msg : Message fork}
    (h : bitwiseAnd w solcAddrMask = solcSourceWord msg) :
    toAddressMasked (bitwiseAnd w solcAddrMask) = msg.caller := by
  rw [h, solcSource_toAddressMasked]

/-- Applying solc's address mask always yields a canonical address-sized word. -/
theorem solcAddrMask_result_canonical (w : U256) : (bitwiseAnd w solcAddrMask).toNat < 2 ^ 160 := by
  rw [solcAddrMask_and_toNat]; exact Nat.mod_lt _ (by decide)

/-- A canonical address word is left unchanged by the solc address mask (mask on the right). -/
theorem solcAddrMask_clean {w : U256} (hcanon : w.toNat < 2 ^ 160) : bitwiseAnd w solcAddrMask = w :=
  BitVec.eq_of_toNat_eq (by rw [solcAddrMask_and_toNat]; exact Nat.mod_eq_of_lt hcanon)

/-- Same, with the mask on the left (`AND` is commutative). -/
theorem solcAddrMask_clean_left {w : U256} (hcanon : w.toNat < 2 ^ 160) :
    bitwiseAnd solcAddrMask w = w := by
  rw [show bitwiseAnd solcAddrMask w = bitwiseAnd w solcAddrMask from BitVec.and_comm _ _]
  exact solcAddrMask_clean hcanon

/-- A canonical address word (`< 2^160`) is unchanged by the solc address mask, so `EQ` returns `1`. -/
theorem solcAddrCanon_eq {w : U256} (hcanon : w.toNat < 2 ^ 160) :
    equal w (bitwiseAnd w solcAddrMask) = 1 := by
  rw [solcAddrMask_clean hcanon]; exact uInt256_eq_self w

/-- Conversely, a word the mask leaves unchanged (solc's `EQ = 1`) is a canonical address. -/
theorem solcAddrCanonical_of_clean {w : U256} (hclean : equal w (bitwiseAnd w solcAddrMask) = 1) :
    w.toNat < 2 ^ 160 := by
  rw [uInt256_eq_one_eq hclean]; exact solcAddrMask_result_canonical w

/-- The masked word is the word of the address it names. -/
theorem solcAddrMask_toU256 (w : U256) :
    (toAddressMasked (bitwiseAnd w solcAddrMask)).toU256 = bitwiseAnd w solcAddrMask :=
  BitVec.eq_of_toNat_eq (by
    rw [toNat_toU256_toAddressMasked]
    exact Nat.mod_eq_of_lt (solcAddrMask_result_canonical w))

/-- ABI-encoding a solc-masked address return is exactly the masked 32-byte word. -/
theorem solcAddressReturnEncoding (w : U256) :
    encodeReturnValue? (.elem .address) (.address (toAddressMasked (bitwiseAnd w solcAddrMask))) =
      some (wordBytes (bitwiseAnd w solcAddrMask)) :=
  scalarReturnEncoding (t := .address) rfl
    (by simp only [abiTupleHeadSize?, staticABIEncodedSize?, isDynamicABIType, bind, Option.bind]
        decide)
    (by simp [encodeABIValue?, encodeABIWord?, solcAddrMask_toU256])

/-- The executing account's address word is left unchanged by the solc address mask. -/
theorem solcTargetWord_clean (msg : Message fork) :
    bitwiseAnd msg.currentTarget.toU256 solcAddrMask = msg.currentTarget.toU256 :=
  solcAddrMask_clean (Address.toNat_toU256_lt _)

/-- An address depends only on the low 160 bits of its word, so applying solc's address-cleanup
    mask first gives the same address. -/
theorem solcAddressValue_masked (w : U256) :
    toAddressMasked w = toAddressMasked (bitwiseAnd solcAddrMask w) := by
  apply Address.toU256_injective
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toU256_toAddressMasked, toNat_toU256_toAddressMasked,
    show bitwiseAnd solcAddrMask w = bitwiseAnd w solcAddrMask from BitVec.and_comm _ _,
    solcAddrMask_and_toNat, Nat.mod_mod]

/-! ## String object memory

A `string` with at most 32 bytes, built in memory then ABI-encoded for return: the free pointer
`0xc0` at `0x40`, the length at `0x80`, the payload word at `0xa0`; then the offset `0x20` at
`0xc0`, the length at `0xe0` and the payload at `0x100`, cleaned of the bytes past the length. -/

def solcStringObjectMem0 : ByteArray := writeWord solcFreePtrMem 64 192

def solcStringObjectMem1 (len : U256) : ByteArray := writeWord solcStringObjectMem0 128 len

def solcStringObjectMem (len payloadWord : U256) : ByteArray :=
  writeWord (solcStringObjectMem1 len) 160 payloadWord

def solcStringAbiMem0 (len payloadWord : U256) : ByteArray :=
  writeWord (solcStringObjectMem len payloadWord) 192 32

def solcStringAbiMem1 (len payloadWord : U256) : ByteArray :=
  writeWord (solcStringAbiMem0 len payloadWord) 224 len

def solcStringAbiMem2 (len payloadWord : U256) : ByteArray :=
  writeWord (solcStringAbiMem1 len payloadWord) 256 payloadWord

def solcStringTailMask (len : U256) : U256 := bitwiseNot (sub (exp 256 (sub 32 len)) 1)

def solcStringCleanWord (len payloadWord : U256) : U256 :=
  bitwiseAnd (solcStringTailMask len) payloadWord

def solcStringAbiMem3 (len payloadWord : U256) : ByteArray :=
  writeWord (solcStringAbiMem2 len payloadWord) 256 (solcStringCleanWord len payloadWord)


end Reasoning.Theory

/-- Discharge `mem.size % 32 = 0` for a memory built by MSTOREs. -/
syntax "mem_mod" : tactic
macro_rules
  | `(tactic| mem_mod) => `(tactic| first | omega | (with_reducible apply Reasoning.Theory.size_writeWord_mod); mem_mod | (with_reducible apply Reasoning.Theory.size_twoWordHashMem_mod); mem_mod | with_reducible exact Reasoning.Theory.solcFreePtrMem_mod | (simp only [Reasoning.Theory.solcMappingHashMem_mod, Reasoning.Theory.solcNestedMappingHashMem_mod, Reasoning.Theory.solcReturnMem_mod]; done))

/-- Discharge the `Holds` fact of a two-word hash: the scratch memory holds the key then the slot. -/
macro "solc_holds" : tactic =>
  `(tactic| (apply Reasoning.Theory.Holds.of_zero; first | (with_reducible_and_instances apply Reasoning.Theory.holds_writeWord_key_slot); mem_mod | (with_reducible_and_instances apply Reasoning.Theory.holds_writeWord_slot_key); mem_mod | (with_reducible_and_instances apply Reasoning.Theory.holds_twoWordHashMem); mem_mod | with_reducible_and_instances exact Reasoning.Theory.solcMappingHashMem_holds0_64 _ _ | with_reducible_and_instances exact Reasoning.Theory.solcNestedMappingHashMem_holds0_64 _ _ _))

/-- Discharge the `Holds` fact of a one-word RETURN of the word just stored at the free pointer. -/
macro "ret_holds" : tactic =>
  `(tactic| first | ((with_reducible_and_instances apply Reasoning.Theory.holds_writeWord); mem_mod) | (convert Reasoning.Theory.holds_writeWord (by mem_mod) _ _ using 2 <;> simp [Reasoning.Theory.solcAddrMask_build, Reasoning.Theory.u256_land_comm]))

namespace Reasoning.Reach
open ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory
open EthLib.Execution.Evm.Logic (Holds holds_memoryWrite size_bufferRead)
open EthLib.Execution.State (TransactionState)


set_option maxHeartbeats 1000000 in
theorem RD.solcExternalStaticArgsLenOk {σ : TransactionState} {I : Message fork}
    {s0 : Evm fork Nat} {g : Nat}
    {code : ByteArray} {entry : Nat} {sel ret decoded need : U256}
    (hreach : ∃ C, RD fork code I g s0 entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hd0 : opAt fork code entry = some .jumpdest)
    (hd1 : opAt fork code (entry + 1) = some (.push 2))
    (ha1 : pushData code (entry + 1) 2 = ret)
    (hd4 : opAt fork code (entry + 1 + 3) = some (.push 1))
    (ha4 : pushData code (entry + 1 + 3) 1 = 4)
    (hd6 : opAt fork code (entry + 1 + 3 + 2) = some (.dup 0))
    (hd7 : opAt fork code (entry + 1 + 3 + 2 + 1) = some .calldatasize)
    (hd8 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1) = some .sub)
    (hd9 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1) = some (.push 1))
    (ha9 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1) 1 = need)
    (hd11 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2) = some (.dup 1))
    (hd12 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1) = some .lt)
    (hd13 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1) = some .iszero)
    (hd14 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha14 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) 2 = decoded)
    (hd17 : opAt fork code ((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jumpi)
    (hdecoded : isValidJumpDest (validJumpDestinations code) decoded.toNat = true)
    (hlt : lessThan (((BitVec.ofNat 256 I.data.size) - (4 : U256))) need = (0 : U256)) :
    ∃ C, RD fork code I g s0 decoded.toNat (((BitVec.ofNat 256 I.data.size) - (4 : U256)) :: (4 : U256) :: ret :: [sel]) solcFreePtrMem ByteArray.empty σ C := by
  obtain ⟨_, rdEntry⟩ := hreach
  have hjumpCond :
      isZero (lessThan (((BitVec.ofNat 256 I.data.size) - (4 : U256))) need) ≠
        (0 : U256) := by
    rw [hlt]
    decide
  have rd1 := rdEntry.jumpdest hd0
  have rd4 := rd1.push2 ret hd1 ha1 (by rd_ov)
  have rd6 := rd4.push1 4 hd4 ha4 (by rd_ov)
  have rd7 := rd6.dup1 hd6 (by rd_ov)
  have rd8 := rd7.calldatasize hd7 (by rd_ov)
  have rd9 := rd8.sub hd8
  have rd11 := rd9.push1 need hd9 ha9 (by rd_ov)
  have rd12 := rd11.dup2 hd11 (by rd_ov)
  have rd13 := rd12.lt hd12
  have rd14 := rd13.iszero hd13
  have rd17 := rd14.push2 decoded hd14 ha14 (by rd_ov)
  exact ⟨_, rd17.jumpiT hd17 hjumpCond hdecoded⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcOneAddressExternalLenOk {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {entry : Nat} {sel ret decoded : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hd0 : opAt fork code entry = some .jumpdest)
    (hd1 : opAt fork code (entry + 1) = some (.push 2))
    (ha1 : pushData code (entry + 1) 2 = ret)
    (hd4 : opAt fork code (entry + 1 + 3) = some (.push 1))
    (ha4 : pushData code (entry + 1 + 3) 1 = 4)
    (hd6 : opAt fork code (entry + 1 + 3 + 2) = some (.dup 0))
    (hd7 : opAt fork code (entry + 1 + 3 + 2 + 1) = some .calldatasize)
    (hd8 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1) = some .sub)
    (hd9 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1) = some (.push 1))
    (ha9 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1) 1 = 32)
    (hd11 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2) = some (.dup 1))
    (hd12 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1) = some .lt)
    (hd13 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1) = some .iszero)
    (hd14 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha14 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) 2 = decoded)
    (hd17 : opAt fork code ((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jumpi)
    (hdecoded : isValidJumpDest (validJumpDestinations code) decoded.toNat = true)
    (hsz36 : 36 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256) :
    ∃ C, RD fork code I g (startFrame I σ A g) decoded.toNat (((BitVec.ofNat 256 I.data.size) - (4 : U256)) :: (4 : U256) :: ret :: [sel]) solcFreePtrMem ByteArray.empty σ C := by
  have hlt :
      lessThan (((BitVec.ofNat 256 I.data.size) - (4 : U256))) (32 : U256) = (0 : U256) := by
    exact solcDecodeLenCheckOkUnsigned (by simpa using hsz36) hsize
  exact RD.solcExternalStaticArgsLenOk hreach hd0 hd1 ha1 hd4 ha4 hd6 hd7 hd8 hd9 ha9 hd11 hd12 hd13 hd14 ha14 hd17 hdecoded hlt

set_option maxHeartbeats 1000000 in
theorem RD.solcOneAddressExternalMaskAndJumpMasked {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some .calldataload)
    (hd3 : opAt fork code (decoded + 1 + 1 + 1) = some (.push 1))
    (ha3 : pushData code (decoded + 1 + 1 + 1) 1 = 1)
    (hd5 : opAt fork code (decoded + 1 + 1 + 1 + 2) = some (.push 1))
    (ha5 : pushData code (decoded + 1 + 1 + 1 + 2) 1 = 1)
    (hd7 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2) = some (.push 1))
    (ha7 : pushData code (decoded + 1 + 1 + 1 + 2 + 2) 1 = 160)
    (hd9 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd10 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd11 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some .and)
    (hd12 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha12 : pushData code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) 2 = routine)
    (hd15 : opAt fork code ((decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (bitwiseAnd solcAddrMask (calldataWord ee.data 4) :: ret :: R) mem rdata acc C' := by
  have rd1 := h.jumpdest hd0
  have rd2 := rd1.pop hd1
  have rd3 := rd2.calldataload hd2
  have rd5 := rd3.push1 1 hd3 ha3 (by rd_ov)
  have rd7 := rd5.push1 1 hd5 ha5 (by rd_ov)
  have rd9 := rd7.push1 160 hd7 ha7 (by rd_ov)
  have rd10 := rd9.shl hd9
  have rd11 := rd10.sub hd10
  have rd12 := rd11.and hd11
  have rd15 := rd12.push2 routine hd12 ha12 (by rd_ov)
  exact ⟨_, by
    simpa [calldataWord, show (4 : U256).toNat = 4 from by decide]
      using rd15.jump hd15 hroutine⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcOneAddressExternalMaskAndJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256} {R : List U256}
    {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some .calldataload)
    (hd3 : opAt fork code (decoded + 1 + 1 + 1) = some (.push 1))
    (ha3 : pushData code (decoded + 1 + 1 + 1) 1 = 1)
    (hd5 : opAt fork code (decoded + 1 + 1 + 1 + 2) = some (.push 1))
    (ha5 : pushData code (decoded + 1 + 1 + 1 + 2) 1 = 1)
    (hd7 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2) = some (.push 1))
    (ha7 : pushData code (decoded + 1 + 1 + 1 + 2 + 2) 1 = 160)
    (hd9 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd10 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd11 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some .and)
    (hd12 : opAt fork code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha12 : pushData code (decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) 2 = routine)
    (hd15 : opAt fork code ((decoded + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) + 3) = some .jump)
    (hcanon : (calldataWord ee.data 4).toNat < 2 ^ 160)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 4 :: ret :: R) mem rdata acc C' := by
  obtain ⟨C', h'⟩ :=
    RD.solcOneAddressExternalMaskAndJumpMasked h hd0 hd1 hd2 hd3 ha3 hd5 ha5 hd7 ha7 hd9 hd10 hd11 hd12 ha12 hd15 hroutine hov
  have hmask :
      bitwiseAnd solcAddrMask (calldataWord ee.data 4) =
        calldataWord ee.data 4 :=
    solcAddrMask_clean_left hcanon
  exact ⟨C', by simpa [hmask] using h'⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcTwoAddressExternalLenOk {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {entry : Nat} {sel ret decoded : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hd0 : opAt fork code entry = some .jumpdest)
    (hd1 : opAt fork code (entry + 1) = some (.push 2))
    (ha1 : pushData code (entry + 1) 2 = ret)
    (hd4 : opAt fork code (entry + 1 + 3) = some (.push 1))
    (ha4 : pushData code (entry + 1 + 3) 1 = 4)
    (hd6 : opAt fork code (entry + 1 + 3 + 2) = some (.dup 0))
    (hd7 : opAt fork code (entry + 1 + 3 + 2 + 1) = some .calldatasize)
    (hd8 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1) = some .sub)
    (hd9 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1) = some (.push 1))
    (ha9 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1) 1 = 64)
    (hd11 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2) = some (.dup 1))
    (hd12 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1) = some .lt)
    (hd13 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1) = some .iszero)
    (hd14 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha14 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) 2 = decoded)
    (hd17 : opAt fork code ((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jumpi)
    (hdecoded : isValidJumpDest (validJumpDestinations code) decoded.toNat = true)
    (hsz68 : 68 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256) :
    ∃ C, RD fork code I g (startFrame I σ A g) decoded.toNat (((BitVec.ofNat 256 I.data.size) - (4 : U256)) :: (4 : U256) :: ret :: [sel]) solcFreePtrMem ByteArray.empty σ C := by
  have hlt :
      lessThan (((BitVec.ofNat 256 I.data.size) - (4 : U256))) (64 : U256) = (0 : U256) := by
    exact solcDecodeLenCheckOkUnsigned (by simpa using hsz68) hsize
  exact RD.solcExternalStaticArgsLenOk hreach hd0 hd1 ha1 hd4 ha4 hd6 hd7 hd8 hd9 ha9 hd11 hd12 hd13 hd14 ha14 hd17 hdecoded hlt

set_option maxHeartbeats 1000000 in
theorem RD.solcExternalStaticArgsShortReverts {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {entry : Nat} {sel ret decoded need : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hd0 : opAt fork code entry = some .jumpdest)
    (hd1 : opAt fork code (entry + 1) = some (.push 2))
    (ha1 : pushData code (entry + 1) 2 = ret)
    (hd4 : opAt fork code (entry + 1 + 3) = some (.push 1))
    (ha4 : pushData code (entry + 1 + 3) 1 = 4)
    (hd6 : opAt fork code (entry + 1 + 3 + 2) = some (.dup 0))
    (hd7 : opAt fork code (entry + 1 + 3 + 2 + 1) = some .calldatasize)
    (hd8 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1) = some .sub)
    (hd9 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1) = some (.push 1))
    (ha9 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1) 1 = need)
    (hd11 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2) = some (.dup 1))
    (hd12 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1) = some .lt)
    (hd13 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1) = some .iszero)
    (hd14 : opAt fork code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha14 : pushData code (entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) 2 = decoded)
    (hd17 : opAt fork code ((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jumpi)
    (hd18 : opAt fork code (((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) = some (.push 1))
    (ha18 : pushData code (((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) 1 = 0)
    (hd20 : opAt fork code ((((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) + 2) = some (.dup 0))
    (hd21 : opAt fork code ((((entry + 1 + 3 + 2 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) + 2 + 1) = some .revert)
    (hlt : lessThan (((BitVec.ofNat 256 I.data.size) - (4 : U256))) need = (1 : U256)) :
    RDrev fork I (startFrame I σ A g) := by
  obtain ⟨_, rdEntry⟩ := hreach
  have rd1 := rdEntry.jumpdest hd0
  have rd4 := rd1.push2 ret hd1 ha1 (by rd_ov)
  have rd6 := rd4.push1 4 hd4 ha4 (by rd_ov)
  have rd7 := rd6.dup1 hd6 (by rd_ov)
  have rd8 := rd7.calldatasize hd7 (by rd_ov)
  have rd9 := rd8.sub hd8
  have rd11 := rd9.push1 need hd9 ha9 (by rd_ov)
  have rd12 := rd11.dup2 hd11 (by rd_ov)
  have rd13₀ := rd12.lt hd12
  have rd13 := rd13₀
  rw [hlt] at rd13
  have rd14₀ := rd13.iszero hd13
  have rd14 := rd14₀
  rw [show isZero (1 : U256) = (0 : U256) from by decide] at rd14
  have rd17 := rd14.push2 decoded hd14 ha14 (by rd_ov)
  have rd18 := rd17.jumpiNT hd17 (by decide : (0 : U256) = (0 : U256))
  have rd20 := rd18.push1 0 hd18 ha18 (by rd_ov)
  have rd21 := rd20.dup1 hd20 (by rd_ov)
  exact rd21.rev hd21

set_option maxHeartbeats 1000000 in
theorem RD.solcTwoAddressExternalMaskAndJumpMasked {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.push 1))
    (ha2 : pushData code (decoded + 1 + 1) 1 = 1)
    (hd4 : opAt fork code (decoded + 1 + 1 + 2) = some (.push 1))
    (ha4 : pushData code (decoded + 1 + 1 + 2) 1 = 1)
    (hd6 : opAt fork code (decoded + 1 + 1 + 2 + 2) = some (.push 1))
    (ha6 : pushData code (decoded + 1 + 1 + 2 + 2) 1 = 160)
    (hd8 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd9 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd10 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.dup 1))
    (hd11 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some .calldataload)
    (hd12 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some (.dup 1))
    (hd13 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some .and)
    (hd14 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 1))
    (hd15 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha15 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd17 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd18 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd19 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .and)
    (hd20 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha20 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) 2 = routine)
    (hd23 : opAt fork code ((decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (bitwiseAnd solcAddrMask (calldataWord ee.data 36) ::
        bitwiseAnd solcAddrMask (calldataWord ee.data 4) :: ret :: R) mem rdata acc C' := by
  have rd1 := h.jumpdest hd0
  have rd2 := rd1.pop hd1
  have rd4 := rd2.push1 1 hd2 ha2 (by rd_ov)
  have rd6 := rd4.push1 1 hd4 ha4 (by rd_ov)
  have rd8 := rd6.push1 160 hd6 ha6 (by rd_ov)
  have rd9 := rd8.shl hd8
  have rd10 := rd9.sub hd9
  have rd11 := rd10.dup2 hd10 (by rd_ov)
  have rd12 := rd11.calldataload hd11
  have rd13 := rd12.dup2 hd12 (by rd_ov)
  have rd14 := rd13.and hd13
  have rd15 := rd14.swap2 hd14
  have rd17 := rd15.push1 32 hd15 ha15 (by rd_ov)
  have rd18 := rd17.add hd17
  have rd19 := rd18.calldataload hd18
  have rd20 := rd19.and hd19
  have rd23 := rd20.push2 routine hd20 ha20 (by rd_ov)
  exact ⟨_, by
    simpa [calldataWord, show (4 : U256).toNat = 4 from by decide,
      show ((32 : U256) + (4 : U256)).toNat = 36 from by decide,
      show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
        solcAddrMask from by decide, u256_land_comm]
      using rd23.jump hd23 hroutine⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcTwoAddressExternalMaskAndJump {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.push 1))
    (ha2 : pushData code (decoded + 1 + 1) 1 = 1)
    (hd4 : opAt fork code (decoded + 1 + 1 + 2) = some (.push 1))
    (ha4 : pushData code (decoded + 1 + 1 + 2) 1 = 1)
    (hd6 : opAt fork code (decoded + 1 + 1 + 2 + 2) = some (.push 1))
    (ha6 : pushData code (decoded + 1 + 1 + 2 + 2) 1 = 160)
    (hd8 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd9 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd10 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.dup 1))
    (hd11 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some .calldataload)
    (hd12 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some (.dup 1))
    (hd13 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some .and)
    (hd14 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 1))
    (hd15 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha15 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd17 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd18 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd19 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .and)
    (hd20 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.push 2))
    (ha20 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) 2 = routine)
    (hd23 : opAt fork code ((decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) + 3) = some .jump)
    (hcanon0 : (calldataWord ee.data 4).toNat < 2 ^ 160)
    (hcanon1 : (calldataWord ee.data 36).toNat < 2 ^ 160)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 36 :: calldataWord ee.data 4 :: ret :: R) mem rdata acc C' := by
  obtain ⟨C', h'⟩ :=
    RD.solcTwoAddressExternalMaskAndJumpMasked h hd0 hd1 hd2 ha2 hd4 ha4 hd6 ha6 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 ha15 hd17 hd18 hd19 hd20 ha20 hd23 hroutine hov
  have hmask0 :
      bitwiseAnd solcAddrMask (calldataWord ee.data 4) =
        calldataWord ee.data 4 :=
    solcAddrMask_clean_left hcanon0
  have hmask1 :
      bitwiseAnd solcAddrMask (calldataWord ee.data 36) =
        calldataWord ee.data 36 :=
    solcAddrMask_clean_left hcanon1
  exact ⟨C', by simpa [hmask0, hmask1] using h'⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcAddressUint256ExternalMaskAndJumpMasked {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.push 1))
    (ha2 : pushData code (decoded + 1 + 1) 1 = 1)
    (hd4 : opAt fork code (decoded + 1 + 1 + 2) = some (.push 1))
    (ha4 : pushData code (decoded + 1 + 1 + 2) 1 = 1)
    (hd6 : opAt fork code (decoded + 1 + 1 + 2 + 2) = some (.push 1))
    (ha6 : pushData code (decoded + 1 + 1 + 2 + 2) 1 = 160)
    (hd8 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd9 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd10 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.dup 1))
    (hd11 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some .calldataload)
    (hd12 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some .and)
    (hd13 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some (.swap 0))
    (hd14 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha14 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd16 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd17 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd18 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 2))
    (ha18 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) 2 = routine)
    (hd21 : opAt fork code ((decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 36 :: bitwiseAnd solcAddrMask (calldataWord ee.data 4) ::
        ret :: R) mem rdata acc C' := by
  have rd1 := h.jumpdest hd0
  have rd2 := rd1.pop hd1
  have rd4 := rd2.push1 1 hd2 ha2 (by rd_ov)
  have rd6 := rd4.push1 1 hd4 ha4 (by rd_ov)
  have rd8 := rd6.push1 160 hd6 ha6 (by rd_ov)
  have rd9 := rd8.shl hd8
  have rd10 := rd9.sub hd9
  have rd11 := rd10.dup2 hd10 (by rd_ov)
  have rd12 := rd11.calldataload hd11
  have rd13 := rd12.and hd12
  have rd14 := rd13.swap1 hd13
  have rd16 := rd14.push1 32 hd14 ha14 (by rd_ov)
  have rd17 := rd16.add hd16
  have rd18 := rd17.calldataload hd17
  have rd21 := rd18.push2 routine hd18 ha18 (by rd_ov)
  exact ⟨_, by
    simpa [calldataWord, show (4 : U256).toNat = 4 from by decide,
      show ((32 : U256) + (4 : U256)).toNat = 36 from by decide,
      show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
        solcAddrMask from by decide, u256_land_comm]
      using rd21.jump hd21 hroutine⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcAddressUint256ExternalMaskAndJump {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.push 1))
    (ha2 : pushData code (decoded + 1 + 1) 1 = 1)
    (hd4 : opAt fork code (decoded + 1 + 1 + 2) = some (.push 1))
    (ha4 : pushData code (decoded + 1 + 1 + 2) 1 = 1)
    (hd6 : opAt fork code (decoded + 1 + 1 + 2 + 2) = some (.push 1))
    (ha6 : pushData code (decoded + 1 + 1 + 2 + 2) 1 = 160)
    (hd8 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd9 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd10 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.dup 1))
    (hd11 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some .calldataload)
    (hd12 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some .and)
    (hd13 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some (.swap 0))
    (hd14 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha14 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd16 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd17 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd18 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 2))
    (ha18 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) 2 = routine)
    (hd21 : opAt fork code ((decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) + 3) = some .jump)
    (hcanon : (calldataWord ee.data 4).toNat < 2 ^ 160)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 36 :: calldataWord ee.data 4 :: ret :: R) mem rdata acc C' := by
  obtain ⟨C', h'⟩ :=
    RD.solcAddressUint256ExternalMaskAndJumpMasked h hd0 hd1 hd2 ha2 hd4 ha4 hd6 ha6 hd8 hd9 hd10 hd11 hd12 hd13 hd14 ha14 hd16 hd17 hd18 ha18 hd21 hroutine hov
  have hmask :
      bitwiseAnd solcAddrMask (calldataWord ee.data 4) =
        calldataWord ee.data 4 :=
    solcAddrMask_clean_left hcanon
  exact ⟨C', by simpa [hmask] using h'⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcAddressAddressUint256ExternalMaskAndJumpMasked {code : ByteArray}
    {g : Nat} {s0 : Evm fork Nat} {ee : Message fork} {C : Nat}
    {decoded : Nat} {ret routine de : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.push 1))
    (ha2 : pushData code (decoded + 1 + 1) 1 = 1)
    (hd4 : opAt fork code (decoded + 1 + 1 + 2) = some (.push 1))
    (ha4 : pushData code (decoded + 1 + 1 + 2) 1 = 1)
    (hd6 : opAt fork code (decoded + 1 + 1 + 2 + 2) = some (.push 1))
    (ha6 : pushData code (decoded + 1 + 1 + 2 + 2) 1 = 160)
    (hd8 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd9 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd10 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.dup 1))
    (hd11 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some .calldataload)
    (hd12 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some (.dup 1))
    (hd13 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some .and)
    (hd14 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 1))
    (hd15 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha15 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd17 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some (.dup 1))
    (hd18 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .add)
    (hd19 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .calldataload)
    (hd20 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.swap 0))
    (hd21 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1) = some (.swap 1))
    (hd22 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some .and)
    (hd23 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0))
    (hd24 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha24 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 64)
    (hd26 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd27 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd28 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 2))
    (ha28 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) 2 = routine)
    (hd31 : opAt fork code ((decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) + 3) = some .jump)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 68 :: bitwiseAnd solcAddrMask (calldataWord ee.data 36) ::
        bitwiseAnd solcAddrMask (calldataWord ee.data 4) :: ret :: R) mem rdata acc C' := by
  have rd1 := h.jumpdest hd0
  have rd2 := rd1.pop hd1
  have rd4 := rd2.push1 1 hd2 ha2 (by rd_ov)
  have rd6 := rd4.push1 1 hd4 ha4 (by rd_ov)
  have rd8 := rd6.push1 160 hd6 ha6 (by rd_ov)
  have rd9 := rd8.shl hd8
  have rd10 := rd9.sub hd9
  have rd11 := rd10.dup2 hd10 (by rd_ov)
  have rd12 := rd11.calldataload hd11
  have rd13 := rd12.dup2 hd12 (by rd_ov)
  have rd14 := rd13.and hd13
  have rd15 := rd14.swap2 hd14
  have rd17 := rd15.push1 32 hd15 ha15 (by rd_ov)
  have rd18 := rd17.dup2 hd17 (by rd_ov)
  have rd19 := rd18.add hd18
  have rd20 := rd19.calldataload hd19
  have rd21 := rd20.swap1 hd20
  have rd22 := rd21.swap2 hd21
  have rd23 := rd22.and hd22
  have rd24 := rd23.swap1 hd23
  have rd26 := rd24.push1 64 hd24 ha24 (by rd_ov)
  have rd27 := rd26.add hd26
  have rd28 := rd27.calldataload hd27
  have rd31 := rd28.push2 routine hd28 ha28 (by rd_ov)
  exact ⟨_, by
    simpa [calldataWord, show (4 : U256).toNat = 4 from by decide,
      show ((4 : U256) + (32 : U256)).toNat = 36 from by decide,
      show ((32 : U256) + (4 : U256)).toNat = 36 from by decide,
      show ((64 : U256) + (4 : U256)).toNat = 68 from by decide,
      show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
        solcAddrMask from by decide, u256_land_comm]
      using rd31.jump hd31 hroutine⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcAddressAddressUint256ExternalMaskAndJump {code : ByteArray} {g : Nat}
    {s0 : Evm fork Nat} {ee : Message fork} {C : Nat} {decoded : Nat} {ret routine de : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 decoded (de :: (4 : U256) :: ret :: R) mem rdata acc C)
    (hd0 : opAt fork code decoded = some .jumpdest)
    (hd1 : opAt fork code (decoded + 1) = some .pop)
    (hd2 : opAt fork code (decoded + 1 + 1) = some (.push 1))
    (ha2 : pushData code (decoded + 1 + 1) 1 = 1)
    (hd4 : opAt fork code (decoded + 1 + 1 + 2) = some (.push 1))
    (ha4 : pushData code (decoded + 1 + 1 + 2) 1 = 1)
    (hd6 : opAt fork code (decoded + 1 + 1 + 2 + 2) = some (.push 1))
    (ha6 : pushData code (decoded + 1 + 1 + 2 + 2) 1 = 160)
    (hd8 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2) = some .shl)
    (hd9 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1) = some .sub)
    (hd10 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.dup 1))
    (hd11 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some .calldataload)
    (hd12 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some (.dup 1))
    (hd13 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some .and)
    (hd14 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 1))
    (hd15 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha15 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32)
    (hd17 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some (.dup 1))
    (hd18 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .add)
    (hd19 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .calldataload)
    (hd20 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) = some (.swap 0))
    (hd21 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1) = some (.swap 1))
    (hd22 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some .and)
    (hd23 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0))
    (hd24 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1))
    (ha24 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 64)
    (hd26 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add)
    (hd27 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some .calldataload)
    (hd28 : opAt fork code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some (.push 2))
    (ha28 : pushData code (decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) 2 = routine)
    (hd31 : opAt fork code ((decoded + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) + 3) = some .jump)
    (hcanon0 : (calldataWord ee.data 4).toNat < 2 ^ 160)
    (hcanon1 : (calldataWord ee.data 36).toNat < 2 ^ 160)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routine.toNat (calldataWord ee.data 68 :: calldataWord ee.data 36 ::
        calldataWord ee.data 4 :: ret :: R) mem rdata acc C' := by
  obtain ⟨C', h'⟩ :=
    RD.solcAddressAddressUint256ExternalMaskAndJumpMasked h hd0 hd1 hd2 ha2 hd4 ha4 hd6 ha6 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 ha15 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 ha24 hd26 hd27 hd28 ha28 hd31 hroutine hov
  have hmask0 :
      bitwiseAnd solcAddrMask (calldataWord ee.data 4) =
        calldataWord ee.data 4 :=
    solcAddrMask_clean_left hcanon0
  have hmask1 :
      bitwiseAnd solcAddrMask (calldataWord ee.data 36) =
        calldataWord ee.data 36 :=
    solcAddrMask_clean_left hcanon1
  exact ⟨C', by simpa [hmask0, hmask1] using h'⟩



/-! ## Solc getter thunks and simple getter routines -/

@[reducible] def solcAddressSlotGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p6 := p4 + 2
  let p8 := p6 + 2
  let p10 := p8 + 2
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = 1
  ∧ opAt fork code p6 = some (.push 1)
  ∧ pushData code p6 1 = 1
  ∧ opAt fork code p8 = some (.push 1)
  ∧ pushData code p8 1 = 160
  ∧ opAt fork code p10 = some .shl
  ∧ opAt fork code p11 = some .sub
  ∧ opAt fork code p12 = some .and
  ∧ opAt fork code p13 = some (.dup 1)
  ∧ opAt fork code p14 = some .jump

@[reducible] def solcGetterEntryWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (returnPc routine : U256) : Prop :=
  let p1 := pc + 1
  let p4 := p1 + 3
  let p7 := p4 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 2)
  ∧ pushData code p1 2 = returnPc
  ∧ opAt fork code p4 = some (.push 2)
  ∧ pushData code p4 2 = routine
  ∧ opAt fork code p7 = some .jump

@[reducible] def solcWordSlotGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (slot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p5 := p4 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.dup 1)
  ∧ opAt fork code p5 = some .jump

@[reducible] def solcConstGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (val : U256) (n : Fin 33) : Prop :=
  let p1 := pc + 1
  let pNext := p1 + (1 + n.val)
  opAt fork code pc = some .jumpdest
  ∧ n.val ≠ 0
  ∧ opAt fork code p1 = some (.push n)
  ∧ pushData code p1 n = val
  ∧ opAt fork code pNext = some (.dup 1)
  ∧ opAt fork code (pNext + 1) = some .jump

theorem RD.solcGetterThunk {code : ByteArray} {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {sel : U256} {entry : Nat} {returnPc routine : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true) :
    ∃ C, RD fork code I g (startFrame I σ A g) routine.toNat (returnPc :: [sel]) solcFreePtrMem ByteArray.empty σ C := by
  obtain ⟨_, rdEntry⟩ := hreach
  rcases hentry with ⟨hd0, hd1, ha1, hd4, ha4, hd7⟩
  have rd1 := rdEntry.jumpdest hd0
  have rd4 := rd1.push2 returnPc hd1 ha1 (by rd_ov)
  have rd7 := rd4.push2 routine hd4 ha4 (by rd_ov)
  have rdRoutine := rd7.jump hd7 hroutine
  exact ⟨_, rdRoutine⟩

theorem RD.solcAddressSlotGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot ret : U256} {R : List U256}
    {mem : ByteArray} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcAddressSlotGetterWf fork code pc slot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat (bitwiseAnd solcAddrMask
        (σ.getStorage ee.currentTarget (U256.toBeBytes slot)) ::
        ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd2, hd3, ha3, hd4, ha4, hd5, ha5, hd6, hd7, hd8, hd9, hd10⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4⟩ := rd3.sload hd2 (by rd_ov)
  have rd6 := rd4.push1 1 hd3 ha3 (by rd_ov)
  have rd8 := rd6.push1 1 hd4 ha4 (by rd_ov)
  have rd10 := rd8.push1 160 hd5 ha5 (by rd_ov)
  have rd11 := rd10.shl hd6
  have rd12 := rd11.sub hd7
  have rd13 := rd12.and hd8
  have rd14 := rd13.dup2 hd9 (by rd_ov)
  have rdRet := rd14.jump hd10 hret
  have hmask :
      ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) = solcAddrMask := by
    decide
  exact ⟨_, by simpa [hmask] using rdRet⟩

theorem RD.solcWordSlotGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {slot ret : U256} {R : List U256}
    {mem : ByteArray} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcWordSlotGetterWf fork code pc slot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat ((σ.getStorage ee.currentTarget (U256.toBeBytes slot)) ::
        ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd2, hd3, hd4⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4⟩ := rd3.sload hd2 (by rd_ov)
  have rd5 := rd4.dup2 hd3 (by rd_ov)
  have rdRet := rd5.jump hd4 hret
  exact ⟨_, rdRet⟩

theorem RD.solcConstGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret : U256} {n : Fin 33} {R : List U256} {mem : ByteArray}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (ret :: R) mem rdata σ C)
    (hwf : solcConstGetterWf fork code pc val n)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat (val :: ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨hd0, hn, hd1, ha1, hdNext, hdJump⟩
  have rd1 := h.jumpdest hd0
  have rdNext := rd1.pushConst val hd1 hn ha1 (by rd_ov)
  have rdDup := rdNext.dup2 hdNext (by rd_ov)
  have rdRet := rdDup.jump hdJump hret
  exact ⟨_, rdRet⟩



/-! ## Solc mapping getter and store routines -/

/-- The word in storage slot `slot` of the executing account. -/
abbrev solcSlotWord (σ : TransactionState) (msg : Message fork) (slot : U256) : U256 :=
  σ.getStorage msg.currentTarget (U256.toBeBytes slot)

@[reducible] def solcSingleMappingLoadToRoutineMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot afterLoadPc routinePc : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p18 := p16 + 2
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p23 := p21 + 2
  let p24 := p23 + 1
  let p25 := p24 + 1
  let p26 := p25 + 1
  let p29 := p26 + 3
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p36 := p31 + 5
  let p39 := p36 + 3
  let p40 := p39 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.dup 3)
  ∧ opAt fork code p10 = some .and
  ∧ opAt fork code p11 = some (.push 1)
  ∧ pushData code p11 1 = 0
  ∧ opAt fork code p13 = some (.swap 0)
  ∧ opAt fork code p14 = some (.dup 1)
  ∧ opAt fork code p15 = some .mstore
  ∧ opAt fork code p16 = some (.push 1)
  ∧ pushData code p16 1 = baseSlot
  ∧ opAt fork code p18 = some (.push 1)
  ∧ pushData code p18 1 = 32
  ∧ opAt fork code p20 = some .mstore
  ∧ opAt fork code p21 = some (.push 1)
  ∧ pushData code p21 1 = 64
  ∧ opAt fork code p23 = some (.swap 0)
  ∧ opAt fork code p24 = some .keccak256
  ∧ opAt fork code p25 = some .sload
  ∧ opAt fork code p26 = some (.push 2)
  ∧ pushData code p26 2 = afterLoadPc
  ∧ opAt fork code p29 = some (.swap 0)
  ∧ opAt fork code p30 = some (.dup 2)
  ∧ opAt fork code p31 = some (.push 4)
  ∧ pushData code p31 4 = 0xffffffff
  ∧ opAt fork code p36 = some (.push 2)
  ∧ pushData code p36 2 = routinePc
  ∧ opAt fork code p39 = some .and
  ∧ opAt fork code p40 = some .jump

set_option maxHeartbeats 1000000 in
theorem RD.solcSingleMappingLoadToRoutineMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot afterLoadPc routinePc value aux key ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (value :: aux :: key :: ret :: R) mem rdata σ C)
    (hwf : solcSingleMappingLoadToRoutineMemWf fork code pc baseSlot afterLoadPc routinePc)
    (hmem : mem.size = 96)
    (hcanonKey : key.toNat < 2 ^ 160)
    (hroutine : isValidJumpDest (validJumpDestinations code) routinePc.toNat = true)
    (hroutineMask : bitwiseAnd routinePc (0xffffffff : U256) = routinePc)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routinePc.toNat (value :: solcSlotWord σ ee (solcMappingSlot baseSlot key) ::
        afterLoadPc :: value :: aux :: key :: ret :: R) (twoWordHashMem key baseSlot mem) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, hd11, ha11, hd13, hd14, hd15, hd16, ha16, hd18, ha18, hd20, hd21, ha21, hd23, hd24, hd25, hd26, ha26, hd29, hd30, hd31, ha31, hd36, ha36, hd39, hd40⟩
  have hmask : bitwiseAnd key solcAddrMask = key :=
    solcAddrMask_clean hcanonKey
  have hmaskLiteral :
      bitwiseAnd key (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) =
        key := by
    rw [show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      solcAddrMask from by decide]
    exact hmask
  have rdMasked := h
      |>.jumpdest hd0
      |>.push1 1 hd1 ha1 (by rd_ov)
      |>.push1 1 hd3 ha3 (by rd_ov)
      |>.push1 160 hd5 ha5 (by rd_ov)
      |>.shl hd7
      |>.sub hd8
      |>.dup4 hd9 (by rd_ov)
      |>.and hd10
  rw [hmaskLiteral] at rdMasked
  have rdMstore0Prefix := rdMasked
      |>.push1 0 hd11 ha11 (by rd_ov)
      |>.swap1 hd13
      |>.dup2 hd14 (by rd_ov)
  have rdAfterKey := rdMstore0Prefix.mstoreW hd15
  have rdMstoreSlotPrefix := rdAfterKey
      |>.push1 baseSlot hd16 ha16 (by rd_ov)
      |>.push1 32 hd18 ha18 (by rd_ov)
  have rdHashMem := rdMstoreSlotPrefix.mstoreW hd20
  have rdKeccakPrefix := rdHashMem
      |>.push1 64 hd21 ha21 (by rd_ov)
      |>.swap1 hd23
  have rdSlot := rdKeccakPrefix.keccakHolds hd24 (by solc_holds) (by simp) rfl
  obtain ⟨_, _, rdLoaded⟩ := rdSlot.sload hd25 (by rd_ov)
  have rdJump := rdLoaded
      |>.push2 afterLoadPc hd26 ha26 (by rd_ov)
      |>.swap1 hd29
      |>.dup3 hd30 (by rd_ov)
      |>.push4 0xffffffff hd31 ha31 (by rd_ov)
      |>.push2 routinePc hd36 ha36 (by rd_ov)
      |>.and hd39
  rw [hroutineMask] at rdJump
  exact ⟨_, rdJump.jump hd40 hroutine⟩

@[reducible] def solcSingleMappingStoreDebitMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p21 := p19 + 2
  let p22 := p21 + 1
  let p24 := p22 + 2
  let p25 := p24 + 1
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.dup 0)
  ∧ opAt fork code p10 = some (.dup 5)
  ∧ opAt fork code p11 = some .and
  ∧ opAt fork code p12 = some (.push 1)
  ∧ pushData code p12 1 = 0
  ∧ opAt fork code p14 = some (.swap 0)
  ∧ opAt fork code p15 = some (.dup 1)
  ∧ opAt fork code p16 = some .mstore
  ∧ opAt fork code p17 = some (.push 1)
  ∧ pushData code p17 1 = baseSlot
  ∧ opAt fork code p19 = some (.push 1)
  ∧ pushData code p19 1 = 32
  ∧ opAt fork code p21 = some .mstore
  ∧ opAt fork code p22 = some (.push 1)
  ∧ pushData code p22 1 = 64
  ∧ opAt fork code p24 = some (.dup 0)
  ∧ opAt fork code p25 = some (.dup 2)
  ∧ opAt fork code p26 = some .keccak256
  ∧ opAt fork code p27 = some (.swap 3)
  ∧ opAt fork code p28 = some (.swap 0)
  ∧ opAt fork code p29 = some (.swap 3)
  ∧ opAt fork code p30 = some .sstore

@[reducible] def solcSingleMappingStoreDebitOutPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p21 := p19 + 2
  let p22 := p21 + 1
  let p24 := p22 + 2
  let p25 := p24 + 1
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  p30 + 1

set_option maxHeartbeats 1000000 in
theorem RD.solcSingleMappingStoreDebitMemSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {baseSlot newValue value aux key ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (newValue :: value :: aux :: key :: ret :: R) (twoWordHashMem key baseSlot mem) rdata σ C)
    (hwf : solcSingleMappingStoreDebitMemWf fork code pc baseSlot)
    (hmem : mem.size = 96)
    (hcanonKey : key.toNat < 2 ^ 160)
    (hov : R.length + 16 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 (solcSingleMappingStoreDebitOutPc pc) ((0 : U256) :: solcAddrMask :: (64 : U256) :: value :: aux :: key :: ret :: R) (twoWordHashMem key baseSlot (twoWordHashMem key baseSlot mem)) rdata (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot baseSlot key)) newValue) C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, hd11, hd12, ha12, hd14, hd15, hd16, hd17, ha17, hd19, ha19, hd21, hd22, ha22, hd24, hd25, hd26, hd27, hd28, hd29, hd30⟩
  have hmask : bitwiseAnd key solcAddrMask = key :=
    solcAddrMask_clean hcanonKey
  have hmaskLiteral :
      bitwiseAnd key (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) =
        key := by
    rw [show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      solcAddrMask from by decide]
    exact hmask
  have hbaseSize : (twoWordHashMem key baseSlot mem).size = 96 :=
    (by rw [size_twoWordHashMem (by rw [hmem]) (by rw [hmem]; omega), hmem])
  have rdMasked := h
      |>.jumpdest hd0
      |>.push1 1 hd1 ha1 (by rd_ov)
      |>.push1 1 hd3 ha3 (by rd_ov)
      |>.push1 160 hd5 ha5 (by rd_ov)
      |>.shl hd7
      |>.sub hd8
      |>.dup1 hd9 (by rd_ov)
      |>.dup6 hd10 (by rd_ov)
      |>.and hd11
  rw [hmaskLiteral] at rdMasked
  have rdMstore0Prefix := rdMasked
      |>.push1 0 hd12 ha12 (by rd_ov)
      |>.swap1 hd14
      |>.dup2 hd15 (by rd_ov)
  have rdAfterKey := rdMstore0Prefix.mstoreW hd16
  have rdMstoreSlotPrefix := rdAfterKey
      |>.push1 baseSlot hd17 ha17 (by rd_ov)
      |>.push1 32 hd19 ha19 (by rd_ov)
  have rdHashMem := rdMstoreSlotPrefix.mstoreW hd21
  have rdKeccakPrefix := rdHashMem
      |>.push1 64 hd22 ha22 (by rd_ov)
      |>.dup1 hd24 (by rd_ov)
      |>.dup3 hd25 (by rd_ov)
  have rdSlot := rdKeccakPrefix.keccakHolds hd26 (by solc_holds) (by simp) rfl
  have rdBeforeStore := rdSlot
      |>.swap4 hd27
      |>.swap1 hd28
      |>.swap4 hd29
  by_cases hperm : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rdBeforeStore.sstoreStatic hd30 (by simpa using hperm)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdOut⟩ := rdBeforeStore.sstore hd30 hperm
  exact ⟨_, rdOut⟩

theorem RD.solcSingleMappingStoreDebitMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {baseSlot newValue value aux key ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (newValue :: value :: aux :: key :: ret :: R) (twoWordHashMem key baseSlot mem) rdata σ C)
    (hwf : solcSingleMappingStoreDebitMemWf fork code pc baseSlot)
    (hmem : mem.size = 96)
    (hperm : ee.isStatic = false)
    (hcanonKey : key.toNat < 2 ^ 160)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcSingleMappingStoreDebitOutPc pc) ((0 : U256) :: solcAddrMask :: (64 : U256) :: value :: aux :: key :: ret :: R) (twoWordHashMem key baseSlot (twoWordHashMem key baseSlot mem)) rdata (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot baseSlot key)) newValue) C' :=
  staticSplit_live hperm (RD.solcSingleMappingStoreDebitMemSplit h hwf hmem hcanonKey hov)

@[reducible] def solcSingleMappingStoreCreditMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p21 := p19 + 2
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p26 := p24 + 2
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.dup 0)
  ∧ opAt fork code p10 = some (.dup 4)
  ∧ opAt fork code p11 = some .and
  ∧ opAt fork code p12 = some (.push 1)
  ∧ pushData code p12 1 = 0
  ∧ opAt fork code p14 = some (.dup 1)
  ∧ opAt fork code p15 = some (.dup 1)
  ∧ opAt fork code p16 = some .mstore
  ∧ opAt fork code p17 = some (.push 1)
  ∧ pushData code p17 1 = baseSlot
  ∧ opAt fork code p19 = some (.push 1)
  ∧ pushData code p19 1 = 32
  ∧ opAt fork code p21 = some (.swap 0)
  ∧ opAt fork code p22 = some (.dup 1)
  ∧ opAt fork code p23 = some .mstore
  ∧ opAt fork code p24 = some (.push 1)
  ∧ pushData code p24 1 = 64
  ∧ opAt fork code p26 = some (.swap 1)
  ∧ opAt fork code p27 = some (.dup 2)
  ∧ opAt fork code p28 = some (.swap 0)
  ∧ opAt fork code p29 = some .keccak256
  ∧ opAt fork code p30 = some (.swap 4)
  ∧ opAt fork code p31 = some (.swap 0)
  ∧ opAt fork code p32 = some (.swap 4)
  ∧ opAt fork code p33 = some .sstore

@[reducible] def solcSingleMappingStoreCreditOutPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p21 := p19 + 2
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p26 := p24 + 2
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  p33 + 1

set_option maxHeartbeats 1000000 in
@[reducible] def solcNestedMappingStoreInnerHashWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p21 := p19 + 2
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p26 := p24 + 2
  let p27 := p26 + 1
  let p28 := p27 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.dup 0)
  ∧ opAt fork code p10 = some (.dup 4)
  ∧ opAt fork code p11 = some .and
  ∧ opAt fork code p12 = some (.push 1)
  ∧ pushData code p12 1 = 0
  ∧ opAt fork code p14 = some (.dup 1)
  ∧ opAt fork code p15 = some (.dup 1)
  ∧ opAt fork code p16 = some .mstore
  ∧ opAt fork code p17 = some (.push 1)
  ∧ pushData code p17 1 = baseSlot
  ∧ opAt fork code p19 = some (.push 1)
  ∧ pushData code p19 1 = 32
  ∧ opAt fork code p21 = some (.swap 0)
  ∧ opAt fork code p22 = some (.dup 1)
  ∧ opAt fork code p23 = some .mstore
  ∧ opAt fork code p24 = some (.push 1)
  ∧ pushData code p24 1 = 64
  ∧ opAt fork code p26 = some (.dup 0)
  ∧ opAt fork code p27 = some (.dup 3)
  ∧ opAt fork code p28 = some .keccak256

@[reducible] def solcNestedMappingStoreInnerHashOutPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p14 := p12 + 2
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p19 := p17 + 2
  let p21 := p19 + 2
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p26 := p24 + 2
  let p27 := p26 + 1
  let p28 := p27 + 1
  p28 + 1

theorem RD.solcNestedMappingStoreInnerHash {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {baseSlot value spender owner ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (value :: spender :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingStoreInnerHashWf fork code pc baseSlot)
    (hmem : mem.size = 96)
    (hcanonOwner : owner.toNat < 2 ^ 160)
    (hov : R.length + 13 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcNestedMappingStoreInnerHashOutPc pc) (solcMappingSlot baseSlot owner :: (64 : U256) :: (32 : U256) :: (0 : U256) :: owner ::
        solcAddrMask :: value :: spender :: owner :: ret :: R) (twoWordHashMem owner baseSlot mem) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, hd11, hd12, ha12, hd14, hd15, hd16, hd17, ha17, hd19, ha19, hd21, hd22, hd23, hd24, ha24, hd26, hd27, hd28⟩
  have hmask :
      bitwiseAnd (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) owner =
        owner := by
    rw [show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      solcAddrMask from by decide]
    exact solcAddrMask_clean_left hcanonOwner
  have rdMasked := h
      |>.jumpdest hd0
      |>.push1 1 hd1 ha1 (by rd_ov)
      |>.push1 1 hd3 ha3 (by rd_ov)
      |>.push1 160 hd5 ha5 (by rd_ov)
      |>.shl hd7
      |>.sub hd8
      |>.dup1 hd9 (by rd_ov)
      |>.dup5 hd10 (by rd_ov)
      |>.and hd11
  rw [u256_land_comm owner (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))),
    hmask] at rdMasked
  have rdMstore0Prefix := rdMasked
      |>.push1 0 hd12 ha12 (by rd_ov)
      |>.dup2 hd14 (by rd_ov)
      |>.dup2 hd15 (by rd_ov)
  have rdInnerKey := rdMstore0Prefix.mstoreW hd16
  have rdInnerMemPrefix := rdInnerKey
      |>.push1 baseSlot hd17 ha17 (by rd_ov)
      |>.push1 32 hd19 ha19 (by rd_ov)
      |>.swap1 hd21
      |>.dup2 hd22 (by rd_ov)
  have rdInnerMem := rdInnerMemPrefix.mstoreW hd23
  have rdInnerHashPrefix := rdInnerMem
      |>.push1 64 hd24 ha24 (by rd_ov)
      |>.dup1 hd26 (by rd_ov)
      |>.dup4 hd27 (by rd_ov)
  exact ⟨_, rdInnerHashPrefix.keccakHolds hd28 (by solc_holds) (by simp) rfl⟩

@[reducible] def solcNestedMappingStoreOuterSstoreWf
    (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p15 := p14 + 1
  opAt fork code pc = some (.swap 4)
  ∧ opAt fork code p1 = some (.dup 7)
  ∧ opAt fork code p2 = some .and
  ∧ opAt fork code p3 = some (.dup 0)
  ∧ opAt fork code p4 = some (.dup 4)
  ∧ opAt fork code p5 = some .mstore
  ∧ opAt fork code p6 = some (.swap 4)
  ∧ opAt fork code p7 = some (.dup 2)
  ∧ opAt fork code p8 = some .mstore
  ∧ opAt fork code p9 = some (.swap 1)
  ∧ opAt fork code p10 = some (.dup 2)
  ∧ opAt fork code p11 = some (.swap 0)
  ∧ opAt fork code p12 = some .keccak256
  ∧ opAt fork code p13 = some (.dup 5)
  ∧ opAt fork code p14 = some (.swap 0)
  ∧ opAt fork code p15 = some .sstore

@[reducible] def solcNestedMappingStoreOuterSstoreOutPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p15 := p14 + 1
  p15 + 1

theorem RD.solcNestedMappingStoreOuterSstoreSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {innerSlot value spender owner ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (innerSlot :: (64 : U256) :: (32 : U256) :: (0 : U256) :: owner :: solcAddrMask ::
        value :: spender :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingStoreOuterSstoreWf fork code pc)
    (hmem : mem.size = 96)
    (hcanonSpender : spender.toNat < 2 ^ 160)
    (hov : R.length + 13 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 (solcNestedMappingStoreOuterSstoreOutPc pc) ((32 : U256) :: (64 : U256) :: owner :: spender :: value :: spender :: owner :: ret :: R) (twoWordHashMem spender innerSlot mem) rdata (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot innerSlot spender)) value) C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hmask : bitwiseAnd spender solcAddrMask = spender :=
    solcAddrMask_clean hcanonSpender
  have rdMasked := h
      |>.swap5 hd0
      |>.dup8 hd1 (by rd_ov)
      |>.and hd2
  rw [hmask] at rdMasked
  have rdOuterKeyPrefix := rdMasked
      |>.dup1 hd3 (by rd_ov)
      |>.dup5 hd4 (by rd_ov)
  have rdOuterKey := rdOuterKeyPrefix.mstoreW hd5
  have rdOuterMemPrefix := rdOuterKey
      |>.swap5 hd6
      |>.dup3 hd7 (by rd_ov)
  have rdOuterMem := rdOuterMemPrefix.mstoreW hd8
  have rdHashPrefix := rdOuterMem
      |>.swap2 hd9
      |>.dup3 hd10 (by rd_ov)
      |>.swap1 hd11
  have rdSlot := rdHashPrefix.keccakHolds hd12 (by solc_holds) (by simp) rfl
  have rdBeforeStore := rdSlot
      |>.dup6 hd13 (by rd_ov)
      |>.swap1 hd14
  by_cases hperm : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rdBeforeStore.sstoreStatic hd15 (by simpa using hperm)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdOut⟩ := rdBeforeStore.sstore hd15 hperm
  exact ⟨_, rdOut⟩

theorem RD.solcNestedMappingStoreOuterSstore {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {innerSlot value spender owner ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (innerSlot :: (64 : U256) :: (32 : U256) :: (0 : U256) :: owner :: solcAddrMask ::
        value :: spender :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingStoreOuterSstoreWf fork code pc)
    (hmem : mem.size = 96)
    (hperm : ee.isStatic = false)
    (hcanonSpender : spender.toNat < 2 ^ 160)
    (hov : R.length + 13 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcNestedMappingStoreOuterSstoreOutPc pc) ((32 : U256) :: (64 : U256) :: owner :: spender :: value :: spender :: owner :: ret :: R) (twoWordHashMem spender innerSlot mem) rdata (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot innerSlot spender)) value) C' :=
  staticSplit_live hperm (RD.solcNestedMappingStoreOuterSstoreSplit h hwf hmem hcanonSpender hov)

def solcNestedMappingCallerHashMem
    (baseSlot owner : U256) (ee : Message fork) (mem : ByteArray) : ByteArray :=
  twoWordHashMem (solcSourceWord ee) (solcMappingSlot baseSlot owner)
    (twoWordHashMem owner baseSlot mem)

@[reducible] def solcNestedMappingCallerStoreMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p18 := p16 + 2
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p25 := p23 + 2
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  let p34 := p33 + 1
  let p35 := p34 + 1
  let p36 := p35 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.dup 5)
  ∧ opAt fork code p10 = some .and
  ∧ opAt fork code p11 = some (.push 1)
  ∧ pushData code p11 1 = 0
  ∧ opAt fork code p13 = some (.swap 0)
  ∧ opAt fork code p14 = some (.dup 1)
  ∧ opAt fork code p15 = some .mstore
  ∧ opAt fork code p16 = some (.push 1)
  ∧ pushData code p16 1 = baseSlot
  ∧ opAt fork code p18 = some (.push 1)
  ∧ pushData code p18 1 = 32
  ∧ opAt fork code p20 = some (.swap 0)
  ∧ opAt fork code p21 = some (.dup 1)
  ∧ opAt fork code p22 = some .mstore
  ∧ opAt fork code p23 = some (.push 1)
  ∧ pushData code p23 1 = 64
  ∧ opAt fork code p25 = some (.dup 0)
  ∧ opAt fork code p26 = some (.dup 3)
  ∧ opAt fork code p27 = some .keccak256
  ∧ opAt fork code p28 = some .caller
  ∧ opAt fork code p29 = some (.dup 4)
  ∧ opAt fork code p30 = some .mstore
  ∧ opAt fork code p31 = some (.swap 0)
  ∧ opAt fork code p32 = some (.swap 1)
  ∧ opAt fork code p33 = some .mstore
  ∧ opAt fork code p34 = some (.swap 0)
  ∧ opAt fork code p35 = some .keccak256
  ∧ opAt fork code p36 = some .sstore

@[reducible] def solcNestedMappingCallerStoreMemOutPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p18 := p16 + 2
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p25 := p23 + 2
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  let p34 := p33 + 1
  let p35 := p34 + 1
  let p36 := p35 + 1
  p36 + 1

set_option maxHeartbeats 1000000 in
theorem RD.solcNestedMappingCallerStoreMemSplit
    {code : ByteArray} {g : Nat} {s0 : Evm fork Nat} {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot newValue discard value aux owner ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (newValue :: discard :: value :: aux :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingCallerStoreMemWf fork code pc baseSlot)
    (hmem : mem.size = 96)
    (hcanonOwner : owner.toNat < 2 ^ 160)
    (hov : R.length + 16 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 (solcNestedMappingCallerStoreMemOutPc pc) (discard :: value :: aux :: owner :: ret :: R) (solcNestedMappingCallerHashMem baseSlot owner ee mem) rdata (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot (solcMappingSlot baseSlot owner) (solcSourceWord ee))) newValue) C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, hd11, ha11, hd13, hd14, hd15, hd16, ha16, hd18, ha18, hd20, hd21, hd22, hd23, ha23, hd25, hd26, hd27, hd28, hd29, hd30, hd31, hd32, hd33, hd34, hd35, hd36⟩
  have hmask : bitwiseAnd owner solcAddrMask = owner :=
    solcAddrMask_clean hcanonOwner
  have hmaskLiteral :
      bitwiseAnd owner (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) =
        owner := by
    rw [show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      solcAddrMask from by decide]
    exact hmask
  have hinnerSize : (twoWordHashMem owner baseSlot mem).size = 96 :=
    (by rw [size_twoWordHashMem (by rw [hmem]) (by rw [hmem]; omega), hmem])
  have rdMasked := h
      |>.jumpdest hd0
      |>.push1 1 hd1 ha1 (by rd_ov)
      |>.push1 1 hd3 ha3 (by rd_ov)
      |>.push1 160 hd5 ha5 (by rd_ov)
      |>.shl hd7
      |>.sub hd8
      |>.dup6 hd9 (by rd_ov)
      |>.and hd10
  rw [hmaskLiteral] at rdMasked
  have rdMstore0Prefix := rdMasked
      |>.push1 0 hd11 ha11 (by rd_ov)
      |>.swap1 hd13
      |>.dup2 hd14 (by rd_ov)
  have rdInnerKey := rdMstore0Prefix.mstoreW hd15
  have rdInnerMemPrefix := rdInnerKey
      |>.push1 baseSlot hd16 ha16 (by rd_ov)
      |>.push1 32 hd18 ha18 (by rd_ov)
      |>.swap1 hd20
      |>.dup2 hd21 (by rd_ov)
  have rdInnerMem := rdInnerMemPrefix.mstoreW hd22
  have rdInnerHashPrefix := rdInnerMem
      |>.push1 64 hd23 ha23 (by rd_ov)
      |>.dup1 hd25 (by rd_ov)
      |>.dup4 hd26 (by rd_ov)
  have rdInnerHash := rdInnerHashPrefix.keccakHolds hd27 (by solc_holds) (by simp) rfl
  have rdCaller := rdInnerHash
      |>.caller hd28 (by rd_ov)
      |>.dup5 hd29 (by rd_ov)
  have rdOuterKey := rdCaller.mstoreW hd30
  have rdOuterMemPrefix := rdOuterKey
      |>.swap1 hd31
      |>.swap2 hd32
  have rdOuterMem := rdOuterMemPrefix.mstoreW hd33
  have rdOuterHashPrefix := rdOuterMem
      |>.swap1 hd34
  have rdOuterHash := rdOuterHashPrefix.keccakHolds hd35 (by solc_holds) (by simp) rfl
  by_cases hperm : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rdOuterHash.sstoreStatic hd36 (by simpa using hperm)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdOut⟩ := rdOuterHash.sstore hd36 hperm
  exact ⟨_, rdOut⟩

theorem RD.solcNestedMappingCallerStoreMem
    {code : ByteArray} {g : Nat} {s0 : Evm fork Nat} {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot newValue discard value aux owner ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (newValue :: discard :: value :: aux :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingCallerStoreMemWf fork code pc baseSlot)
    (hmem : mem.size = 96)
    (hperm : ee.isStatic = false)
    (hcanonOwner : owner.toNat < 2 ^ 160)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcNestedMappingCallerStoreMemOutPc pc) (discard :: value :: aux :: owner :: ret :: R) (solcNestedMappingCallerHashMem baseSlot owner ee mem) rdata (sstoreState σ ee.currentTarget (U256.toBeBytes (solcMappingSlot (solcMappingSlot baseSlot owner) (solcSourceWord ee))) newValue) C' :=
  staticSplit_live hperm (RD.solcNestedMappingCallerStoreMemSplit h hwf hmem hcanonOwner hov)

@[reducible] def solcNestedMappingCallerLoadWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p18 := p16 + 2
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p25 := p23 + 2
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  let p34 := p33 + 1
  let p35 := p34 + 1
  let p36 := p35 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = 1
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 1
  ∧ opAt fork code p5 = some (.push 1)
  ∧ pushData code p5 1 = 160
  ∧ opAt fork code p7 = some .shl
  ∧ opAt fork code p8 = some .sub
  ∧ opAt fork code p9 = some (.dup 3)
  ∧ opAt fork code p10 = some .and
  ∧ opAt fork code p11 = some (.push 1)
  ∧ pushData code p11 1 = 0
  ∧ opAt fork code p13 = some (.swap 0)
  ∧ opAt fork code p14 = some (.dup 1)
  ∧ opAt fork code p15 = some .mstore
  ∧ opAt fork code p16 = some (.push 1)
  ∧ pushData code p16 1 = baseSlot
  ∧ opAt fork code p18 = some (.push 1)
  ∧ pushData code p18 1 = 32
  ∧ opAt fork code p20 = some (.swap 0)
  ∧ opAt fork code p21 = some (.dup 1)
  ∧ opAt fork code p22 = some .mstore
  ∧ opAt fork code p23 = some (.push 1)
  ∧ pushData code p23 1 = 64
  ∧ opAt fork code p25 = some (.dup 0)
  ∧ opAt fork code p26 = some (.dup 3)
  ∧ opAt fork code p27 = some .keccak256
  ∧ opAt fork code p28 = some .caller
  ∧ opAt fork code p29 = some (.dup 4)
  ∧ opAt fork code p30 = some .mstore
  ∧ opAt fork code p31 = some (.swap 0)
  ∧ opAt fork code p32 = some (.swap 1)
  ∧ opAt fork code p33 = some .mstore
  ∧ opAt fork code p34 = some (.dup 1)
  ∧ opAt fork code p35 = some .keccak256
  ∧ opAt fork code p36 = some .sload

@[reducible] def solcNestedMappingCallerLoadOutPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p7 := p5 + 2
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p13 := p11 + 2
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p16 := p15 + 1
  let p18 := p16 + 2
  let p20 := p18 + 2
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p25 := p23 + 2
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  let p34 := p33 + 1
  let p35 := p34 + 1
  let p36 := p35 + 1
  p36 + 1

set_option maxHeartbeats 1000000 in
theorem RD.solcNestedMappingCallerLoad {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot value aux owner ret : U256} {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (value :: aux :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingCallerLoadWf fork code pc baseSlot)
    (hmem : mem.size = 96)
    (hcanonOwner : owner.toNat < 2 ^ 160)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcNestedMappingCallerLoadOutPc pc) (solcSlotWord σ ee (solcMappingSlot (solcMappingSlot baseSlot owner) (solcSourceWord ee)) ::
        (0 : U256) :: value :: aux :: owner :: ret :: R) (solcNestedMappingCallerHashMem baseSlot owner ee mem) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, ha5, hd7, hd8, hd9, hd10, hd11, ha11, hd13, hd14, hd15, hd16, ha16, hd18, ha18, hd20, hd21, hd22, hd23, ha23, hd25, hd26, hd27, hd28, hd29, hd30, hd31, hd32, hd33, hd34, hd35, hd36⟩
  have hmask : bitwiseAnd owner solcAddrMask = owner :=
    solcAddrMask_clean hcanonOwner
  have hmaskLiteral :
      bitwiseAnd owner (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) =
        owner := by
    rw [show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      solcAddrMask from by decide]
    exact hmask
  have hinnerSize : (twoWordHashMem owner baseSlot mem).size = 96 :=
    (by rw [size_twoWordHashMem (by rw [hmem]) (by rw [hmem]; omega), hmem])
  have rdMasked := h
      |>.jumpdest hd0
      |>.push1 1 hd1 ha1 (by rd_ov)
      |>.push1 1 hd3 ha3 (by rd_ov)
      |>.push1 160 hd5 ha5 (by rd_ov)
      |>.shl hd7
      |>.sub hd8
      |>.dup4 hd9 (by rd_ov)
      |>.and hd10
  rw [hmaskLiteral] at rdMasked
  have rdMstore0Prefix := rdMasked
      |>.push1 0 hd11 ha11 (by rd_ov)
      |>.swap1 hd13
      |>.dup2 hd14 (by rd_ov)
  have rdInnerKey := rdMstore0Prefix.mstoreW hd15
  have rdInnerMemPrefix := rdInnerKey
      |>.push1 baseSlot hd16 ha16 (by rd_ov)
      |>.push1 32 hd18 ha18 (by rd_ov)
      |>.swap1 hd20
      |>.dup2 hd21 (by rd_ov)
  have rdInnerMem := rdInnerMemPrefix.mstoreW hd22
  have rdInnerHashPrefix := rdInnerMem
      |>.push1 64 hd23 ha23 (by rd_ov)
      |>.dup1 hd25 (by rd_ov)
      |>.dup4 hd26 (by rd_ov)
  have rdInnerHash := rdInnerHashPrefix.keccakHolds hd27 (by solc_holds) (by simp) rfl
  have rdCaller := rdInnerHash
      |>.caller hd28 (by rd_ov)
      |>.dup5 hd29 (by rd_ov)
  have rdOuterKey := rdCaller.mstoreW hd30
  have rdOuterMemPrefix := rdOuterKey
      |>.swap1 hd31
      |>.swap2 hd32
  have rdOuterMem := rdOuterMemPrefix.mstoreW hd33
  have rdOuterHashPrefix := rdOuterMem
      |>.dup2 hd34 (by rd_ov)
  have rdOuterHash := rdOuterHashPrefix.keccakHolds hd35 (by solc_holds) (by simp) rfl
  obtain ⟨_, _, rdLoaded⟩ := rdOuterHash.sload hd36 (by rd_ov)
  exact ⟨_, rdLoaded⟩

@[reducible] def solcUintMaxEqBranchWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (targetPc : U256) : Prop :=
  let p2 := pc + 2
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p7 := p4 + 3
  opAt fork code pc = some (.push 1)
  ∧ pushData code pc 1 = 0
  ∧ opAt fork code p2 = some .not
  ∧ opAt fork code p3 = some .eq
  ∧ opAt fork code p4 = some (.push 2)
  ∧ pushData code p4 2 = targetPc
  ∧ opAt fork code p7 = some .jumpi

theorem RD.solcUintMaxEqBranchTrue {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {targetPc word discard : U256}
    {R : List U256} {mem : ByteArray} {rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (word :: discard :: R) mem rdata acc C)
    (hwf : solcUintMaxEqBranchWf fork code pc targetPc)
    (hmax : word.toNat = 2 ^ 256 - 1)
    (htarget : isValidJumpDest (validJumpDestinations code) targetPc.toNat = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 targetPc.toNat (discard :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, ha0, hd2, hd3, hd4, ha4, hd7⟩
  have hlnot0 : (bitwiseNot (0 : U256)).toNat = 2 ^ 256 - 1 := by
    decide
  have hword : word = bitwiseNot (0 : U256) := by
    apply BitVec.eq_of_toNat_eq
    rw [hmax, hlnot0]
  have heq : equal (bitwiseNot (0 : U256)) word = (1 : U256) := by
    rw [hword]
    exact uInt256_eq_self _
  have rdEq := h
      |>.push1 0 hd0 ha0 (by rd_ov)
      |>.not hd2
      |>.eq hd3
  rw [heq] at rdEq
  have rdTarget := rdEq
      |>.push2 targetPc hd4 ha4 (by rd_ov)
      |>.jumpiT hd7 (by decide) htarget
  exact ⟨_, rdTarget⟩

@[reducible] def solcUintMaxEqBranchFallthroughPc (pc : Nat) : Nat :=
  let p2 := pc + 2
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p7 := p4 + 3
  p7 + 1

theorem RD.solcUintMaxEqBranchFalse {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {targetPc word discard : U256}
    {R : List U256} {mem : ByteArray} {rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (word :: discard :: R) mem rdata acc C)
    (hwf : solcUintMaxEqBranchWf fork code pc targetPc)
    (hnotMax : word.toNat ≠ 2 ^ 256 - 1)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcUintMaxEqBranchFallthroughPc pc) (discard :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, ha0, hd2, hd3, hd4, ha4, hd7⟩
  have hlnot0 : (bitwiseNot (0 : U256)).toNat = 2 ^ 256 - 1 := by
    decide
  have hneq : bitwiseNot (0 : U256) ≠ word := by
    intro hword
    apply hnotMax
    rw [← hword, hlnot0]
  have heq : equal (bitwiseNot (0 : U256)) word = (0 : U256) :=
    by unfold equal; rw [if_neg hneq]
  have rdEq := h
      |>.push1 0 hd0 ha0 (by rd_ov)
      |>.not hd2
      |>.eq hd3
  rw [heq] at rdEq
  have rdTarget := rdEq
      |>.push2 targetPc hd4 ha4 (by rd_ov)
  have rdFallthrough := rdTarget.jumpiNT hd7 (by decide)
  exact ⟨_, rdFallthrough⟩

@[reducible] def solcNestedMappingCallerReloadToRoutineMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot contPc routinePc : U256) : Prop :=
  let p2 := pc + 2
  let p4 := p2 + 2
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p12 := p10 + 2
  let p13 := p12 + 1
  let p14 := p13 + 1
  let p15 := p14 + 1
  let p17 := p15 + 2
  let p19 := p17 + 2
  let p20 := p19 + 1
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p24 := p22 + 2
  let p25 := p24 + 1
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  let p29 := p28 + 1
  let p30 := p29 + 1
  let p31 := p30 + 1
  let p32 := p31 + 1
  let p33 := p32 + 1
  let p34 := p33 + 1
  let p35 := p34 + 1
  let p36 := p35 + 1
  let p39 := p36 + 3
  let p40 := p39 + 1
  let p41 := p40 + 1
  let p46 := p41 + 5
  let p49 := p46 + 3
  let p50 := p49 + 1
  opAt fork code pc = some (.push 1)
  ∧ pushData code pc 1 = 1
  ∧ opAt fork code p2 = some (.push 1)
  ∧ pushData code p2 1 = 1
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = 160
  ∧ opAt fork code p6 = some .shl
  ∧ opAt fork code p7 = some .sub
  ∧ opAt fork code p8 = some (.dup 4)
  ∧ opAt fork code p9 = some .and
  ∧ opAt fork code p10 = some (.push 1)
  ∧ pushData code p10 1 = 0
  ∧ opAt fork code p12 = some (.swap 0)
  ∧ opAt fork code p13 = some (.dup 1)
  ∧ opAt fork code p14 = some .mstore
  ∧ opAt fork code p15 = some (.push 1)
  ∧ pushData code p15 1 = baseSlot
  ∧ opAt fork code p17 = some (.push 1)
  ∧ pushData code p17 1 = 32
  ∧ opAt fork code p19 = some (.swap 0)
  ∧ opAt fork code p20 = some (.dup 1)
  ∧ opAt fork code p21 = some .mstore
  ∧ opAt fork code p22 = some (.push 1)
  ∧ pushData code p22 1 = 64
  ∧ opAt fork code p24 = some (.dup 0)
  ∧ opAt fork code p25 = some (.dup 3)
  ∧ opAt fork code p26 = some .keccak256
  ∧ opAt fork code p27 = some .caller
  ∧ opAt fork code p28 = some (.dup 4)
  ∧ opAt fork code p29 = some .mstore
  ∧ opAt fork code p30 = some (.swap 0)
  ∧ opAt fork code p31 = some (.swap 1)
  ∧ opAt fork code p32 = some .mstore
  ∧ opAt fork code p33 = some (.swap 0)
  ∧ opAt fork code p34 = some .keccak256
  ∧ opAt fork code p35 = some .sload
  ∧ opAt fork code p36 = some (.push 2)
  ∧ pushData code p36 2 = contPc
  ∧ opAt fork code p39 = some (.swap 0)
  ∧ opAt fork code p40 = some (.dup 3)
  ∧ opAt fork code p41 = some (.push 4)
  ∧ pushData code p41 4 = 0xffffffff
  ∧ opAt fork code p46 = some (.push 2)
  ∧ pushData code p46 2 = routinePc
  ∧ opAt fork code p49 = some .and
  ∧ opAt fork code p50 = some .jump

set_option maxHeartbeats 1000000 in
theorem RD.solcNestedMappingCallerReloadToRoutineMem
    {code : ByteArray} {g : Nat} {s0 : Evm fork Nat} {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot contPc routinePc discard value aux owner ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (discard :: value :: aux :: owner :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingCallerReloadToRoutineMemWf fork code pc baseSlot contPc routinePc)
    (hmem : mem.size = 96)
    (hcanonOwner : owner.toNat < 2 ^ 160)
    (hroutine : isValidJumpDest (validJumpDestinations code) routinePc.toNat = true)
    (hroutineMask : bitwiseAnd routinePc (0xffffffff : U256) = routinePc)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 routinePc.toNat (value ::
        solcSlotWord σ ee (solcMappingSlot (solcMappingSlot baseSlot owner) (solcSourceWord ee)) ::
        contPc :: discard :: value :: aux :: owner :: ret :: R) (solcNestedMappingCallerHashMem baseSlot owner ee mem) rdata σ C' := by
  rcases hwf with ⟨hd0, ha0, hd2, ha2, hd4, ha4, hd6, hd7, hd8, hd9, hd10, ha10, hd12, hd13, hd14, hd15, ha15, hd17, ha17, hd19, hd20, hd21, hd22, ha22, hd24, hd25, hd26, hd27, hd28, hd29, hd30, hd31, hd32, hd33, hd34, hd35, hd36, ha36, hd39, hd40, hd41, ha41, hd46, ha46, hd49, hd50⟩
  have hmask : bitwiseAnd owner solcAddrMask = owner :=
    solcAddrMask_clean hcanonOwner
  have hmaskLiteral :
      bitwiseAnd owner (((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) =
        owner := by
    rw [show ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      solcAddrMask from by decide]
    exact hmask
  have hinnerSize : (twoWordHashMem owner baseSlot mem).size = 96 :=
    (by rw [size_twoWordHashMem (by rw [hmem]) (by rw [hmem]; omega), hmem])
  have rdMasked := h
      |>.push1 1 hd0 ha0 (by rd_ov)
      |>.push1 1 hd2 ha2 (by rd_ov)
      |>.push1 160 hd4 ha4 (by rd_ov)
      |>.shl hd6
      |>.sub hd7
      |>.dup5 hd8 (by rd_ov)
      |>.and hd9
  rw [hmaskLiteral] at rdMasked
  have rdMstore0Prefix := rdMasked
      |>.push1 0 hd10 ha10 (by rd_ov)
      |>.swap1 hd12
      |>.dup2 hd13 (by rd_ov)
  have rdInnerKey := rdMstore0Prefix.mstoreW hd14
  have rdInnerMemPrefix := rdInnerKey
      |>.push1 baseSlot hd15 ha15 (by rd_ov)
      |>.push1 32 hd17 ha17 (by rd_ov)
      |>.swap1 hd19
      |>.dup2 hd20 (by rd_ov)
  have rdInnerMem := rdInnerMemPrefix.mstoreW hd21
  have rdInnerHashPrefix := rdInnerMem
      |>.push1 64 hd22 ha22 (by rd_ov)
      |>.dup1 hd24 (by rd_ov)
      |>.dup4 hd25 (by rd_ov)
  have rdInnerHash := rdInnerHashPrefix.keccakHolds hd26 (by solc_holds) (by simp) rfl
  have rdCaller := rdInnerHash
      |>.caller hd27 (by rd_ov)
      |>.dup5 hd28 (by rd_ov)
  have rdOuterKey := rdCaller.mstoreW hd29
  have rdOuterMemPrefix := rdOuterKey
      |>.swap1 hd30
      |>.swap2 hd31
  have rdOuterMem := rdOuterMemPrefix.mstoreW hd32
  have rdOuterHashPrefix := rdOuterMem
      |>.swap1 hd33
  have rdOuterHash := rdOuterHashPrefix.keccakHolds hd34 (by solc_holds) (by simp) rfl
  obtain ⟨_, _, rdLoaded⟩ := rdOuterHash.sload hd35 (by rd_ov)
  have rdJump := rdLoaded
      |>.push2 contPc hd36 ha36 (by rd_ov)
      |>.swap1 hd39
      |>.dup4 hd40 (by rd_ov)
      |>.push4 0xffffffff hd41 ha41 (by rd_ov)
      |>.push2 routinePc hd46 ha46 (by rd_ov)
      |>.and hd49
  rw [hroutineMask] at rdJump
  exact ⟨_, rdJump.jump hd50 hroutine⟩

@[reducible] def solcPreparedSingleMappingLoadToRoutineMemWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (afterLoadPc routinePc : U256) : Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p10 := p7 + 3
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p17 := p12 + 5
  let p20 := p17 + 3
  let p21 := p20 + 1
  opAt fork code pc = some (.swap 0)
  ∧ opAt fork code p1 = some (.dup 4)
  ∧ opAt fork code p2 = some .and
  ∧ opAt fork code p3 = some (.dup 1)
  ∧ opAt fork code p4 = some .mstore
  ∧ opAt fork code p5 = some .keccak256
  ∧ opAt fork code p6 = some .sload
  ∧ opAt fork code p7 = some (.push 2)
  ∧ pushData code p7 2 = afterLoadPc
  ∧ opAt fork code p10 = some (.swap 0)
  ∧ opAt fork code p11 = some (.dup 2)
  ∧ opAt fork code p12 = some (.push 4)
  ∧ pushData code p12 4 = 0xffffffff
  ∧ opAt fork code p17 = some (.push 2)
  ∧ pushData code p17 2 = routinePc
  ∧ opAt fork code p20 = some .and
  ∧ opAt fork code p21 = some .jump

set_option maxHeartbeats 1000000 in
@[reducible] def solcSingleMappingGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p6 := p5 + 1
  let p8 := p6 + 2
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
  ∧ pushData code p1 1 = baseSlot
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 32
  ∧ opAt fork code p5 = some .mstore
  ∧ opAt fork code p6 = some (.push 1)
  ∧ pushData code p6 1 = 0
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

@[reducible] def solcNestedMappingGetterWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (baseSlot : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p10 := p8 + 2
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p15 := p13 + 2
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p25 := p24 + 1
  let p26 := p25 + 1
  let p27 := p26 + 1
  let p28 := p27 + 1
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = baseSlot
  ∧ opAt fork code p3 = some (.push 1)
  ∧ pushData code p3 1 = 32
  ∧ opAt fork code p5 = some (.swap 0)
  ∧ opAt fork code p6 = some (.dup 1)
  ∧ opAt fork code p7 = some .mstore
  ∧ opAt fork code p8 = some (.push 1)
  ∧ pushData code p8 1 = 0
  ∧ opAt fork code p10 = some (.swap 2)
  ∧ opAt fork code p11 = some (.dup 3)
  ∧ opAt fork code p12 = some .mstore
  ∧ opAt fork code p13 = some (.push 1)
  ∧ pushData code p13 1 = 64
  ∧ opAt fork code p15 = some (.dup 0)
  ∧ opAt fork code p16 = some (.dup 4)
  ∧ opAt fork code p17 = some .keccak256
  ∧ opAt fork code p18 = some (.swap 0)
  ∧ opAt fork code p19 = some (.swap 1)
  ∧ opAt fork code p20 = some .mstore
  ∧ opAt fork code p21 = some (.swap 0)
  ∧ opAt fork code p22 = some (.dup 2)
  ∧ opAt fork code p23 = some .mstore
  ∧ opAt fork code p24 = some (.swap 0)
  ∧ opAt fork code p25 = some .keccak256
  ∧ opAt fork code p26 = some .sload
  ∧ opAt fork code p27 = some (.dup 1)
  ∧ opAt fork code p28 = some .jump

@[reducible] def solcNestedMappingGetterSloadPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p10 := p8 + 2
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p15 := p13 + 2
  let p16 := p15 + 1
  let p17 := p16 + 1
  let p18 := p17 + 1
  let p19 := p18 + 1
  let p20 := p19 + 1
  let p21 := p20 + 1
  let p22 := p21 + 1
  let p23 := p22 + 1
  let p24 := p23 + 1
  let p25 := p24 + 1
  p25 + 1

@[reducible] def solcNestedMappingGetterAfterInnerHashPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p5 := p3 + 2
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p10 := p8 + 2
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p15 := p13 + 2
  let p16 := p15 + 1
  let p17 := p16 + 1
  p17 + 1

theorem RD.solcSingleMappingGetter {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {baseSlot key ret : U256} {R : List U256}
    {rdata : ByteArray} {σ : TransactionState}
    (h : RD fork code ee g s0 pc (key :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcSingleMappingGetterWf fork code pc baseSlot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat (solcSlotWord σ ee (solcMappingSlot baseSlot key) :: ret :: R) (solcMappingHashMem baseSlot key) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, hd6, ha6, hd8, hd9, hd10, hd11, ha11, hd13, hd14, hd15, hd16, hd17⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 baseSlot hd1 ha1 (by rd_ov)
  have rd5 := rd3.push1 32 hd3 ha3 (by rd_ov)
  have rd6 := rd5.mstoreW hd5
  have rd8 := rd6.push1 0 hd6 ha6 (by rd_ov)
  have rd9 := rd8.swap1 hd8
  have rd10 := rd9.dup2 hd9 (by rd_ov)
  have rd11 := rd10.mstoreW hd10
  have rd13 := rd11.push1 64 hd11 ha11 (by rd_ov)
  have rd14 := rd13.swap1 hd13
  have hslot := solcMappingKeccakSlot baseSlot key
  have rd15 := rd14.keccakHolds hd14 (by solc_holds) (by simp) rfl
  obtain ⟨_, _, rd16⟩ := rd15.sload hd15 (by rd_ov)
  have rd17 := rd16.dup2 hd16 (by rd_ov)
  exact ⟨_, rd17.jump hd17 hret⟩

set_option maxHeartbeats 2000000 in
theorem RD.solcNestedMappingInnerHash {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot owner spender ret : U256} {R : List U256} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (spender :: owner :: ret :: R) solcFreePtrMem rdata σ C)
    (hwf : solcNestedMappingGetterWf fork code pc baseSlot)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcNestedMappingGetterAfterInnerHashPc pc) (solcMappingSlot baseSlot owner :: (64 : U256) :: (32 : U256) :: spender :: (0 : U256) :: ret :: R) (solcMappingHashMem baseSlot owner) rdata σ C' := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, ha3, hd5, hd6, hd7, hd8, ha8, hd10, hd11, hd12, hd13, ha13, hd15, hd16, hd17, _hd18, _hd19, _hd20, _hd21, _hd22, _hd23, _hd24, _hd25, _hd26, _hd27, _hd28⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 baseSlot hd1 ha1 (by rd_ov)
  have rd5 := rd3.push1 32 hd3 ha3 (by rd_ov)
  have rd6 := rd5.swap1 hd5
  have rd7 := rd6.dup2 hd6 (by rd_ov)
  have rd9 := rd7.mstoreW hd7
  have rd10 := rd9.push1 0 hd8 ha8 (by rd_ov)
  have rd11 := rd10.swap3 hd10
  have rd12 := rd11.dup4 hd11 (by rd_ov)
  have rd14 := rd12.mstoreW hd12
  have rd15 := rd14.push1 64 hd13 ha13 (by rd_ov)
  have rd16 := rd15.dup1 hd15 (by rd_ov)
  have rd17 := rd16.dup5 hd16 (by rd_ov)
  have hinner := solcMappingKeccakSlot baseSlot owner
  have rd18 := rd17.keccakHolds hd17 (by solc_holds) (by simp) rfl
  exact ⟨_, rd18⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcNestedMappingOuterHash {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat}
    {pc : Nat} {baseSlot owner spender ret : U256} {R : List U256} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 (solcNestedMappingGetterAfterInnerHashPc pc) (solcMappingSlot baseSlot owner :: (64 : U256) :: (32 : U256) :: spender :: (0 : U256) :: ret :: R) (solcMappingHashMem baseSlot owner) rdata σ C)
    (hwf : solcNestedMappingGetterWf fork code pc baseSlot)
    (hov : R.length + 7 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (solcNestedMappingGetterSloadPc pc) (solcMappingSlot (solcMappingSlot baseSlot owner) spender :: ret :: R) (solcNestedMappingHashMem baseSlot owner spender) rdata σ C' := by
  rcases hwf with ⟨_hd0, _hd1, _hd1a, _hd3, _hd3a, _hd5, _hd6, _hd7, _hd8, _hd8a, _hd10, _hd11, _hd12, _hd13, _hd13a, _hd15, _hd16, _hd17, hd18, hd19, hd20, hd21, hd22, hd23, hd24, hd25, _hd26, _hd27, _hd28⟩
  have rd19 := h.swap1 hd18
  have rd20 := rd19.swap2 hd19
  have rd21 := rd20.mstoreW hd20
  have rd22 := rd21.swap1 hd21
  have rd23 := rd22.dup3 hd22 (by rd_ov)
  have rd24 := rd23.mstoreW hd23
  have rd25 := rd24.swap1 hd24
  have hslot := solcNestedMappingKeccakSlot baseSlot owner spender
  have rd26 := rd25.keccakHolds hd25 (by solc_holds) (by simp) rfl
  exact ⟨_, rd26⟩

theorem RD.solcNestedMappingLoadAndJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {baseSlot slot ret : U256} {R : List U256}
    {mem : ByteArray} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 (solcNestedMappingGetterSloadPc pc) (slot :: ret :: R) mem rdata σ C)
    (hwf : solcNestedMappingGetterWf fork code pc baseSlot)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat (solcSlotWord σ ee slot :: ret :: R) mem rdata σ C' := by
  rcases hwf with ⟨_hd0, _hd1, _hd1a, _hd3, _hd3a, _hd5, _hd6, _hd7, _hd8, _hd8a, _hd10, _hd11, _hd12, _hd13, _hd13a, _hd15, _hd16, _hd17, _hd18, _hd19, _hd20, _hd21, _hd22, _hd23, _hd24, _hd25, hd26, hd27, hd28⟩
  obtain ⟨_, _, rd27⟩ := h.sload hd26 (by rd_ov)
  have rd28 := rd27.dup2 hd27 (by rd_ov)
  exact ⟨_, rd28.jump hd28 hret⟩



/-! ## Solc reentrancy-lock prefixes -/

@[reducible] def solcLockEnterOkWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (okPc slot unlocked locked : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p10 := p7 + 3
  let pOk1 := okPc.toNat + 1
  let pOk3 := pOk1 + 2
  let pOk5 := pOk3 + 2
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = unlocked
  ∧ opAt fork code p6 = some .eq
  ∧ opAt fork code p7 = some (.push 2)
  ∧ pushData code p7 2 = okPc
  ∧ opAt fork code p10 = some .jumpi
  ∧ opAt fork code okPc.toNat = some .jumpdest
  ∧ opAt fork code pOk1 = some (.push 1)
  ∧ pushData code pOk1 1 = locked
  ∧ opAt fork code pOk3 = some (.push 1)
  ∧ pushData code pOk3 1 = slot
  ∧ opAt fork code pOk5 = some .sstore

set_option maxHeartbeats 1000000 in
theorem RD.solcLockEnterOkSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc slot unlocked locked : U256}
    {R : List U256} {mem : ByteArray} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc R mem rdata σ C)
    (hwf : solcLockEnterOkWf fork code pc okPc slot unlocked locked)
    (hunlocked : solcSlotWord σ ee slot = unlocked)
    (hok : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hov : R.length + 2 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 (okPc.toNat + 6) R mem rdata (sstoreState σ ee.currentTarget (U256.toBeBytes slot) locked) C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, ha4, hd6, hd7, ha7, hd10, hdOk, hdOk1, haOk1, hdOk3, haOk3, hdOk5⟩
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4₀⟩ := rd3.sload hd3 (by rd_ov)
  have rd4 := rd4₀
  have hunlockedRaw :
      (σ.getStorage ee.currentTarget (U256.toBeBytes slot)) =
        unlocked := by
    simpa [solcSlotWord] using hunlocked
  rw [hunlockedRaw] at rd4
  have rd6 := rd4.push1 unlocked hd4 ha4 (by rd_ov)
  have rd7₀ := rd6.eq hd6
  have rd7 := rd7₀
  rw [uInt256_eq_self] at rd7
  have rd10 := rd7.push2 okPc hd7 ha7 (by rd_ov)
  have rdOk := rd10.jumpiT hd10 (by decide) hok
  have rdOk1 := rdOk.jumpdest hdOk
  have rdOk3 := rdOk1.push1 locked hdOk1 haOk1 (by rd_ov)
  have rdOk5 := rdOk3.push1 slot hdOk3 haOk3 (by rd_ov)
  by_cases hperm : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rdOk5.sstoreStatic hdOk5 (by simpa using hperm)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdAfter⟩ := rdOk5.sstore hdOk5 hperm
  exact ⟨_, rdAfter⟩

/-! ## Solc checked arithmetic success tails -/

theorem RD.solcLockEnterOk {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc slot unlocked locked : U256}
    {R : List U256} {mem : ByteArray} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc R mem rdata σ C)
    (hwf : solcLockEnterOkWf fork code pc okPc slot unlocked locked)
    (hperm : ee.isStatic = false)
    (hunlocked : solcSlotWord σ ee slot = unlocked)
    (hok : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hov : R.length + 2 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (okPc.toNat + 6) R mem rdata (sstoreState σ ee.currentTarget (U256.toBeBytes slot) locked) C' :=
  staticSplit_live hperm (RD.solcLockEnterOkSplit h hwf hunlocked hok hov)

@[reducible] def solcCheckedSubSuccessWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (okPc : U256) : Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p11 := p8 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.dup 0)
  ∧ opAt fork code p2 = some (.dup 2)
  ∧ opAt fork code p3 = some .sub
  ∧ opAt fork code p4 = some (.dup 2)
  ∧ opAt fork code p5 = some (.dup 1)
  ∧ opAt fork code p6 = some .gt
  ∧ opAt fork code p7 = some .iszero
  ∧ opAt fork code p8 = some (.push 2)
  ∧ pushData code p8 2 = okPc
  ∧ opAt fork code p11 = some .jumpi
  ∧ opAt fork code okPc.toNat = some .jumpdest
  ∧ opAt fork code (okPc.toNat + 1) = some (.swap 2)
  ∧ opAt fork code (okPc.toNat + 1 + 1) = some (.swap 1)
  ∧ opAt fork code (okPc.toNat + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (okPc.toNat + 1 + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (okPc.toNat + 1 + 1 + 1 + 1 + 1) = some .jump

@[reducible] def solcCheckedAddSuccessWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (okPc : U256) : Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p11 := p8 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.dup 0)
  ∧ opAt fork code p2 = some (.dup 2)
  ∧ opAt fork code p3 = some .add
  ∧ opAt fork code p4 = some (.dup 2)
  ∧ opAt fork code p5 = some (.dup 1)
  ∧ opAt fork code p6 = some .lt
  ∧ opAt fork code p7 = some .iszero
  ∧ opAt fork code p8 = some (.push 2)
  ∧ pushData code p8 2 = okPc
  ∧ opAt fork code p11 = some .jumpi
  ∧ opAt fork code okPc.toNat = some .jumpdest
  ∧ opAt fork code (okPc.toNat + 1) = some (.swap 2)
  ∧ opAt fork code (okPc.toNat + 1 + 1) = some (.swap 1)
  ∧ opAt fork code (okPc.toNat + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (okPc.toNat + 1 + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (okPc.toNat + 1 + 1 + 1 + 1 + 1) = some .jump

set_option maxHeartbeats 1000000 in
theorem RD.solcCheckedSubSuccess {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc a b ret : U256} {R : List U256}
    {mem : ByteArray} {rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hwf : solcCheckedSubSuccessWf fork code pc okPc)
    (hle : b.toNat ≤ a.toNat)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hok : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat ((a - b) :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, ha8, hd11, hdOk, hdOk1, hdOk2, hdOk3, hdOk4, hdOk5⟩
  have hsubNat : ((a - b)).toNat = a.toNat - b.toNat := usub_toNat hle
  have hgt : greaterThan ((a - b)) a = (0 : U256) :=
    ugt_zero (by rw [hsubNat]; omega)
  have rd6 := h
      |>.jumpdest hd0
      |>.dup1 hd1 (by rd_ov)
      |>.dup3 hd2 (by rd_ov)
      |>.sub hd3
      |>.dup3 hd4 (by rd_ov)
      |>.dup2 hd5 (by rd_ov)
  have rd7₀ := rd6
      |>.gt hd6
  have rd7 := rd7₀
  rw [hgt] at rd7
  have rd8₀ := rd7
      |>.iszero hd7
  have rd8 := rd8₀
  rw [show isZero (0 : U256) = (1 : U256) from by decide] at rd8
  have rdOk := rd8
      |>.push2 okPc hd8 ha8 (by rd_ov)
      |>.jumpiT hd11 (by decide) hok
  exact ⟨_, rdOk
      |>.jumpdest hdOk
      |>.swap3 hdOk1
      |>.swap2 hdOk2
      |>.pop hdOk3
      |>.pop hdOk4
      |>.jump hdOk5 hret⟩

set_option maxHeartbeats 1000000 in
theorem RD.solcCheckedAddSuccess {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc a b ret : U256} {R : List U256}
    {mem : ByteArray} {rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hwf : solcCheckedAddSuccessWf fork code pc okPc)
    (hfit : a.toNat + b.toNat < 2 ^ 256)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hok : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat ((a + b) :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, ha8, hd11, hdOk, hdOk1, hdOk2, hdOk3, hdOk4, hdOk5⟩
  have haddNat : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]
  have hlt : lessThan (a + b) a = (0 : U256) :=
    ult_zero (by rw [haddNat]; omega)
  have rd6 := h
      |>.jumpdest hd0
      |>.dup1 hd1 (by rd_ov)
      |>.dup3 hd2 (by rd_ov)
      |>.add hd3
      |>.dup3 hd4 (by rd_ov)
      |>.dup2 hd5 (by rd_ov)
  have rd7₀ := rd6
      |>.lt hd6
  have rd7 := rd7₀
  rw [hlt] at rd7
  have rd8₀ := rd7
      |>.iszero hd7
  have rd8 := rd8₀
  rw [show isZero (0 : U256) = (1 : U256) from by decide] at rd8
  have rdOk := rd8
      |>.push2 okPc hd8 ha8 (by rd_ov)
      |>.jumpiT hd11 (by decide) hok
  exact ⟨_, rdOk
      |>.jumpdest hdOk
      |>.swap3 hdOk1
      |>.swap2 hdOk2
      |>.pop hdOk3
      |>.pop hdOk4
      |>.jump hdOk5 hret⟩

@[reducible] def solcCheckedArithmeticRevertPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p11 := p8 + 3
  p11 + 1

/-- The tail of an `Error(string)` revert: build the payload at the free pointer and REVERT.
    The raw message word is pushed by a `PUSHn` with `n ≠ 0`. -/
@[reducible] def solcErrorStringRevertTailWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (len rawWord shift : U256) (n : Fin 33) : Prop :=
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
  let pRawOut := p27 + (1 + n.val)
  let pShl := pRawOut + 2
  let p68 := pShl + 1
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
  ∧ pushData code p27 n = rawWord
  ∧ opAt fork code pRawOut = some (.push 1)
  ∧ pushData code pRawOut 1 = shift
  ∧ opAt fork code pShl = some .shl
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

/-- The tail reverts. Nothing about memory is needed: whatever the MLOADs read, REVERT halts. -/
theorem RD.solcErrorStringRevertTail {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {len rawWord shift : U256} {n : Fin 33}
    {stk : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc stk mem rdata acc C)
    (hwf : solcErrorStringRevertTailWf fork code pc len rawWord shift n)
    (hov : stk.length + 5 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hwf with
    ⟨hd0, ha0, hd2, hd3, hd4, ha4, hd8, ha8, hd10, hd11, hd12, hd13, ha13, hd15, ha15, hd17,
      hd18, hd19, hd20, ha20, hd22, ha22, hd24, hd25, hd26, hd27, hn, ha27, hdRawOut, haRawOut,
      hdShl, hd68, ha68, hdDup3, hdAdd, hdMstore3, hdSwap, hdMload, hdSwap2, hdDup2, hdSwap3,
      hdSub, hd100, ha100, hdAdd2, hdSwap4, hdRev⟩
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
      |>.pushConst rawWord hd27 hn ha27 (by rd_ov)
      |>.push1 shift hdRawOut haRawOut (by rd_ov)
      |>.shl hdShl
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
      |>.rev hdRev

@[reducible] def solcLockEnterGuardWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (okPc slot unlocked : U256) : Prop :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p10 := p7 + 3
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code p1 = some (.push 1)
  ∧ pushData code p1 1 = slot
  ∧ opAt fork code p3 = some .sload
  ∧ opAt fork code p4 = some (.push 1)
  ∧ pushData code p4 1 = unlocked
  ∧ opAt fork code p6 = some .eq
  ∧ opAt fork code p7 = some (.push 2)
  ∧ pushData code p7 2 = okPc
  ∧ opAt fork code p10 = some .jumpi

@[reducible] def solcLockEnterRevertPc (pc : Nat) : Nat :=
  let p1 := pc + 1
  let p3 := p1 + 2
  let p4 := p3 + 1
  let p6 := p4 + 2
  let p7 := p6 + 1
  let p10 := p7 + 3
  p10 + 1

set_option maxHeartbeats 1000000 in
theorem RD.solcLockEnterLockedStringRevert {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat}
    {pc : Nat} {okPc slot unlocked len rawWord shift : U256}
    {n : Fin 33}
    {R : List U256} {rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc R solcFreePtrMem rdata σ C)
    (hlock : solcLockEnterGuardWf fork code pc okPc slot unlocked)
    (htail : solcErrorStringRevertTailWf fork code (solcLockEnterRevertPc pc) len rawWord shift n)
    (hlocked : solcSlotWord σ ee slot ≠ unlocked)
    (hov : R.length + 6 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hlock with ⟨hd0, hd1, ha1, hd3, hd4, ha4, hd6, hd7, ha7, hd10⟩
  set lockedWord := solcSlotWord σ ee slot with hlockedWord
  have hlockedWord_ne : lockedWord ≠ unlocked := by
    simpa [hlockedWord] using hlocked
  have heqZero : equal unlocked lockedWord = (0 : U256) := by
    exact (by unfold equal; rw [if_neg (by intro hbad; exact hlockedWord_ne hbad.symm)])
  have rd1 := h.jumpdest hd0
  have rd3 := rd1.push1 slot hd1 ha1 (by rd_ov)
  obtain ⟨_, _, rd4₀⟩ := rd3.sload hd3 (by rd_ov)
  have rd4 := rd4₀
  have hraw :
      (σ.getStorage ee.currentTarget (U256.toBeBytes slot)) =
        lockedWord := by
    simpa [solcSlotWord] using hlockedWord.symm
  rw [hraw] at rd4
  have rd6 := rd4.push1 unlocked hd4 ha4 (by rd_ov)
  have rd7₀ := rd6.eq hd6
  have rd7 := rd7₀
  rw [heqZero] at rd7
  have rd10 := rd7.push2 okPc hd7 ha7 (by rd_ov)
  have rdRevert₀ := rd10.jumpiNT hd10 (by decide : (0 : U256) = (0 : U256))
  have rdRevert := by
    simpa [solcLockEnterRevertPc] using rdRevert₀
  exact RD.solcErrorStringRevertTail rdRevert htail (by rd_ov)

set_option maxHeartbeats 1000000 in
theorem RD.solcCheckedSubStringRevert {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc len rawWord shift : U256}
    {n : Fin 33}
    {a b ret : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hsub : solcCheckedSubSuccessWf fork code pc okPc)
    (htail : solcErrorStringRevertTailWf fork code (solcCheckedArithmeticRevertPc pc) len rawWord shift n)
    (hlt : a.toNat < b.toNat)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hsub with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, ha8, hd11, _, _, _, _, _, _⟩
  have hsubNat : ((a - b)).toNat = 2 ^ 256 + a.toNat - b.toNat :=
    usub_toNat_underflow hlt
  have hgt : greaterThan ((a - b)) a = (1 : U256) := by
    apply ugt_one
    rw [hsubNat]
    have hb : b.toNat < 2 ^ 256 := b.isLt
    omega
  have rd6 := h
      |>.jumpdest hd0
      |>.dup1 hd1 (by rd_ov)
      |>.dup3 hd2 (by rd_ov)
      |>.sub hd3
      |>.dup3 hd4 (by rd_ov)
      |>.dup2 hd5 (by rd_ov)
  have rd7₀ := rd6
      |>.gt hd6
  have rd7 := rd7₀
  rw [hgt] at rd7
  have rd8₀ := rd7
      |>.iszero hd7
  have rd8 := rd8₀
  rw [show isZero (1 : U256) = (0 : U256) from by decide] at rd8
  have rdPush := rd8
      |>.push2 okPc hd8 ha8 (by rd_ov)
  have rdTail₀ := rdPush.jumpiNT hd11 (by decide)
  have rdTail := by
    simpa [solcCheckedArithmeticRevertPc] using rdTail₀
  exact RD.solcErrorStringRevertTail rdTail htail (by rd_ov)

set_option maxHeartbeats 1000000 in
theorem RD.solcCheckedAddStringRevert {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {okPc len rawWord shift : U256}
    {n : Fin 33}
    {a b ret : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (b :: a :: ret :: R) mem rdata acc C)
    (hadd : solcCheckedAddSuccessWf fork code pc okPc)
    (htail : solcErrorStringRevertTailWf fork code (solcCheckedArithmeticRevertPc pc) len rawWord shift n)
    (hover : 2 ^ 256 ≤ a.toNat + b.toNat)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hadd with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, ha8, hd11, _, _, _, _, _, _⟩
  have hsum_lt2 : a.toNat + b.toNat < 2 * 2 ^ 256 := by
    have ha : a.toNat < 2 ^ 256 := a.isLt
    have hb : b.toNat < 2 ^ 256 := b.isLt
    omega
  have hmod : (a.toNat + b.toNat) % 2 ^ 256 =
      a.toNat + b.toNat - 2 ^ 256 := by
    rw [Nat.mod_eq_sub_mod hover]
    exact Nat.mod_eq_of_lt (by omega)
  have haddNat : (a + b).toNat = a.toNat + b.toNat - 2 ^ 256 := by
    rw [BitVec.toNat_add, hmod]
  have hlt : lessThan (a + b) a = (1 : U256) := by
    apply ult_one
    rw [haddNat]
    have hb : b.toNat < 2 ^ 256 := b.isLt
    omega
  have rd6 := h
      |>.jumpdest hd0
      |>.dup1 hd1 (by rd_ov)
      |>.dup3 hd2 (by rd_ov)
      |>.add hd3
      |>.dup3 hd4 (by rd_ov)
      |>.dup2 hd5 (by rd_ov)
  have rd7₀ := rd6
      |>.lt hd6
  have rd7 := rd7₀
  rw [hlt] at rd7
  have rd8₀ := rd7
      |>.iszero hd7
  have rd8 := rd8₀
  rw [show isZero (1 : U256) = (0 : U256) from by decide] at rd8
  have rdPush := rd8
      |>.push2 okPc hd8 ha8 (by rd_ov)
  have rdTail₀ := rdPush.jumpiNT hd11 (by decide)
  have rdTail := by
    simpa [solcCheckedArithmeticRevertPc] using rdTail₀
  exact RD.solcErrorStringRevertTail rdTail htail (by rd_ov)

theorem RD.solcSingleMappingLoadCheckedSubMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat}
    {pc : Nat} {routinePc baseSlot afterLoadPc checkedOkPc value aux key ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {σ : TransactionState}
    (h : RD fork code ee g s0 pc (value :: aux :: key :: ret :: R) mem rdata σ C)
    (hload : solcSingleMappingLoadToRoutineMemWf fork code pc baseSlot afterLoadPc routinePc)
    (hsub : solcCheckedSubSuccessWf fork code routinePc.toNat checkedOkPc)
    (hmem : mem.size = 96)
    (hcanonKey : key.toNat < 2 ^ 160)
    (hbalance : value.toNat ≤ (solcSlotWord σ ee (solcMappingSlot baseSlot key)).toNat)
    (hroutine : isValidJumpDest (validJumpDestinations code) routinePc.toNat = true)
    (hroutineMask : bitwiseAnd routinePc (0xffffffff : U256) = routinePc)
    (hafterLoad : isValidJumpDest (validJumpDestinations code) afterLoadPc.toNat = true)
    (hcheckedOk : isValidJumpDest (validJumpDestinations code) checkedOkPc.toNat = true)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 afterLoadPc.toNat (((solcSlotWord σ ee (solcMappingSlot baseSlot key)) - value) ::
        value :: aux :: key :: ret :: R) (twoWordHashMem key baseSlot mem) rdata σ C' := by
  obtain ⟨_, rdRoutine⟩ := RD.solcSingleMappingLoadToRoutineMem
    (pc := pc) (baseSlot := baseSlot) (afterLoadPc := afterLoadPc)
    (routinePc := routinePc) (value := value) (aux := aux) (key := key)
    (ret := ret) (R := R) h hload hmem hcanonKey hroutine hroutineMask hov
  obtain ⟨_, rdAfterLoad⟩ := RD.solcCheckedSubSuccess
    (pc := routinePc.toNat) (okPc := checkedOkPc)
    (a := solcSlotWord σ ee (solcMappingSlot baseSlot key)) (b := value)
    (ret := afterLoadPc) (R := value :: aux :: key :: ret :: R)
    rdRoutine hsub hbalance hafterLoad hcheckedOk
    (by simp only [List.length_cons]; omega)
  exact ⟨_, rdAfterLoad⟩

/-! ## Solc boolean-success continuations -/

@[reducible] def solcDiscard2ReturnTrueWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 1) 1 = 1
  ∧ opAt fork code (pc + 1 + 1 + 2) = some .jumpdest
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1) = some (.swap 2)
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1) = some (.swap 1)
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some .jump

@[reducible] def solcDiscard4ReturnTrueWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 1) 1 = 1
  ∧ opAt fork code (pc + 1 + 1 + 2) = some (.swap 3)
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1) = some (.swap 2)
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1 + 1 + 1) = some .pop
  ∧ opAt fork code (pc + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some .jump

theorem RD.solcDiscard2ReturnTrue {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {discard a b ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (discard :: a :: b :: ret :: R) mem rdata acc C)
    (hwf : solcDiscard2ReturnTrueWf fork code pc)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 5 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat ((1 : U256) :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, hd1, hd2, ha2, hd4, hd5, hd6, hd7, hd8, hd9⟩
  exact ⟨_, h
      |>.jumpdest hd0
      |>.pop hd1
      |>.push1 1 hd2 ha2 (by rd_ov)
      |>.jumpdest hd4
      |>.swap3 hd5
      |>.swap2 hd6
      |>.pop hd7
      |>.pop hd8
      |>.jump hd9 hret⟩

theorem RD.solcDiscard4ReturnTrue {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {discard value toWord src ret : U256}
    {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState}
    (h : RD fork code ee g s0 pc (discard :: value :: toWord :: src :: ret :: R) mem rdata acc C)
    (hwf : solcDiscard4ReturnTrueWf fork code pc)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat ((1 : U256) :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, hd1, hd2, ha2, hd4, hd5, hd6, hd7, hd8, hd9⟩
  exact ⟨_, h
      |>.jumpdest hd0
      |>.pop hd1
      |>.push1 1 hd2 ha2 (by rd_ov)
      |>.swap4 hd4
      |>.swap3 hd5
      |>.pop hd6
      |>.pop hd7
      |>.pop hd8
      |>.jump hd9 hret⟩



/-! ## Solc event-log suffixes -/

@[reducible] def solcMaskedTransferLog3AndJumpWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (topic : U256) : Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p8 := p7 + 1
  let p9 := p8 + 1
  let p10 := p9 + 1
  let p11 := p10 + 1
  let p12 := p11 + 1
  let p13 := p12 + 1
  let p46 := p13 + 33
  let p47 := p46 + 1
  let p48 := p47 + 1
  let p49 := p48 + 1
  let p50 := p49 + 1
  let p51 := p50 + 1
  let p52 := p51 + 1
  let p53 := p52 + 1
  let p54 := p53 + 1
  let p55 := p54 + 1
  let p56 := p55 + 1
  let p57 := p56 + 1
  opAt fork code pc = some (.dup 0)
  ∧ opAt fork code p1 = some .mload
  ∧ opAt fork code p2 = some (.dup 5)
  ∧ opAt fork code p3 = some (.dup 1)
  ∧ opAt fork code p4 = some .mstore
  ∧ opAt fork code p5 = some (.swap 0)
  ∧ opAt fork code p6 = some .mload
  ∧ opAt fork code p7 = some (.swap 1)
  ∧ opAt fork code p8 = some (.swap 3)
  ∧ opAt fork code p9 = some (.swap 2)
  ∧ opAt fork code p10 = some (.dup 7)
  ∧ opAt fork code p11 = some .and
  ∧ opAt fork code p12 = some (.swap 2)
  ∧ opAt fork code p13 = some (.push 32)
  ∧ pushData code p13 32 = topic
  ∧ opAt fork code p46 = some (.swap 2)
  ∧ opAt fork code p47 = some (.swap 1)
  ∧ opAt fork code p48 = some (.dup 2)
  ∧ opAt fork code p49 = some (.swap 0)
  ∧ opAt fork code p50 = some .sub
  ∧ opAt fork code p51 = some .add
  ∧ opAt fork code p52 = some (.swap 0)
  ∧ opAt fork code p53 = some (.log 3)
  ∧ opAt fork code p54 = some .pop
  ∧ opAt fork code p55 = some .pop
  ∧ opAt fork code p56 = some .pop
  ∧ opAt fork code p57 = some .jump

/-- The free pointer is 128 and survives the store at 128. -/
theorem solcLogFreePtr {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (hfp : Holds mem 64 (wordBytes 128)) (value : U256) :
    Holds (writeWord mem 128 value) 64 (wordBytes 128) :=
  hfp.writeWord hmod value (Or.inl (by simp [size_wordBytes]))

set_option maxHeartbeats 1000000 in
/-- Store `value` at the free pointer and LOG3 it under `topic`, the masked `to` and `src`; then
    jump back. Memory afterwards holds `value` at 128. -/
theorem RD.solcMaskedTransferLog3AndJumpSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C pc : Nat} {topic value toWord src ret : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc
      ((64 : U256) :: toWord :: solcAddrMask :: (32 : U256) :: value :: toWord :: src :: ret :: R)
      mem rdata acc C)
    (hwf : solcMaskedTransferLog3AndJumpWf fork code pc topic)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hcanonSrc : src.toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 16 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 ret.toNat R (writeWord mem 128 value) rdata acc C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with
    ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12,
      hd13, ha13, hd46, hd47, hd48, hd49, hd50, hd51, hd52, hd53, hd54, hd55, hd56,
      hd57⟩
  have hmask : bitwiseAnd src solcAddrMask = src := solcAddrMask_clean hcanonSrc
  have rd12 := h
      |>.dup1 hd0 (by rd_ov)
      |>.mloadHolds hd1 hfp
      |>.dup6 hd2 (by rd_ov)
      |>.dup2 hd3 (by rd_ov)
      |>.mstoreW hd4
      |>.swap1 hd5
      |>.mloadHolds hd6 (solcLogFreePtr hmod hfp value)
      |>.swap2 hd7
      |>.swap4 hd8
      |>.swap3 hd9
      |>.dup8 hd10 (by rd_ov)
      |>.and hd11
  rw [hmask] at rd12
  have rd53 := rd12
      |>.swap3 hd12
      |>.push32 topic hd13 ha13 (by rd_ov)
      |>.swap3 hd46
      |>.swap2 hd47
      |>.dup3 hd48 (by rd_ov)
      |>.swap1 hd49
      |>.sub hd50
      |>.add hd51
      |>.swap1 hd52
  by_cases hs : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hs, rd53.log3Static hd53 (by simpa using hs)⟩
  refine Or.inl ⟨hs, ?_⟩
  have rd57 := (rd53.log3 hd53 hs)
      |>.pop hd54
      |>.pop hd55
      |>.pop hd56
  rw [grow_of_le (by have := add_le_size_writeWord hmod 128 value; simp at this ⊢; omega)] at rd57
  exact ⟨_, rd57.jump hd57 hret⟩

theorem RD.solcMaskedTransferLog3AndJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C pc : Nat} {topic value toWord src ret : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc
      ((64 : U256) :: toWord :: solcAddrMask :: (32 : U256) :: value :: toWord :: src :: ret :: R)
      mem rdata acc C)
    (hwf : solcMaskedTransferLog3AndJumpWf fork code pc topic)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hs : ee.isStatic = false)
    (hcanonSrc : src.toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat R (writeWord mem 128 value) rdata acc C' :=
  staticSplit_live hs (RD.solcMaskedTransferLog3AndJumpSplit h hwf hmod hfp hcanonSrc hret hov)

@[reducible] def solcPlainLog3AndJumpWf
    (fork : Fork) (code : ByteArray) (pc : Nat) (topic : U256) : Prop :=
  let p1 := pc + 1
  let p2 := p1 + 1
  let p3 := p2 + 1
  let p4 := p3 + 1
  let p5 := p4 + 1
  let p6 := p5 + 1
  let p7 := p6 + 1
  let p40 := p7 + 33
  let p41 := p40 + 1
  let p42 := p41 + 1
  let p43 := p42 + 1
  let p44 := p43 + 1
  let p45 := p44 + 1
  let p46 := p45 + 1
  let p47 := p46 + 1
  let p48 := p47 + 1
  let p49 := p48 + 1
  let p50 := p49 + 1
  let p51 := p50 + 1
  let p52 := p51 + 1
  opAt fork code pc = some (.dup 1)
  ∧ opAt fork code p1 = some .mload
  ∧ opAt fork code p2 = some (.dup 5)
  ∧ opAt fork code p3 = some (.dup 1)
  ∧ opAt fork code p4 = some .mstore
  ∧ opAt fork code p5 = some (.swap 1)
  ∧ opAt fork code p6 = some .mload
  ∧ opAt fork code p7 = some (.push 32)
  ∧ pushData code p7 32 = topic
  ∧ opAt fork code p40 = some (.swap 2)
  ∧ opAt fork code p41 = some (.dup 1)
  ∧ opAt fork code p42 = some (.swap 0)
  ∧ opAt fork code p43 = some .sub
  ∧ opAt fork code p44 = some (.swap 0)
  ∧ opAt fork code p45 = some (.swap 1)
  ∧ opAt fork code p46 = some .add
  ∧ opAt fork code p47 = some (.swap 0)
  ∧ opAt fork code p48 = some (.log 3)
  ∧ opAt fork code p49 = some .pop
  ∧ opAt fork code p50 = some .pop
  ∧ opAt fork code p51 = some .pop
  ∧ opAt fork code p52 = some .jump

set_option maxHeartbeats 1000000 in
/-- Store `value` at the free pointer and LOG3 it under `topic`, `topic1`, `topic2`; then jump
    back. Memory afterwards holds `value` at 128. -/
theorem RD.solcPlainLog3AndJumpSplit {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C pc : Nat} {topic value topic1 topic2 ret : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc
      ((32 : U256) :: (64 : U256) :: topic1 :: topic2 :: value :: topic2 :: topic1 :: ret :: R)
      mem rdata acc C)
    (hwf : solcPlainLog3AndJumpWf fork code pc topic)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 11 ≤ 1024) :
    (ee.isStatic = false ∧
    ∃ C', RD fork code ee g s0 ret.toNat R (writeWord mem 128 value) rdata acc C') ∨
      (ee.isStatic = true ∧ RDstatic fork ee s0) := by
  rcases hwf with
    ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, ha7, hd40, hd41, hd42, hd43, hd44,
      hd45, hd46, hd47, hd48, hd49, hd50, hd51, hd52⟩
  have rd48 := h
      |>.dup2 hd0 (by rd_ov)
      |>.mloadHolds hd1 hfp
      |>.dup6 hd2 (by rd_ov)
      |>.dup2 hd3 (by rd_ov)
      |>.mstoreW hd4
      |>.swap2 hd5
      |>.mloadHolds hd6 (solcLogFreePtr hmod hfp value)
      |>.push32 topic hd7 ha7 (by rd_ov)
      |>.swap3 hd40
      |>.dup2 hd41 (by rd_ov)
      |>.swap1 hd42
      |>.sub hd43
      |>.swap1 hd44
      |>.swap2 hd45
      |>.add hd46
      |>.swap1 hd47
  by_cases hs : ee.isStatic = false
  swap
  · exact Or.inr ⟨by simpa using hs, rd48.log3Static hd48 (by simpa using hs)⟩
  refine Or.inl ⟨hs, ?_⟩
  have rd52 := (rd48.log3 hd48 hs)
      |>.pop hd49
      |>.pop hd50
      |>.pop hd51
  rw [grow_of_le (by have := add_le_size_writeWord hmod 128 value; simp at this ⊢; omega)] at rd52
  exact ⟨_, rd52.jump hd52 hret⟩

theorem RD.solcPlainLog3AndJump {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C pc : Nat} {topic value topic1 topic2 ret : U256}
    {R : List U256} {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc
      ((32 : U256) :: (64 : U256) :: topic1 :: topic2 :: value :: topic2 :: topic1 :: ret :: R)
      mem rdata acc C)
    (hwf : solcPlainLog3AndJumpWf fork code pc topic)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hs : ee.isStatic = false)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hov : R.length + 11 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat R (writeWord mem 128 value) rdata acc C' :=
  staticSplit_live hs (RD.solcPlainLog3AndJumpSplit h hwf hmod hfp hret hov)

/-! ## Solc one-word return wrappers from scratch memory -/

@[reducible] def solcReturnWordFromMemWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some (.push 1)
  ∧ pushData code (pc + 1) 1 = 64
  ∧ opAt fork code (pc + 1 + 2) = some (.dup 0)
  ∧ opAt fork code (pc + 1 + 2 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1) = some (.swap 1)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1) = some (.dup 2)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1) = some .mstore
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.dup 1)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .sub
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .return

theorem RD.solcReturnWordFromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: ret :: R) mem rdata acc C)
    (hwf : solcReturnWordFromMemWf fork code pc)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 5 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes val) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, ha13, hd15, hd16, hd17⟩
  exact h
      |>.jumpdest hd0
      |>.push1 64 hd1 ha1 (by rd_ov)
      |>.dup1 hd3 (by rd_ov)
      |>.mloadHolds hd4 hfp
      |>.swap2 hd5
      |>.dup3 hd6 (by rd_ov)
      |>.mstoreW hd7
      |>.mloadHolds hd8 (solcLogFreePtr hmod hfp _)
      |>.swap1 hd9
      |>.dup2 hd10 (by rd_ov)
      |>.swap1 hd11
      |>.sub hd12
      |>.push1 32 hd13 ha13 (by rd_ov)
      |>.add hd15
      |>.swap1 hd16
      |>.retHolds hd17 (by ret_holds) (by rw [size_wordBytes]; decide)

@[reducible] def solcReturnAddressFromMemWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some (.push 1)
  ∧ pushData code (pc + 1) 1 = 64
  ∧ opAt fork code (pc + 1 + 2) = some (.dup 0)
  ∧ opAt fork code (pc + 1 + 2 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1) 1 = 1
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1 + 2) 1 = 1
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1 + 2 + 2) 1 = 160
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2) = some .shl
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1) = some .sub
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1) = some (.swap 2)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1) = some .and
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1) = some (.dup 2)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some .mstore
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.dup 1)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .sub
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .return

theorem RD.solcReturnAddressFromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: ret :: R) mem rdata acc C)
    (hwf : solcReturnAddressFromMemWf fork code pc)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 9 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes (bitwiseAnd val solcAddrMask)) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, hd5, ha5, hd7, ha7, hd9, ha9, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23, ha23, hd25, hd26, hd27⟩
  exact h
      |>.jumpdest hd0
      |>.push1 64 hd1 ha1 (by rd_ov)
      |>.dup1 hd3 (by rd_ov)
      |>.mloadHolds hd4 hfp
      |>.push1 1 hd5 ha5 (by rd_ov)
      |>.push1 1 hd7 ha7 (by rd_ov)
      |>.push1 160 hd9 ha9 (by rd_ov)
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

@[reducible] def solcReturnUint8FromMemWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some (.push 1)
  ∧ pushData code (pc + 1) 1 = 64
  ∧ opAt fork code (pc + 1 + 2) = some (.dup 0)
  ∧ opAt fork code (pc + 1 + 2 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1) 1 = 255
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1) = some (.swap 2)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1) = some .and
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) = some (.dup 2)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1) = some .mstore
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.dup 1)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .sub
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .return

theorem RD.solcReturnUint8FromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val ret : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: ret :: R) mem rdata acc C)
    (hwf : solcReturnUint8FromMemWf fork code pc)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 9 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes (bitwiseAnd val (255 : U256))) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, hd5, ha5, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, ha17, hd19, hd20, hd21⟩
  exact h
      |>.jumpdest hd0
      |>.push1 64 hd1 ha1 (by rd_ov)
      |>.dup1 hd3 (by rd_ov)
      |>.mloadHolds hd4 hfp
      |>.push1 255 hd5 ha5 (by rd_ov)
      |>.swap1 hd7
      |>.swap3 hd8
      |>.and hd9
      |>.dup3 hd10 (by rd_ov)
      |>.mstoreW hd11
      |>.mloadHolds hd12 (solcLogFreePtr hmod hfp _)
      |>.swap1 hd13
      |>.dup2 hd14 (by rd_ov)
      |>.swap1 hd15
      |>.sub hd16
      |>.push1 32 hd17 ha17 (by rd_ov)
      |>.add hd19
      |>.swap1 hd20
      |>.retHolds hd21 (by ret_holds) (by rw [size_wordBytes]; decide)

@[reducible] def solcReturnBoolFromMemWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some (.push 1)
  ∧ pushData code (pc + 1) 1 = 64
  ∧ opAt fork code (pc + 1 + 2) = some (.dup 0)
  ∧ opAt fork code (pc + 1 + 2 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1) = some (.swap 1)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1) = some .iszero
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1) = some .iszero
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1) = some (.dup 2)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) = some .mstore
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .mload
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.dup 1)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some .sub
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (.push 1)
  ∧ pushData code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 = 32
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) = some .add
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) = some (.swap 0)
  ∧ opAt fork code (pc + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) = some .return

theorem RD.solcReturnBoolFromMem {code : ByteArray} {g : Nat} {s0 : Evm fork Nat}
    {ee : Message fork} {C : Nat} {pc : Nat} {val : U256} {R : List U256}
    {mem rdata : ByteArray} {acc : TransactionState}
    (h : RD fork code ee g s0 pc (val :: R) mem rdata acc C)
    (hwf : solcReturnBoolFromMemWf fork code pc)
    (hmod : mem.size % 32 = 0) (hfp : Holds mem 64 (wordBytes 128))
    (hov : R.length + 5 ≤ 1024) :
    RDret fork ee s0 acc (wordBytes (isZero (isZero val))) := by
  rcases hwf with ⟨hd0, hd1, ha1, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, ha15, hd17, hd18, hd19⟩
  exact h
      |>.jumpdest hd0
      |>.push1 64 hd1 ha1 (by rd_ov)
      |>.dup1 hd3 (by rd_ov)
      |>.mloadHolds hd4 hfp
      |>.swap2 hd5
      |>.iszero hd6
      |>.iszero hd7
      |>.dup3 hd8 (by rd_ov)
      |>.mstoreW hd9
      |>.mloadHolds hd10 (solcLogFreePtr hmod hfp _)
      |>.swap1 hd11
      |>.dup2 hd12 (by rd_ov)
      |>.swap1 hd13
      |>.sub hd14
      |>.push1 32 hd15 ha15 (by rd_ov)
      |>.add hd17
      |>.swap1 hd18
      |>.retHolds hd19 (by ret_holds) (by rw [size_wordBytes]; decide)

theorem RD.solcAddressGetterExternal {code : ByteArray} {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {entry : Nat} {returnPc routine : U256} {sel slot : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcAddressSlotGetterWf fork code routine.toNat slot)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnAddressFromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ
      (wordBytes
        (bitwiseAnd (solcSlotWord σ I slot) solcAddrMask)) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := RD.solcAddressSlotGetter (slot := slot) (R := [sel])
    rdRoutine hgetter hret (by simp only [List.length_singleton]; omega)
  have hrd := RD.solcReturnAddressFromMem rdReturn hreturn
    solcFreePtrMem_mod solcFreePtrMem_holds64
    (by simp only [List.length_singleton]; omega)
  have hclean :
      bitwiseAnd (bitwiseAnd solcAddrMask (solcSlotWord σ I slot)) solcAddrMask =
        bitwiseAnd (solcSlotWord σ I slot) solcAddrMask := by
    rw [u256_land_comm solcAddrMask (solcSlotWord σ I slot)]
    exact solcAddrMask_clean (solcAddrMask_result_canonical (solcSlotWord σ I slot))
  change RDret fork I (startFrame I σ A g) σ
    (wordBytes
      (bitwiseAnd (bitwiseAnd solcAddrMask (solcSlotWord σ I slot)) solcAddrMask)) at hrd
  simpa only [hclean] using hrd

theorem RD.solcWordGetterExternal {code : ByteArray} {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {entry : Nat} {returnPc routine : U256} {sel slot : U256}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcWordSlotGetterWf fork code routine.toNat slot)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnWordFromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ
      (wordBytes (solcSlotWord σ I slot)) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := RD.solcWordSlotGetter (slot := slot) (R := [sel])
    rdRoutine hgetter hret (by simp only [List.length_singleton]; omega)
  exact RD.solcReturnWordFromMem rdReturn hreturn
    solcFreePtrMem_mod solcFreePtrMem_holds64 (by simp)

theorem RD.solcWordConstGetterExternal {code : ByteArray} {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {entry : Nat} {returnPc routine : U256} {sel val : U256} {n : Fin 33}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcConstGetterWf fork code routine.toNat val n)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnWordFromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ
      (wordBytes val) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := RD.solcConstGetter (val := val) (n := n) (R := [sel]) rdRoutine hgetter hret
    (by simp only [List.length_singleton]; omega)
  exact RD.solcReturnWordFromMem rdReturn hreturn
    solcFreePtrMem_mod solcFreePtrMem_holds64 (by simp)

theorem RD.solcUint8ConstGetterExternal {code : ByteArray} {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {entry : Nat} {returnPc routine : U256} {sel val : U256} {n : Fin 33}
    (hreach : ∃ C, RD fork code I g (startFrame I σ A g) entry [sel] solcFreePtrMem ByteArray.empty σ C)
    (hentry : solcGetterEntryWf fork code entry returnPc routine)
    (hgetter : solcConstGetterWf fork code routine.toNat val n)
    (hroutine : isValidJumpDest (validJumpDestinations code) routine.toNat = true)
    (hret : isValidJumpDest (validJumpDestinations code) returnPc.toNat = true)
    (hreturn : solcReturnUint8FromMemWf fork code returnPc.toNat) :
    RDret fork I (startFrame I σ A g) σ
      (wordBytes (bitwiseAnd val (255 : U256))) := by
  obtain ⟨_, rdRoutine⟩ := RD.solcGetterThunk hreach hentry hroutine
  obtain ⟨_, rdReturn⟩ := RD.solcConstGetter (val := val) (n := n) (R := [sel]) rdRoutine hgetter hret
    (by simp only [List.length_singleton]; omega)
  exact RD.solcReturnUint8FromMem rdReturn hreturn
    solcFreePtrMem_mod solcFreePtrMem_holds64 (by simp)

/-- The solc `revert(0,0)` stub `PUSH0·PUSH0·REVERT` as an **`RD → RDrev` combinator**: from a
    cursor at the first `PUSH0`, push the two zero words and `REVERT` (memory-expansion cost `0`).
    Recurs at the end of every revert path. -/
theorem RD.revertStub {code : ByteArray} {ee : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {pc : Nat} {stk : List U256} {mem : ByteArray} {rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 pc stk mem rdata acc C)
    (hd0 : opAt fork code pc = some (.push 0))
    (hd1 : opAt fork code (pc + 1) = some (.push 0))
    (hd2 : opAt fork code (pc + 1 + 1) = some .revert)
    (hov : stk.length + 2 ≤ 1024) :
    RDrev fork ee s0 :=
  h.push0 hd0 (by rd_ov)
    |>.push0 hd1 (by rd_ov)
    |>.rev hd2

/-- Legacy solc `revert(0,0)` terminal emitted as `PUSH1 0; DUP1; REVERT`. -/
theorem RD.solcPush1Dup1Revert0 {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {stk : List U256} {mem : ByteArray}
    {rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 pc stk mem rdata acc C)
    (hd0 : opAt fork code pc = some (.push 1))
    (ha0 : pushData code pc 1 = 0)
    (hd1 : opAt fork code (pc + 2) = some (.dup 0))
    (hd2 : opAt fork code (pc + 2 + 1) = some .revert)
    (hov : stk.length + 2 ≤ 1024) :
    RDrev fork ee s0 :=
  h.push1 0 hd0 ha0 (by rd_ov)
    |>.dup1 hd1 (by rd_ov)
    |>.rev hd2

set_option maxHeartbeats 2000000 in
/-- Generic solc high-level-call uint256 return decoder after a successful CALL-like opcode:
    with at least 32 bytes of return data, the word the callee returned (copied to the free
    pointer `0x80`) is loaded. -/
theorem RD.solcUint256ReturnWordDecodeOk {code : ByteArray} {ee : Message fork}
    {g : Nat} {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem o : ByteArray}
    {acc : TransactionState} {C : Nat}
    {d0 d1 d2 retWord : U256} {R : List U256}
    (h : RD fork code ee g s0 pc (d0 :: d1 :: d2 :: R) mem o acc C)
    (hlo : 32 ≤ o.size) (hhi : o.size < 2 ^ 256)
    (hfp : Holds mem 64 (wordBytes 128)) (hword : Holds mem 128 (wordBytes retWord))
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
    (hMload128 : opAt fork code (okPc.toNat + 1 + 1) = some .mload)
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
      |>.mloadHolds hMload128 hword⟩

set_option maxHeartbeats 2000000 in
/-- With fewer than 32 bytes of return data the decoder reverts with empty data. -/
theorem RD.solcUint256ReturnWordDecodeShortReverts {code : ByteArray} {ee : Message fork}
    {g : Nat} {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem o : ByteArray}
    {acc : TransactionState} {C : Nat}
    {d0 d1 d2 : U256} {R : List U256}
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
    (hPush0 : opAt fork code (((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) = some (.push 1))
    (hPush0a : pushData code (((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) 1 = 0)
    (hDupZero : opAt fork code ((((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) + 2) = some (.dup 0))
    (hRevert : opAt fork code (((((pc + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) + 3) + 1) + 2) + 1) = some .revert)
    (hov : R.length + 4 ≤ 1024) :
    RDrev fork ee s0 := by
  have hlt : lessThan (BitVec.ofNat 256 o.size) (32 : U256) = (1 : U256) :=
    ult_one (by rw [ulit_toNat' o.size (by omega)]; exact hshort)
  have rd := h
      |>.pop hPop0
      |>.pop hPop1
      |>.pop hPop2
      |>.push1 64 hPush64 hPush64a (by rd_ov)
      |>.mloadWord hMload64 rfl
      |>.returndatasize hReturndatasize (by rd_ov)
      |>.push1 32 hPush32 hPush32a (by rd_ov)
      |>.dup2 hDup2 (by rd_ov)
      |>.lt hLt
  rw [hlt] at rd
  exact RD.solcPush1Dup1Revert0
    (rd |>.iszero hIszero |>.push2 okPc hPushOk hPushOka (by rd_ov) |>.jumpiNT hJumpi (by decide))
    hPush0 hPush0a hDupZero hRevert (by rd_ov)


/-! ## Legacy solc high-level-call combinators

`STATICCALL`/`CALL` themselves are the `RD.staticcall`/`RD.call` steppers (and
`RD.callKindDepthLimit` past the depth limit); what solc wraps around them is below. -/

/-- Generic solc high-level-call `EXTCODESIZE` guard for a target with code: falls through to the
    jump destination with the target address left on the stack. -/
theorem RD.solcExtcodesizeGuardOk {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem rdata : ByteArray} {σ : TransactionState}
    {C : Nat} {target : U256} {R : List U256} {c : ByteArray}
    (h : RD fork code ee g s0 pc (target :: target :: R) mem rdata σ C)
    (hcode : σ.getCode (σ.getAccount (toAddressMasked target)).codeHash = .ok c)
    (hcodeSize : BitVec.ofNat 256 c.size ≠ 0)
    (hExt : opAt fork code pc = some .extcodesize)
    (hIszero0 : opAt fork code (pc + 1) = some .iszero)
    (hDup1 : opAt fork code (pc + 1 + 1) = some (.dup 0))
    (hIszero1 : opAt fork code (pc + 1 + 1 + 1) = some .iszero)
    (hPush : opAt fork code (pc + 1 + 1 + 1 + 1) = some (.push 2))
    (hPusha : pushData code (pc + 1 + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1 + 1) + 3) = some .jumpi)
    (hjd : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hJumpdest : opAt fork code okPc.toNat = some .jumpdest)
    (hPop : opAt fork code (okPc.toNat + 1) = some .pop)
    (hov : R.length + 4 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (okPc.toNat + 1 + 1) (target :: R) mem rdata σ C' := by
  obtain ⟨_, _, rdExt⟩ := RD.extcodesize h hExt hcode
  have hcond : isZero (isZero (BitVec.ofNat 256 c.size)) ≠ 0 := by
    rw [isZero_eq_zero_of_ne hcodeSize]; decide
  exact ⟨_, rdExt
      |>.iszero hIszero0
      |>.dup1 hDup1 (by rd_ov)
      |>.iszero hIszero1
      |>.push2 okPc hPush hPusha (by rd_ov)
      |>.jumpiT hJumpi hcond hjd
      |>.jumpdest hJumpdest
      |>.pop hPop⟩

/-- `solcExtcodesizeGuardOk` followed by `GAS`, stopping at the call opcode. -/
theorem RD.solcExtcodesizeGuardOkGas {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem rdata : ByteArray} {σ : TransactionState}
    {C : Nat} {target : U256} {R : List U256} {c : ByteArray}
    (h : RD fork code ee g s0 pc (target :: target :: R) mem rdata σ C)
    (hcode : σ.getCode (σ.getAccount (toAddressMasked target)).codeHash = .ok c)
    (hcodeSize : BitVec.ofNat 256 c.size ≠ 0)
    (hExt : opAt fork code pc = some .extcodesize)
    (hIszero0 : opAt fork code (pc + 1) = some .iszero)
    (hDup1 : opAt fork code (pc + 1 + 1) = some (.dup 0))
    (hIszero1 : opAt fork code (pc + 1 + 1 + 1) = some .iszero)
    (hPush : opAt fork code (pc + 1 + 1 + 1 + 1) = some (.push 2))
    (hPusha : pushData code (pc + 1 + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1 + 1) + 3) = some .jumpi)
    (hjd : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hJumpdest : opAt fork code okPc.toNat = some .jumpdest)
    (hPop : opAt fork code (okPc.toNat + 1) = some .pop)
    (hGas : opAt fork code (okPc.toNat + 1 + 1) = some .gas)
    (hov : R.length + 4 ≤ 1024) :
    ∃ gasWord C', RD fork code ee g s0 (okPc.toNat + 1 + 1 + 1)
      (gasWord :: target :: R) mem rdata σ C' := by
  obtain ⟨_, rdReady⟩ := RD.solcExtcodesizeGuardOk h hcode hcodeSize hExt hIszero0 hDup1
    hIszero1 hPush hPusha hJumpi hjd hJumpdest hPop hov
  exact ⟨_, _, rdReady.gas hGas (by rd_ov)⟩

/-- The `EXTCODESIZE` guard for a target without code: `revert(0, 0)`. -/
theorem RD.solcExtcodesizeGuardMissing {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem rdata : ByteArray} {σ : TransactionState}
    {C : Nat} {target : U256} {R : List U256} {c : ByteArray}
    (h : RD fork code ee g s0 pc (target :: target :: R) mem rdata σ C)
    (hcode : σ.getCode (σ.getAccount (toAddressMasked target)).codeHash = .ok c)
    (hcodeSize : BitVec.ofNat 256 c.size = 0)
    (hExt : opAt fork code pc = some .extcodesize)
    (hIszero0 : opAt fork code (pc + 1) = some .iszero)
    (hDup1 : opAt fork code (pc + 1 + 1) = some (.dup 0))
    (hIszero1 : opAt fork code (pc + 1 + 1 + 1) = some .iszero)
    (hPush : opAt fork code (pc + 1 + 1 + 1 + 1) = some (.push 2))
    (hPusha : pushData code (pc + 1 + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1 + 1) + 3) = some .jumpi)
    (hPush0 : opAt fork code (((pc + 1 + 1 + 1 + 1) + 3) + 1) = some (.push 1))
    (hPush0a : pushData code (((pc + 1 + 1 + 1 + 1) + 3) + 1) 1 = 0)
    (hDupZero : opAt fork code ((((pc + 1 + 1 + 1 + 1) + 3) + 1) + 2) = some (.dup 0))
    (hRevert : opAt fork code (((((pc + 1 + 1 + 1 + 1) + 3) + 1) + 2) + 1) = some .revert)
    (hov : R.length + 4 ≤ 1024) :
    RDrev fork ee s0 := by
  obtain ⟨_, _, rdExt⟩ := RD.extcodesize h hExt hcode
  rw [hcodeSize] at rdExt
  exact RD.solcPush1Dup1Revert0
    (rdExt
      |>.iszero hIszero0
      |>.dup1 hDup1 (by rd_ov)
      |>.iszero hIszero1
      |>.push2 okPc hPush hPusha (by rd_ov)
      |>.jumpiNT hJumpi (by decide))
    hPush0 hPush0a hDupZero hRevert (by rd_ov)

/-- Generic solc high-level-call success guard for a nonzero CALL-like status word. -/
theorem RD.solcCallSuccessGuardOk {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat} {status : U256} {R : List U256}
    (h : RD fork code ee g s0 pc (status :: R) mem rdata acc C)
    (hstatus : status ≠ 0)
    (hIszero0 : opAt fork code pc = some .iszero)
    (hDup1 : opAt fork code (pc + 1) = some (.dup 0))
    (hIszero1 : opAt fork code (pc + 1 + 1) = some .iszero)
    (hPush : opAt fork code (pc + 1 + 1 + 1) = some (.push 2))
    (hPusha : pushData code (pc + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1) + 3) = some .jumpi)
    (hjd : isValidJumpDest (validJumpDestinations code) okPc.toNat = true)
    (hJumpdest : opAt fork code okPc.toNat = some .jumpdest)
    (hPop : opAt fork code (okPc.toNat + 1) = some .pop)
    (hov : R.length + 3 ≤ 1024) :
    ∃ C', RD fork code ee g s0 (okPc.toNat + 1 + 1) R mem rdata acc C' := by
  have hcond : isZero (isZero status) ≠ 0 := by
    rw [isZero_eq_zero_of_ne hstatus]; decide
  exact ⟨_, h
      |>.iszero hIszero0
      |>.dup1 hDup1 (by rd_ov)
      |>.iszero hIszero1
      |>.push2 okPc hPush hPusha (by rd_ov)
      |>.jumpiT hJumpi hcond hjd
      |>.jumpdest hJumpdest
      |>.pop hPop⟩

/-- Generic solc high-level-call success guard for a zero status word: the callee's revert data
    is copied to memory 0 and re-raised. -/
theorem RD.solcCallSuccessGuardMissing {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {okPc : U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat} {status : U256} {R : List U256}
    (h : RD fork code ee g s0 pc (status :: R) mem rdata acc C)
    (hstatus : status = 0)
    (hIszero0 : opAt fork code pc = some .iszero)
    (hDup1 : opAt fork code (pc + 1) = some (.dup 0))
    (hIszero1 : opAt fork code (pc + 1 + 1) = some .iszero)
    (hPush : opAt fork code (pc + 1 + 1 + 1) = some (.push 2))
    (hPusha : pushData code (pc + 1 + 1 + 1) 2 = okPc)
    (hJumpi : opAt fork code ((pc + 1 + 1 + 1) + 3) = some .jumpi)
    (hReturndatasize : opAt fork code (((pc + 1 + 1 + 1) + 3) + 1) = some .returndatasize)
    (hPush0 : opAt fork code ((((pc + 1 + 1 + 1) + 3) + 1) + 1) = some (.push 1))
    (hPush0a : pushData code ((((pc + 1 + 1 + 1) + 3) + 1) + 1) 1 = 0)
    (hDupZero : opAt fork code (((((pc + 1 + 1 + 1) + 3) + 1) + 1) + 2) = some (.dup 0))
    (hReturndatacopy :
      opAt fork code ((((((pc + 1 + 1 + 1) + 3) + 1) + 1) + 2) + 1) = some .returndatacopy)
    (hReturndatasizeRevert :
      opAt fork code (((((((pc + 1 + 1 + 1) + 3) + 1) + 1) + 2) + 1) + 1) = some .returndatasize)
    (hPushRevert0 :
      opAt fork code ((((((((pc + 1 + 1 + 1) + 3) + 1) + 1) + 2) + 1) + 1) + 1) = some (.push 1))
    (hPushRevert0a :
      pushData code ((((((((pc + 1 + 1 + 1) + 3) + 1) + 1) + 2) + 1) + 1) + 1) 1 = 0)
    (hRevert :
      opAt fork code (((((((((pc + 1 + 1 + 1) + 3) + 1) + 1) + 2) + 1) + 1) + 1) + 2) = some .revert)
    (hrdataSize : rdata.size < 2 ^ 256)
    (hov : R.length + 5 ≤ 1024) :
    RDrev fork ee s0 := by
  subst hstatus
  have rd := h
      |>.iszero hIszero0
      |>.dup1 hDup1 (by rd_ov)
      |>.iszero hIszero1
      |>.push2 okPc hPush hPusha (by rd_ov)
      |>.jumpiNT hJumpi (by decide)
      |>.returndatasize hReturndatasize (by rd_ov)
      |>.push1 0 hPush0 hPush0a (by rd_ov)
      |>.dup1 hDupZero (by rd_ov)
  exact rd
      |>.returndatacopy _ _ hReturndatacopy
        (by simp [ulit_toNat' rdata.size hrdataSize]) rfl rfl
      |>.returndatasize hReturndatasizeRevert (by rd_ov)
      |>.push1 0 hPushRevert0 hPushRevert0a (by rd_ov)
      |>.rev hRevert



/-! ## Inlined solc address decoder

Newer optimized solc output can inline the usual address canonicality check instead of sharing a
small cleanup subroutine.  The block shape is:

`JUMPDEST; DUP1; CALLDATALOAD; PUSH1 1; PUSH1 1; PUSH1 160; SHL; SUB; DUP2; AND; DUP2; EQ;
PUSH2 ok; JUMPI; PUSH0; PUSH0; REVERT; JUMPDEST; SWAP2; SWAP1; POP; JUMP`, with `ok = pc + 22`.
-/

/-- The opcodes of the inlined decoder from `pc` up to its `JUMPI` at `pc + 18`. -/
@[reducible] def solcInlinedDecodeAddrHeadWf (fork : Fork) (code : ByteArray) (pc : Nat) : Prop :=
  opAt fork code pc = some .jumpdest
  ∧ opAt fork code (pc + 1) = some (.dup 0)
  ∧ opAt fork code (pc + 2) = some .calldataload
  ∧ opAt fork code (pc + 3) = some (.push 1) ∧ pushData code (pc + 3) 1 = 1
  ∧ opAt fork code (pc + 5) = some (.push 1) ∧ pushData code (pc + 5) 1 = 1
  ∧ opAt fork code (pc + 7) = some (.push 1) ∧ pushData code (pc + 7) 1 = 160
  ∧ opAt fork code (pc + 9) = some .shl
  ∧ opAt fork code (pc + 10) = some .sub
  ∧ opAt fork code (pc + 11) = some (.dup 1)
  ∧ opAt fork code (pc + 12) = some .and
  ∧ opAt fork code (pc + 13) = some (.dup 1)
  ∧ opAt fork code (pc + 14) = some .eq
  ∧ opAt fork code (pc + 15) = some (.push 2) ∧ pushData code (pc + 15) 2 = BitVec.ofNat 256 (pc + 22)
  ∧ opAt fork code (pc + 18) = some .jumpi

set_option maxHeartbeats 400000 in
/-- A canonical address word: the decoder leaves it under the return address and jumps back. -/
theorem RD.solcInlinedDecodeAddrOk {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {off ret : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 pc (off :: ret :: R) mem rdata acc C)
    (hcanon : (loadWord ee.data off.toNat 32).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hwf : solcInlinedDecodeAddrHeadWf fork code pc)
    (hpc : pc + 22 < 2 ^ 256)
    (hjd22 : isValidJumpDest (validJumpDestinations code) (pc + 22) = true)
    (hd22 : opAt fork code (pc + 22) = some .jumpdest)
    (hd23 : opAt fork code (pc + 23) = some (.swap 1))
    (hd24 : opAt fork code (pc + 24) = some (.swap 0))
    (hd25 : opAt fork code (pc + 25) = some .pop)
    (hd26 : opAt fork code (pc + 26) = some .jump)
    (hov : R.length + 6 ≤ 1024) :
    ∃ C', RD fork code ee g s0 ret.toNat (loadWord ee.data off.toNat 32 :: R) mem rdata acc C' := by
  rcases hwf with ⟨hd0, hd1, hd2, hd3, ha3, hd5, ha5, hd7, ha7, hd9, hd10, hd11, hd12, hd13,
    hd14, hd15, ha15, hd18⟩
  have hok : (BitVec.ofNat 256 (pc + 22)).toNat = pc + 22 := ulit_toNat' _ hpc
  have rd := h
    |>.jumpdest hd0
    |>.dup1 hd1 (by rd_ov)
    |>.calldataload hd2
    |>.push1 1 hd3 ha3 (by rd_ov)
    |>.push1 1 hd5 ha5 (by rd_ov)
    |>.push1 160 hd7 ha7 (by rd_ov)
    |>.shl hd9
    |>.sub hd10
    |>.dup2 hd11 (by rd_ov)
    |>.and hd12
    |>.dup2 hd13 (by rd_ov)
    |>.eq hd14
    |>.push2 _ hd15 ha15 (by rd_ov)
  simp only [solcAddrMask_build', solcAddrCanon_eq hcanon] at rd
  have rdOk := rd.jumpiT hd18 (by decide) (by rw [hok]; exact hjd22)
  rw [hok] at rdOk
  exact ⟨_, rdOk
    |>.jumpdest hd22
    |>.swap2 hd23
    |>.swap1 hd24
    |>.pop hd25
    |>.jump hd26 hret⟩

set_option maxHeartbeats 400000 in
/-- A non-canonical address word: `revert(0, 0)`. -/
theorem RD.solcInlinedDecodeAddrRevert {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {pc : Nat} {off ret : U256} {R : List U256} {mem rdata : ByteArray}
    {acc : TransactionState} {C : Nat}
    (h : RD fork code ee g s0 pc (off :: ret :: R) mem rdata acc C)
    (hnc : equal (loadWord ee.data off.toNat 32)
        (bitwiseAnd (loadWord ee.data off.toNat 32) solcAddrMask) = 0)
    (hwf : solcInlinedDecodeAddrHeadWf fork code pc)
    (hr0 : opAt fork code (pc + 19) = some (.push 0))
    (hr1 : opAt fork code (pc + 19 + 1) = some (.push 0))
    (hr2 : opAt fork code (pc + 19 + 1 + 1) = some .revert)
    (hov : R.length + 6 ≤ 1024) :
    RDrev fork ee s0 := by
  rcases hwf with ⟨hd0, hd1, hd2, hd3, ha3, hd5, ha5, hd7, ha7, hd9, hd10, hd11, hd12, hd13,
    hd14, hd15, ha15, hd18⟩
  have rd := h
    |>.jumpdest hd0
    |>.dup1 hd1 (by rd_ov)
    |>.calldataload hd2
    |>.push1 1 hd3 ha3 (by rd_ov)
    |>.push1 1 hd5 ha5 (by rd_ov)
    |>.push1 160 hd7 ha7 (by rd_ov)
    |>.shl hd9
    |>.sub hd10
    |>.dup2 hd11 (by rd_ov)
    |>.and hd12
    |>.dup2 hd13 (by rd_ov)
    |>.eq hd14
    |>.push2 _ hd15 ha15 (by rd_ov)
  simp only [solcAddrMask_build', hnc] at rd
  exact (rd.jumpiNT hd18 rfl).revertStub hr0 hr1 hr2 (by rd_ov)



/-! ## Solc dispatcher scaffold — small staged lemmas off the prologue

`solcGuardPrologueRD` lands at pc 8 with `[isZero callvalue, callvalue]`.  These peel the standard
solc dispatcher: the callvalue guard (zero → continue, nonzero → revert), the calldatasize check
(`< 4` → revert), and the selector load (`PUSH0; CALLDATALOAD; PUSH1 0xe0; SHR` → the selector
word).  The guard and revert-target pushes are width-generic (`pushConst`); their widths and
immediates are read from the code with `pushWidthAt`/`pushData`, as for the selector arms.
Chain `RD.dispatchTo` (or `RD.selectorArm*`) after `solcSelectorLoad`. -/

/-- `calldatasize < 4` ⇒ the dispatcher's `LT` guard is non-zero (the short-calldata revert). -/
theorem lt_four_ne_zero_of_lt {n : Nat} (h : n < 4) :
    lessThan (BitVec.ofNat 256 n) (4 : U256) ≠ 0 := by
  have h4 : (4 : U256).toNat = 4 := rfl
  rw [ult_one (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h4]; exact h)]; decide

/-- `calldatasize ≥ 4` (no wrap) ⇒ the dispatcher's `LT` guard is zero (the dispatch path). -/
theorem lt_four_eq_zero_of_ge {n : Nat} (h : 4 ≤ n) (hb : n < 2 ^ 256) :
    lessThan (BitVec.ofNat 256 n) (4 : U256) = 0 :=
  ult_zero (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; exact h)

/-- The width of the callvalue-guard target push at pc 8, read from the code. -/
@[reducible] def solcGuardTgtWidth (code : ByteArray) : Fin 33 :=
  pushWidthAt code 8
/-- The callvalue-guard jump target, the immediate of the push at pc 8. -/
@[reducible] def solcGuardTgt (code : ByteArray) : U256 :=
  pushData code 8 (solcGuardTgtWidth code)

/-- The pc of the callvalue guard's `JUMPI`. -/
@[reducible] def solcGuardJumpiPc (code : ByteArray) : Nat :=
  8 + (1 + (solcGuardTgtWidth code).val)

/-- The dispatcher body pc after the callvalue guard's `JUMPDEST; POP`. -/
@[reducible] def solcDispatchBodyPc (code : ByteArray) : Nat :=
  (solcGuardTgt code).toNat + 1 + 1

/-- The pc of the short-calldata revert-target push in the dispatcher body (after
    `PUSH1 4; CALLDATASIZE; LT`). -/
@[reducible] def solcCalldataRevertPushPc (code : ByteArray) : Nat :=
  solcDispatchBodyPc code + 2 + 1 + 1
@[reducible] def solcCalldataRevertTgtWidth (code : ByteArray) : Fin 33 :=
  pushWidthAt code (solcCalldataRevertPushPc code)
@[reducible] def solcCalldataRevertTgt (code : ByteArray) : U256 :=
  pushData code (solcCalldataRevertPushPc code) (solcCalldataRevertTgtWidth code)

/-- The pc of the calldata-size check's `JUMPI`. -/
@[reducible] def solcCalldataJumpiPc (code : ByteArray) : Nat :=
  solcCalldataRevertPushPc code + (1 + (solcCalldataRevertTgtWidth code).val)

/-- The selector-load block pc (`PUSH0; CALLDATALOAD; PUSH1 0xe0; SHR`). -/
@[reducible] def solcSelectorLoadPc (code : ByteArray) : Nat :=
  solcCalldataJumpiPc code + 1

/-- The first selector-arm pc immediately after the selector-load block. -/
@[reducible] def solcFirstArmPcFromPrefix (code : ByteArray) : Nat :=
  solcSelectorLoadPc code + 1 + 1 + 2 + 1

/-- The standard solc external-entry prefix through selector load.

This bundles only bytecode shape.  The guard jump target's validity as a jump destination is kept
as a separate hypothesis because concrete examples usually discharge it with `jump_dest`, not
pure computation. -/
@[reducible] def solcDispatchPrefixWellFormed (fork : Fork) (code : ByteArray) (firstArmPc : Nat) :
    Prop :=
  opAt fork code 0 = some (.push 1) ∧ pushData code 0 1 = 128
  ∧ opAt fork code 2 = some (.push 1) ∧ pushData code 2 1 = 64
  ∧ opAt fork code 4 = some .mstore
  ∧ opAt fork code 5 = some .callvalue
  ∧ opAt fork code 6 = some (.dup 0)
  ∧ opAt fork code 7 = some .iszero
  ∧ opAt fork code 8 = some (.push (solcGuardTgtWidth code))
  ∧ (solcGuardTgtWidth code).val ≠ 0
  ∧ opAt fork code (solcGuardJumpiPc code) = some .jumpi
  ∧ opAt fork code (solcGuardTgt code).toNat = some .jumpdest
  ∧ opAt fork code ((solcGuardTgt code).toNat + 1) = some .pop
  ∧ opAt fork code (solcDispatchBodyPc code) = some (.push 1)
  ∧ pushData code (solcDispatchBodyPc code) 1 = 4
  ∧ opAt fork code (solcDispatchBodyPc code + 2) = some .calldatasize
  ∧ opAt fork code (solcDispatchBodyPc code + 2 + 1) = some .lt
  ∧ opAt fork code (solcCalldataRevertPushPc code)
      = some (.push (solcCalldataRevertTgtWidth code))
  ∧ (solcCalldataRevertTgtWidth code).val ≠ 0
  ∧ opAt fork code (solcCalldataJumpiPc code) = some .jumpi
  ∧ opAt fork code (solcSelectorLoadPc code) = some (.push 0)
  ∧ opAt fork code (solcSelectorLoadPc code + 1) = some .calldataload
  ∧ opAt fork code (solcSelectorLoadPc code + 1 + 1) = some (.push 1)
  ∧ pushData code (solcSelectorLoadPc code + 1 + 1) 1 = 224
  ∧ opAt fork code (solcSelectorLoadPc code + 1 + 1 + 2) = some .shr
  ∧ solcFirstArmPcFromPrefix code = firstArmPc

/-- A dispatcher prefix at a fork is one at every later fork: its layout is read from the bytes. -/
theorem solcDispatchPrefixWellFormed.mono {F : Fork} {code : ByteArray} {firstArmPc : Nat}
    (hF : F ≤ fork) (h : solcDispatchPrefixWellFormed F code firstArmPc) :
    solcDispatchPrefixWellFormed fork code firstArmPc :=
  let ⟨h0, a0, h2, a2, h4, h5, h6, h7, h8, w8, hj, hjd, hpop, hb, ab, hcds, hlt, hpr, wr, hji,
    hs0, hsl, hs1, as1, hshr, hf⟩ := h
  ⟨opAt_mono hF h0, a0, opAt_mono hF h2, a2, opAt_mono hF h4, opAt_mono hF h5, opAt_mono hF h6,
    opAt_mono hF h7, opAt_mono hF h8, w8, opAt_mono hF hj, opAt_mono hF hjd, opAt_mono hF hpop,
    opAt_mono hF hb, ab, opAt_mono hF hcds, opAt_mono hF hlt, opAt_mono hF hpr, wr,
    opAt_mono hF hji, opAt_mono hF hs0, opAt_mono hF hsl, opAt_mono hF hs1, as1,
    opAt_mono hF hshr, hf⟩

/-- Discharge a concrete `solcDispatchPrefixWellFormed` proof (concrete fork and code) by splitting
    the bundled bytecode facts and evaluating each closed equation. -/
macro "solc_dispatch_prefix" : tactic =>
  `(tactic|
    (dsimp only [solcDispatchPrefixWellFormed]
     repeat' first | apply And.intro | decide))

/-- **Callvalue-zero guard.**  From the prologue cursor (`callvalue = 0`): take the guard `JUMPI` to
    its `JUMPDEST` and `POP` the call value, reaching the dispatcher body at `ctgt + 2` with an empty
    stack. -/
theorem solcGuardCallvalueZero {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {ctgt : U256} {wC : Fin 33} {C0 : Nat}
    (h : RD fork code I g (startFrame I σ A g) 8 [isZero I.value, I.value] solcFreePtrMem
          ByteArray.empty σ C0)
    (hwv : I.value = 0) (hwC : wC.val ≠ 0)
    (hpushC : opAt fork code 8 = some (.push wC)) (hargC : pushData code 8 wC = ctgt)
    (hjumpi : opAt fork code (8 + (1 + wC.val)) = some .jumpi)
    (hjmpdest : opAt fork code ctgt.toNat = some .jumpdest)
    (hpop : opAt fork code (ctgt.toNat + 1) = some .pop)
    (hjd : isValidJumpDest (validJumpDestinations code) ctgt.toNat = true) :
    ∃ C, RD fork code I g (startFrame I σ A g) (ctgt.toNat + 1 + 1)
          [] solcFreePtrMem ByteArray.empty σ C :=
  ⟨_, h.pushConst ctgt hpushC hwC hargC (by rd_ov)
    |>.jumpiT hjumpi (by rw [hwv, isZero_zero]; decide) hjd
    |>.jumpdest hjmpdest
    |>.pop hpop⟩

/-- **Callvalue-nonzero revert.**  `callvalue ≠ 0` ⇒ the guard `JUMPI` is not taken and falls into
    the `revert(0,0)` stub — the whole run reverts. -/
theorem solcGuardCallvalueNonzeroRevert {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {code : ByteArray} {ctgt : U256} {wC : Fin 33} {C0 : Nat}
    (h : RD fork code I g (startFrame I σ A g) 8 [isZero I.value, I.value] solcFreePtrMem
          ByteArray.empty σ C0)
    (hwv : I.value ≠ 0) (hwC : wC.val ≠ 0)
    (hpushC : opAt fork code 8 = some (.push wC)) (hargC : pushData code 8 wC = ctgt)
    (hjumpi : opAt fork code (8 + (1 + wC.val)) = some .jumpi)
    (hr0 : opAt fork code (8 + (1 + wC.val) + 1) = some (.push 0))
    (hr1 : opAt fork code (8 + (1 + wC.val) + 1 + 1) = some (.push 0))
    (hr2 : opAt fork code (8 + (1 + wC.val) + 1 + 1 + 1) = some .revert) :
    RDrev fork I (startFrame I σ A g) :=
  (h.pushConst ctgt hpushC hwC hargC (by rd_ov)
    |>.jumpiNT hjumpi (isZero_eq_zero_of_ne hwv)).revertStub hr0 hr1 hr2 (by rd_ov)

/-- **Short-calldata revert.**  From the dispatcher body (post-`POP`, empty stack) with
    `calldatasize < 4`: `PUSH1 4; CALLDATASIZE; LT` is `1`, so the size `JUMPI` jumps to the
    `revert(0,0)` stub.  Width-generic in the revert-target push. -/
theorem solcCalldataShortRevert {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {bodyPc : Nat} {rtgt : U256} {wR : Fin 33} {C0 : Nat}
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
    (hr0 : opAt fork code (rtgt.toNat + 1) = some (.push 0))
    (hr1 : opAt fork code (rtgt.toNat + 1 + 1) = some (.push 0))
    (hr2 : opAt fork code (rtgt.toNat + 1 + 1 + 1) = some .revert) :
    RDrev fork I (startFrame I σ A g) :=
  (h.push1 4 hd_p4 ha_p4 (by rd_ov)
    |>.calldatasize hd_cds (by rd_ov)
    |>.lt hd_lt
    |>.pushConst rtgt hd_pR hwR ha_pR (by rd_ov)
    |>.jumpiT hd_ji (lt_four_ne_zero_of_lt hsz) hjd
    |>.jumpdest hd_jd).revertStub hr0 hr1 hr2 (by rd_ov)

/-- **Calldata-ok continue** (dual of `solcCalldataShortRevert`).  From the dispatcher body with
    `calldatasize ≥ 4`: `PUSH1 4; CALLDATASIZE; LT` is `0`, so the size `JUMPI` is not taken and
    falls through to the selector load (the `PUSH0` at the returned pc) with an empty stack. -/
theorem solcCalldataOk {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {bodyPc : Nat} {rtgt : U256} {wR : Fin 33} {C0 : Nat}
    (h : RD fork code I g (startFrame I σ A g) bodyPc [] solcFreePtrMem ByteArray.empty σ C0)
    (hsz : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hd_p4 : opAt fork code bodyPc = some (.push 1)) (ha_p4 : pushData code bodyPc 1 = 4)
    (hd_cds : opAt fork code (bodyPc + 2) = some .calldatasize)
    (hd_lt : opAt fork code (bodyPc + 2 + 1) = some .lt)
    (hwR : wR.val ≠ 0)
    (hd_pR : opAt fork code (bodyPc + 2 + 1 + 1) = some (.push wR))
    (ha_pR : pushData code (bodyPc + 2 + 1 + 1) wR = rtgt)
    (hd_ji : opAt fork code (bodyPc + 2 + 1 + 1 + (1 + wR.val)) = some .jumpi) :
    ∃ C, RD fork code I g (startFrame I σ A g) (bodyPc + 2 + 1 + 1 + (1 + wR.val) + 1)
        [] solcFreePtrMem ByteArray.empty σ C :=
  ⟨_, h.push1 4 hd_p4 ha_p4 (by rd_ov)
    |>.calldatasize hd_cds (by rd_ov)
    |>.lt hd_lt
    |>.pushConst rtgt hd_pR hwR ha_pR (by rd_ov)
    |>.jumpiNT hd_ji (lt_four_eq_zero_of_ge hsz hsize)⟩

/-- **Selector load.**  `PUSH0; CALLDATALOAD; PUSH1 0xe0; SHR` — load `calldata[0:32]` and shift
    right by 224, leaving the 4-byte function selector word on top.  The `selectorArm*` lemmas
    consume the result. -/
theorem solcSelectorLoad {code : ByteArray} {ee : Message fork} {g : Nat} {s0 : Evm fork Nat}
    {loadPc : Nat} {mem rdata : ByteArray} {acc : TransactionState} {C0 : Nat}
    {rest : List U256}
    (h : RD fork code ee g s0 loadPc rest mem rdata acc C0)
    (hp0 : opAt fork code loadPc = some (.push 0))
    (hcdl : opAt fork code (loadPc + 1) = some .calldataload)
    (hp1 : opAt fork code (loadPc + 1 + 1) = some (.push 1))
    (ha1 : pushData code (loadPc + 1 + 1) 1 = 224)
    (hshr : opAt fork code (loadPc + 1 + 1 + 2) = some .shr)
    (hov : rest.length + 2 ≤ 1024) :
    ∃ C, RD fork code ee g s0 (loadPc + 1 + 1 + 2 + 1) (solcSelectorWord ee :: rest)
        mem rdata acc C :=
  ⟨_, h.push0 hp0 (by rd_ov)
    |>.calldataload hcdl
    |>.push1 224 hp1 ha1 (by rd_ov)
    |>.shr hshr⟩

/-- Legacy solc selector load emitted as `PUSH1 0; CALLDATALOAD; PUSH1 0xe0; SHR`. -/
theorem solcLegacySelectorLoad {code : ByteArray} {ee : Message fork} {g : Nat}
    {s0 : Evm fork Nat} {loadPc : Nat} {mem rdata : ByteArray} {acc : TransactionState}
    {C0 : Nat} {rest : List U256}
    (h : RD fork code ee g s0 loadPc rest mem rdata acc C0)
    (hp0 : opAt fork code loadPc = some (.push 1)) (ha0 : pushData code loadPc 1 = 0)
    (hcdl : opAt fork code (loadPc + 2) = some .calldataload)
    (hp1 : opAt fork code (loadPc + 2 + 1) = some (.push 1))
    (ha1 : pushData code (loadPc + 2 + 1) 1 = 224)
    (hshr : opAt fork code (loadPc + 2 + 1 + 2) = some .shr)
    (hov : rest.length + 2 ≤ 1024) :
    ∃ C, RD fork code ee g s0 (loadPc + 2 + 1 + 2 + 1) (solcSelectorWord ee :: rest)
        mem rdata acc C :=
  ⟨_, h.push1 0 hp0 ha0 (by rd_ov)
    |>.calldataload hcdl
    |>.push1 224 hp1 ha1 (by rd_ov)
    |>.shr hshr⟩

/-- **Standard solc dispatcher prefix.**  From the frame's start, with zero callvalue and enough
    calldata for selector dispatch, run the free-pointer prologue, non-payable guard, calldata-size
    guard, and selector load, stopping at the first selector-dispatch pc with the selector word on
    the stack.

This is the shared front half for both linear `EQ` selector chains and solc's one-level binary
`GT` split dispatcher. -/
theorem solcDispatchReachSelector {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {code : ByteArray} {firstPc : Nat}
    (hcode : I.code = code) (hg : g ≤ I.gas) (hwv : I.value = 0)
    (hsz : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hprefix : solcDispatchPrefixWellFormed fork code firstPc)
    (hguardJd : isValidJumpDest (validJumpDestinations code) (solcGuardTgt code).toNat
      = true) :
    ∃ C, RD fork code I g (startFrame I σ A g) firstPc
        [solcSelectorWord I] solcFreePtrMem ByteArray.empty σ C := by
  obtain ⟨hd0, ha0, hd2, ha2, hd4, hd5, hd6, hd7,
    hguardPush, hguardW, hguardJumpi, hguardDest, hguardPop,
    hcdPush4, hcdArg4, hcdSize, hcdLt, hcdPushRevert, hcdW, hcdJumpi,
    hselPush0, hselLoad, hselPush224, hselArg224, hselShr, hfirst⟩ := hprefix
  have h0 := solcGuardPrologueRD (state := σ) (substate := A) hcode hg
    hd0 ha0 hd2 ha2 hd4 hd5 hd6 hd7
  obtain ⟨_, h1⟩ := solcGuardCallvalueZero h0 hwv hguardW hguardPush rfl hguardJumpi
    hguardDest hguardPop hguardJd
  obtain ⟨_, h2⟩ := solcCalldataOk h1 hsz hsize hcdPush4 hcdArg4 hcdSize hcdLt hcdW
    hcdPushRevert rfl hcdJumpi
  obtain ⟨C3, h3⟩ := solcSelectorLoad h2 hselPush0 hselLoad hselPush224 hselArg224 hselShr
    (by rd_ov)
  exact ⟨C3, hfirst ▸ h3⟩

/-- `solcDispatchReachSelector` for the legacy layout (`PUSH1 0` selector load), with every pc and
    push given explicitly rather than read from the code. -/
theorem solcLegacyDispatchReachSelector {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {code : ByteArray} {bodyPc loadPc firstPc : Nat} {guardTgt revertTgt : U256}
    {guardWidth revertWidth : Fin 33}
    (hcode : I.code = code) (hg : g ≤ I.gas) (hwv : I.value = 0)
    (hsz : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hd0 : opAt fork code 0 = some (.push 1)) (ha0 : pushData code 0 1 = 128)
    (hd2 : opAt fork code 2 = some (.push 1)) (ha2 : pushData code 2 1 = 64)
    (hd4 : opAt fork code 4 = some .mstore)
    (hd5 : opAt fork code 5 = some .callvalue)
    (hd6 : opAt fork code 6 = some (.dup 0))
    (hd7 : opAt fork code 7 = some .iszero)
    (hguardW : guardWidth.val ≠ 0)
    (hguardPush : opAt fork code 8 = some (.push guardWidth))
    (hguardArg : pushData code 8 guardWidth = guardTgt)
    (hguardJumpi : opAt fork code (8 + (1 + guardWidth.val)) = some .jumpi)
    (hguardDest : opAt fork code guardTgt.toNat = some .jumpdest)
    (hguardPop : opAt fork code (guardTgt.toNat + 1) = some .pop)
    (hguardJd : isValidJumpDest (validJumpDestinations code) guardTgt.toNat = true)
    (hbody : guardTgt.toNat + 1 + 1 = bodyPc)
    (hcdPush4 : opAt fork code bodyPc = some (.push 1)) (hcdArg4 : pushData code bodyPc 1 = 4)
    (hcdSize : opAt fork code (bodyPc + 2) = some .calldatasize)
    (hcdLt : opAt fork code (bodyPc + 2 + 1) = some .lt)
    (hrevertW : revertWidth.val ≠ 0)
    (hrevertPush : opAt fork code (bodyPc + 2 + 1 + 1) = some (.push revertWidth))
    (hrevertArg : pushData code (bodyPc + 2 + 1 + 1) revertWidth = revertTgt)
    (hcdJumpi : opAt fork code (bodyPc + 2 + 1 + 1 + (1 + revertWidth.val)) = some .jumpi)
    (hload : bodyPc + 2 + 1 + 1 + (1 + revertWidth.val) + 1 = loadPc)
    (hselPush0 : opAt fork code loadPc = some (.push 1)) (hselArg0 : pushData code loadPc 1 = 0)
    (hselLoad : opAt fork code (loadPc + 2) = some .calldataload)
    (hselPush224 : opAt fork code (loadPc + 2 + 1) = some (.push 1))
    (hselArg224 : pushData code (loadPc + 2 + 1) 1 = 224)
    (hselShr : opAt fork code (loadPc + 2 + 1 + 2) = some .shr)
    (hfirst : loadPc + 2 + 1 + 2 + 1 = firstPc) :
    ∃ C, RD fork code I g (startFrame I σ A g) firstPc
        [solcSelectorWord I] solcFreePtrMem ByteArray.empty σ C := by
  have h0 := solcGuardPrologueRD (state := σ) (substate := A) hcode hg
    hd0 ha0 hd2 ha2 hd4 hd5 hd6 hd7
  obtain ⟨_, h1⟩ := solcGuardCallvalueZero h0 hwv hguardW hguardPush hguardArg hguardJumpi
    hguardDest hguardPop hguardJd
  rw [hbody] at h1
  obtain ⟨_, h2⟩ := solcCalldataOk h1 hsz hsize hcdPush4 hcdArg4 hcdSize hcdLt hrevertW
    hrevertPush hrevertArg hcdJumpi
  rw [hload] at h2
  obtain ⟨C3, h3⟩ :=
    solcLegacySelectorLoad h2 hselPush0 hselArg0 hselLoad hselPush224 hselArg224 hselShr
      (by rd_ov)
  exact ⟨C3, hfirst ▸ h3⟩

/-- **Standard solc dispatcher reach.**  From the frame's start, with `callvalue = 0`, enough
    calldata for selector dispatch, and a matching selector arm `i`, run the whole external-entry
    scaffold: free-pointer prologue, callvalue guard, calldata-size guard, selector load, and
    `RD.dispatchTo`.

The bytecode-shape facts for the prefix are bundled in `solcDispatchPrefixWellFormed`; the selector
arms remain the `RD.dispatchTo` interface so single-arm and multi-arm dispatchers share the same
lemma. -/
theorem solcDispatchReachBody {σ : TransactionState} {A : Substate} {I : Message fork} {g : Nat}
    {code : ByteArray} {firstArmPc bodyPC i : Nat}
    (hcode : I.code = code) (hg : g ≤ I.gas) (hwv : I.value = 0)
    (hsz : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hprefix : solcDispatchPrefixWellFormed fork code firstArmPc)
    (hguardJd : isValidJumpDest (validJumpDestinations code) (solcGuardTgt code).toNat
      = true)
    (hwf : ∀ j, j ≤ i → armWellFormed fork code (nthArmPc code firstArmPc j))
    (heq0 : ∀ j, j < i →
      equal (armSel code (nthArmPc code firstArmPc j)) (solcSelectorWord I) = 0)
    (htake : equal (armSel code (nthArmPc code firstArmPc i)) (solcSelectorWord I) ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) bodyPC = true)
    (hbody : (armTgt code (nthArmPc code firstArmPc i)).toNat = bodyPC) :
    ∃ C, RD fork code I g (startFrame I σ A g) bodyPC
        [solcSelectorWord I] solcFreePtrMem ByteArray.empty σ C := by
  obtain ⟨_, h3⟩ := solcDispatchReachSelector (σ := σ) (A := A)
    hcode hg hwv hsz hsize hprefix hguardJd
  exact RD.dispatchTo bodyPC i h3 hwf heq0 htake (by rw [hbody]; exact hjd) hbody (by rd_ov)

/-! ### One-level binary selector dispatch

For larger contracts, solc may replace the single linear `EQ` chain with one `GT` pivot split whose
taken and fall-through branches are ordinary linear selector chains.  These two drivers share the
same prefix as `solcDispatchReachBody`, then perform the pivot split and finish with `RD.dispatchTo`
inside the selected half.
-/

/-- Reach a body through the **fall-through/high** half of a one-level binary selector dispatcher.
    The split pc has shape `DUP1; PUSH4 pivot; GT; PUSHk low; JUMPI`, the pivot `GT` is false, and
    the high half begins at the split fall-through pc. -/
theorem solcBinaryDispatchReachHighBody {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {code : ByteArray} {splitPc bodyPC i : Nat}
    (hcode : I.code = code) (hg : g ≤ I.gas) (hwv : I.value = 0)
    (hsz : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hprefix : solcDispatchPrefixWellFormed fork code splitPc)
    (hguardJd : isValidJumpDest (validJumpDestinations code) (solcGuardTgt code).toNat
      = true)
    (hsplit : selectorSplitWellFormed fork code splitPc)
    (hpivot : greaterThan (armSel code splitPc) (solcSelectorWord I) = 0)
    (hwf : ∀ j, j ≤ i →
      armWellFormed fork code (nthArmPc code (armNext code splitPc) j))
    (heq0 : ∀ j, j < i →
      equal (armSel code (nthArmPc code (armNext code splitPc) j))
        (solcSelectorWord I) = 0)
    (htake : equal (armSel code (nthArmPc code (armNext code splitPc) i))
        (solcSelectorWord I) ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) bodyPC = true)
    (hbody : (armTgt code (nthArmPc code (armNext code splitPc) i)).toNat
        = bodyPC) :
    ∃ C, RD fork code I g (startFrame I σ A g) bodyPC
        [solcSelectorWord I] solcFreePtrMem ByteArray.empty σ C := by
  obtain ⟨_, hsplitPc⟩ := solcDispatchReachSelector (σ := σ) (A := A)
    hcode hg hwv hsz hsize hprefix hguardJd
  exact RD.dispatchTo bodyPC i (hsplitPc.selectorSplitNotTakenAuto hsplit hpivot (by rd_ov))
    hwf heq0 htake (by rw [hbody]; exact hjd) hbody (by rd_ov)

/-- Reach a body through the **taken/low** half of a one-level binary selector dispatcher.  The
    split pc has shape `DUP1; PUSH4 pivot; GT; PUSHk lowJumpdest; JUMPI`; after the taken jump, the
    driver steps the low-half `JUMPDEST` and then runs the linear `EQ` chain beginning at
    `armTgt code splitPc + 1`. -/
theorem solcBinaryDispatchReachLowBody {σ : TransactionState} {A : Substate} {I : Message fork}
    {g : Nat} {code : ByteArray} {splitPc bodyPC i : Nat}
    (hcode : I.code = code) (hg : g ≤ I.gas) (hwv : I.value = 0)
    (hsz : 4 ≤ I.data.size) (hsize : I.data.size < 2 ^ 256)
    (hprefix : solcDispatchPrefixWellFormed fork code splitPc)
    (hguardJd : isValidJumpDest (validJumpDestinations code) (solcGuardTgt code).toNat
      = true)
    (hsplit : selectorSplitWellFormed fork code splitPc)
    (hpivot : greaterThan (armSel code splitPc) (solcSelectorWord I) ≠ 0)
    (hsplitJd : isValidJumpDest (validJumpDestinations code) (armTgt code splitPc).toNat
      = true)
    (hlowJumpdest : opAt fork code (armTgt code splitPc).toNat = some .jumpdest)
    (hwf : ∀ j, j ≤ i →
      armWellFormed fork code (nthArmPc code ((armTgt code splitPc).toNat + 1) j))
    (heq0 : ∀ j, j < i →
      equal (armSel code (nthArmPc code ((armTgt code splitPc).toNat + 1) j))
        (solcSelectorWord I) = 0)
    (htake : equal (armSel code (nthArmPc code ((armTgt code splitPc).toNat + 1) i))
        (solcSelectorWord I) ≠ 0)
    (hjd : isValidJumpDest (validJumpDestinations code) bodyPC = true)
    (hbody : (armTgt code (nthArmPc code ((armTgt code splitPc).toNat + 1) i)).toNat
        = bodyPC) :
    ∃ C, RD fork code I g (startFrame I σ A g) bodyPC
        [solcSelectorWord I] solcFreePtrMem ByteArray.empty σ C := by
  obtain ⟨_, hsplitPc⟩ := solcDispatchReachSelector (σ := σ) (A := A)
    hcode hg hwv hsz hsize hprefix hguardJd
  exact RD.dispatchTo bodyPC i
    ((hsplitPc.selectorSplitTakenAuto hsplit hpivot hsplitJd (by rd_ov)).jumpdest hlowJumpdest)
    hwf heq0 htake (by rw [hbody]; exact hjd) hbody (by rd_ov)

/-- The word in storage slot `slot` of the executing account, slot-first. -/
abbrev solcSlotWordAt (slot : U256) (σ : TransactionState) (I : Message fork) : U256 :=
  solcSlotWord σ I slot

/-- The address stored (solc-masked to 160 bits) in storage slot `slot` of the executing account. -/
abbrev solcAddressSlotWord (slot : U256) (σ : TransactionState) (I : Message fork) : U256 :=
  bitwiseAnd (solcSlotWordAt slot σ I) solcAddrMask

end Reasoning.Reach
