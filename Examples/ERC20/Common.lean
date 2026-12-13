import Examples.ERC20.RuntimeBlocks
import Examples.ERC20.Spec
import Examples.ERC20.Selectors
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.Solc
import Reasoning.SteleBody
import Reasoning.Storage
import Reasoning.Memory
import Reasoning.SolcRoutines
import Examples.ERC20.Lemmas

/-!
# ERC20 — shared routines of the runtime bytecode

solc emits each ABI decoder, encoder and checked-arithmetic routine once and calls it from every
function.  The lemmas here compose the generated block summaries of `RuntimeBlocks.lean` through
each routine, from its entry to the dynamic return address its caller pushed, so the function
files chain one lemma per routine.
-/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Examples.ERC20.RuntimeBlocks
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The literal the bytecode pushes as the address mask is solc's. -/
theorem erc20AddrMask_eq :
    (0xffffffffffffffffffffffffffffffffffffffff : U256) = solcAddrMask := by decide

section Routines

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {mem rdata : ByteArray} {st : TransactionState} {C : Nat}
include hF

/-! ## ABI decoding of one word -/

/-- The address decoder (pc 1874) on a canonical word returns the word to `ret`. -/
theorem erc20DecodeAddrOk {off e ret : U256} {n : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1874 (off :: e :: ret :: R) mem rdata st C)
    (hoff : off.toNat = n) (hcanon : (calldataWord msg.data n).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true) (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat (calldataWord msg.data n :: R)
      mem rdata st C' := by
  subst hoff
  have h1 := erc20_block_1874 hF (by rd_ov) h
  have h2 := erc20_block_1852 hF (by rd_ov) h1
  have h3 := erc20_block_1835 hF (by rd_ov) h2
  have h4 := erc20_block_1804 hF (by rd_ov) (by jump_dest) h3
  have h5 := erc20_block_1845 hF (by jump_dest) h4
  have h6 := erc20_block_1861_taken hF (by rd_ov)
    (by rw [erc20AddrMask_eq, solcAddrCanon_eq hcanon]; decide) h5
  have h7 := erc20_block_1871 hF (by jump_dest) h6
  exact ⟨_, erc20_block_1888 hF hret h7⟩

/-- The address decoder (pc 1874) reverts on a word with high bits set. -/
theorem erc20DecodeAddrRevert {off e ret : U256} {n : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1874 (off :: e :: ret :: R) mem rdata st C)
    (hoff : off.toNat = n) (hnc : ¬ (calldataWord msg.data n).toNat < 2 ^ 160)
    (hov : R.length + 16 ≤ 1024) :
    RDrev fork msg e0 := by
  subst hoff
  have h1 := erc20_block_1874 hF (by rd_ov) h
  have h2 := erc20_block_1852 hF (by rd_ov) h1
  have h3 := erc20_block_1835 hF (by rd_ov) h2
  have h4 := erc20_block_1804 hF (by rd_ov) (by jump_dest) h3
  have h5 := erc20_block_1845 hF (by jump_dest) h4
  have hc : equal (calldataWord msg.data off.toNat)
      (bitwiseAnd (calldataWord msg.data off.toNat)
        (0xffffffffffffffffffffffffffffffffffffffff : U256)) = 0 := by
    rw [erc20AddrMask_eq]
    exact uInt256_eq_zero_of_ne fun h1 => hnc (solcAddrCanonical_of_clean h1)
  exact erc20_block_1868 hF (by rd_ov) (erc20_block_1861_fallthrough hF (by rd_ov) hc h5)

/-- The `uint256` decoder (pc 1925) returns the word to `ret`. -/
theorem erc20DecodeUintOk {off e ret : U256} {n : Nat} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1925 (off :: e :: ret :: R) mem rdata st C)
    (hoff : off.toNat = n) (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true) (hov : R.length + 16 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat (calldataWord msg.data n :: R)
      mem rdata st C' := by
  subst hoff
  have h1 := erc20_block_1925 hF (by rd_ov) h
  have h2 := erc20_block_1903 hF (by rd_ov) h1
  have h3 := erc20_block_1894 hF (by rd_ov) (by jump_dest) h2
  have h4 := erc20_block_1912_taken hF (by rd_ov) (by rw [uInt256_eq_self]; decide) h3
  have h5 := erc20_block_1922 hF (by jump_dest) h4
  exact ⟨_, erc20_block_1939 hF hret h5⟩

/-! ## The ABI decoders of the six functions

Each decoder is entered with `[4, end, ret]` on the stack, `end = 4 + (size - 4)` the end of
the call data, and returns the decoded words to `ret`. -/

/-- The end of the call data, as the dispatcher computes it. -/
abbrev erc20CalldataEnd (msg : Message fork) : U256 :=
  (4 : U256) + (BitVec.ofNat 256 msg.data.size - (4 : U256))

omit hF in
theorem erc20CalldataEnd_sub (msg : Message fork) :
    erc20CalldataEnd msg - 4 = sub (BitVec.ofNat 256 msg.data.size) (4 : U256) := by
  simp only [erc20CalldataEnd, sub_eq_sub]; bv_omega

omit hF in
/-- The decoder's length check passes when the call data holds `n` words after the selector. -/
theorem erc20LenCheckOk (msg : Message fork) {n : Nat} (hlen : 4 + 32 * n ≤ msg.data.size)
    (hhi : msg.data.size < 2 ^ 255 + 4) (hsz : msg.data.size < 2 ^ 256) :
    isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * n))) ≠ 0 := by
  rw [erc20CalldataEnd_sub, solcCalldataStaticLenCheckOk hlen hhi hsz, isZero_zero]; decide

omit hF in
/-- The decoder's length check fails on short call data. -/
theorem erc20LenCheckShort (msg : Message fork) {n : Nat} (hhead : 4 ≤ msg.data.size)
    (hshort : msg.data.size < 4 + 32 * n) (hsz : msg.data.size < 2 ^ 256)
    (hneed : 32 * n < 2 ^ 255) :
    isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * n))) = 0 := by
  rw [erc20CalldataEnd_sub, solcCalldataStaticLenCheckShort hhead hshort hsz hneed]; decide

omit hF in
/-- The decoder's length check fails on call data longer than `2^255 + 4` bytes. -/
theorem erc20LenCheckHuge (msg : Message fork) {n : Nat} (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsz : msg.data.size < 2 ^ 256) (hneed : 32 * n < 2 ^ 255) :
    isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * n))) = 0 := by
  rw [erc20CalldataEnd_sub, solcCalldataStaticLenCheckHuge hbig hsz hneed]; decide

/-- `(address, uint256)` (pc 1945): both words to `ret`. -/
theorem erc20DecAddrUintOk {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1945 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) ≠ 0)
    (hcanon : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true) (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat
      (calldataWord msg.data 36 :: calldataWord msg.data 4 :: R) mem rdata st C' := by
  have h1 := erc20_block_1967 hF (by rd_ov) (erc20_block_1945_taken hF (by rd_ov) hlen h)
  obtain ⟨_, h2⟩ := erc20DecodeAddrOk hF h1 (n := 4) (by decide) hcanon (by jump_dest) (by rd_ov)
  have h3 := erc20_block_1980 hF (by rd_ov) h2
  obtain ⟨_, h4⟩ := erc20DecodeUintOk hF h3 (n := 36) (by decide) (by jump_dest) (by rd_ov)
  exact ⟨_, erc20_block_1997 hF hret h4⟩

theorem erc20DecAddrUintShort {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1945 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) = 0)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20_block_1800 hF (by rd_ov)
    (erc20_block_1959 hF (by rd_ov) (erc20_block_1945_fallthrough hF (by rd_ov) hlen h))

theorem erc20DecAddrUintNoncanon {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 1945 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) ≠ 0)
    (hnc : ¬ (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20DecodeAddrRevert hF
    (erc20_block_1967 hF (by rd_ov) (erc20_block_1945_taken hF (by rd_ov) hlen h)) (n := 4) (by decide) hnc (by rd_ov)

/-- `(address, address, uint256)` (pc 2098): the three words to `ret`. -/
theorem erc20DecAddrAddrUintOk {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2098 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 3))) ≠ 0)
    (hcanon0 : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hcanon1 : (calldataWord msg.data 36).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true) (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat
      (calldataWord msg.data 68 :: calldataWord msg.data 36 :: calldataWord msg.data 4 :: R)
      mem rdata st C' := by
  have h1 := erc20_block_2121 hF (by rd_ov) (erc20_block_2098_taken hF (by rd_ov) hlen h)
  obtain ⟨_, h2⟩ := erc20DecodeAddrOk hF h1 (n := 4) (by decide) hcanon0 (by jump_dest) (by rd_ov)
  have h3 := erc20_block_2134 hF (by rd_ov) h2
  obtain ⟨_, h4⟩ := erc20DecodeAddrOk hF h3 (n := 36) (by decide) hcanon1 (by jump_dest) (by rd_ov)
  have h5 := erc20_block_2151 hF (by rd_ov) h4
  obtain ⟨_, h6⟩ := erc20DecodeUintOk hF h5 (n := 68) (by decide) (by jump_dest) (by rd_ov)
  exact ⟨_, erc20_block_2168 hF hret h6⟩

theorem erc20DecAddrAddrUintShort {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2098 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 3))) = 0)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20_block_1800 hF (by rd_ov)
    (erc20_block_2113 hF (by rd_ov) (erc20_block_2098_fallthrough hF (by rd_ov) hlen h))

theorem erc20DecAddrAddrUintNoncanon0 {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2098 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 3))) ≠ 0)
    (hnc : ¬ (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20DecodeAddrRevert hF
    (erc20_block_2121 hF (by rd_ov) (erc20_block_2098_taken hF (by rd_ov) hlen h)) (n := 4) (by decide) hnc (by rd_ov)

theorem erc20DecAddrAddrUintNoncanon1 {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2098 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 3))) ≠ 0)
    (hcanon0 : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hnc : ¬ (calldataWord msg.data 36).toNat < 2 ^ 160)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_2121 hF (by rd_ov) (erc20_block_2098_taken hF (by rd_ov) hlen h)
  obtain ⟨_, h2⟩ := erc20DecodeAddrOk hF h1 (n := 4) (by decide) hcanon0 (by jump_dest) (by rd_ov)
  exact erc20DecodeAddrRevert hF (erc20_block_2134 hF (by rd_ov) h2) (n := 36) (by decide) hnc (by rd_ov)

/-- `(address)` (pc 2178): the word to `ret`. -/
theorem erc20DecAddrOk {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2178 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 1))) ≠ 0)
    (hcanon : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true) (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat (calldataWord msg.data 4 :: R) mem rdata st C' := by
  have h1 := erc20_block_2199 hF (by rd_ov) (erc20_block_2178_taken hF (by rd_ov) hlen h)
  obtain ⟨_, h2⟩ := erc20DecodeAddrOk hF h1 (n := 4) (by decide) hcanon (by jump_dest) (by rd_ov)
  exact ⟨_, erc20_block_2212 hF hret h2⟩

theorem erc20DecAddrShort {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2178 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 1))) = 0)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20_block_1800 hF (by rd_ov)
    (erc20_block_2191 hF (by rd_ov) (erc20_block_2178_fallthrough hF (by rd_ov) hlen h))

theorem erc20DecAddrNoncanon {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2178 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 1))) ≠ 0)
    (hnc : ¬ (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20DecodeAddrRevert hF
    (erc20_block_2199 hF (by rd_ov) (erc20_block_2178_taken hF (by rd_ov) hlen h)) (n := 4) (by decide) hnc (by rd_ov)

/-- `(address, address)` (pc 2221): both words to `ret`. -/
theorem erc20DecAddrAddrOk {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2221 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) ≠ 0)
    (hcanon0 : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hcanon1 : (calldataWord msg.data 36).toNat < 2 ^ 160)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true) (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat
      (calldataWord msg.data 36 :: calldataWord msg.data 4 :: R) mem rdata st C' := by
  have h1 := erc20_block_2243 hF (by rd_ov) (erc20_block_2221_taken hF (by rd_ov) hlen h)
  obtain ⟨_, h2⟩ := erc20DecodeAddrOk hF h1 (n := 4) (by decide) hcanon0 (by jump_dest) (by rd_ov)
  have h3 := erc20_block_2256 hF (by rd_ov) h2
  obtain ⟨_, h4⟩ := erc20DecodeAddrOk hF h3 (n := 36) (by decide) hcanon1 (by jump_dest) (by rd_ov)
  exact ⟨_, erc20_block_2273 hF hret h4⟩

theorem erc20DecAddrAddrShort {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2221 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) = 0)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20_block_1800 hF (by rd_ov)
    (erc20_block_2235 hF (by rd_ov) (erc20_block_2221_fallthrough hF (by rd_ov) hlen h))

theorem erc20DecAddrAddrNoncanon0 {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2221 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) ≠ 0)
    (hnc : ¬ (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 :=
  erc20DecodeAddrRevert hF
    (erc20_block_2243 hF (by rd_ov) (erc20_block_2221_taken hF (by rd_ov) hlen h)) (n := 4) (by decide) hnc (by rd_ov)

theorem erc20DecAddrAddrNoncanon1 {ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2221 (4 :: erc20CalldataEnd msg :: ret :: R) mem rdata st C)
    (hlen : isZero (signedLessThan (erc20CalldataEnd msg - 4) (BitVec.ofNat 256 (32 * 2))) ≠ 0)
    (hcanon0 : (calldataWord msg.data 4).toNat < 2 ^ 160)
    (hnc : ¬ (calldataWord msg.data 36).toNat < 2 ^ 160)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_2243 hF (by rd_ov) (erc20_block_2221_taken hF (by rd_ov) hlen h)
  obtain ⟨_, h2⟩ := erc20DecodeAddrOk hF h1 (n := 4) (by decide) hcanon0 (by jump_dest) (by rd_ov)
  exact erc20DecodeAddrRevert hF (erc20_block_2256 hF (by rd_ov) h2) (n := 36) (by decide) hnc (by rd_ov)

end Routines

/-! ## Memory

Between routines solc's memory is word-aligned and holds the free pointer `0x80` at `0x40`
(`MemOk`).  The hash scratch words (`0x00`, `0x20`) and the heap (from `0x80`) are written; the
free pointer is not. -/

/-- solc's memory discipline: word-aligned, the free pointer `0x80` at `0x40`. -/
def MemOk (mem : ByteArray) : Prop :=
  mem.size % 32 = 0 ∧ Holds mem 64 (wordBytes 128)

theorem memOk_solcFreePtrMem : MemOk solcFreePtrMem :=
  ⟨solcFreePtrMem_mod, solcFreePtrMem_holds64⟩

theorem MemOk.writeWord {mem : ByteArray} (h : MemOk mem) {a : U256} (w : U256)
    (ha : a.toNat + 32 ≤ 64 ∨ 96 ≤ a.toNat) : MemOk (Reasoning.Theory.writeWord mem a w) :=
  ⟨size_writeWord_mod h.1 a w, h.2.writeWord h.1 w (by rw [size_wordBytes]; omega)⟩

theorem MemOk.grow {mem : ByteArray} (h : MemOk mem) (r : List (U256 × U256)) :
    MemOk (Reasoning.Reach.grow mem r) :=
  ⟨size_grow_mod h.1 r, h.2.grow r⟩

/-- The two hash words `key ++ slot`, written key first at `0x00` and `0x20`. -/
theorem erc20HashHolds {mem : ByteArray} (hmod : mem.size % 32 = 0) (k s : U256) :
    Holds (writeWord (writeWord mem 0 k) ((32 : U256) + 0) s) 0 (wordBytes k ++ wordBytes s) := by
  rw [show ((32 : U256) + 0) = 32 from rfl]; exact holds_writeWord_key_slot hmod

theorem erc20HashSize (k s : U256) :
    (wordBytes k ++ wordBytes s).size = ((32 : U256) + ((32 : U256) + (0 : U256))).toNat := by
  rw [ByteArray.size_append, size_wordBytes, size_wordBytes]; rfl

/-- Writing both hash words keeps `MemOk`. -/
theorem MemOk.hash {mem : ByteArray} (h : MemOk mem) (k s : U256) :
    MemOk (Reasoning.Theory.writeWord (Reasoning.Theory.writeWord mem 0 k) ((32 : U256) + 0) s) :=
  (h.writeWord (a := 0) k (by decide)).writeWord (a := (32 : U256) + 0) s (by decide)

/-- A canonical address word, masked twice by the bytecode, is itself. -/
theorem erc20Mask2 {w : U256} (hw : w.toNat < 2 ^ 160) :
    bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
      (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) w) = w := by
  rw [erc20AddrMask_eq, solcAddrMask_clean_left hw, solcAddrMask_clean_left hw]

theorem erc20Mask2_caller (a : Address) :
    bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256)
      (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) a.toU256) = a.toU256 :=
  erc20Mask2 (Address.toNat_toU256_lt a)

theorem erc20Mask1_caller (a : Address) :
    bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) a.toU256 = a.toU256 := by
  rw [erc20AddrMask_eq, solcAddrMask_clean_left (Address.toNat_toU256_lt a)]

theorem addressModulus_eq : EVM.addressModulus = 2 ^ 160 := rfl

/-! ## Mapping slots, as the bytecode hashes them -/

theorem erc20BalanceOfSlot_keccak (a : Address) :
    keccak (wordBytes a.toU256 ++ wordBytes 0) = erc20BalanceOfSlot (.address a) := rfl

theorem erc20AllowanceOwnerSlot_keccak (a : Address) :
    keccak (wordBytes a.toU256 ++ wordBytes 1) = erc20AllowanceOwnerSlot (.address a) := rfl

theorem erc20AllowanceSlot_keccak (o s : Address) :
    keccak (wordBytes s.toU256 ++ wordBytes (erc20AllowanceOwnerSlot (.address o))) =
      erc20AllowanceSlot (.address o) (.address s) := rfl

/-- A canonical word read as an address converts back to the word. -/
theorem erc20AddrWord {w : U256} (hw : w.toNat < 2 ^ 160) : (toAddressMasked w).toU256 = w :=
  toU256_toAddressMasked_of_canonical hw

/-- The mapping slot solc hashes for a canonical `owner` word. -/
theorem balanceOfKeccakSlot {w : U256} (hw : w.toNat < 2 ^ 160) :
    keccak (wordBytes w ++ wordBytes 0) = erc20BalanceOfSlot (.address (toAddressMasked w)) := by
  simp only [erc20BalanceOfSlot, erc20MappingSlot, keyValueToWord, erc20AddrWord hw]

theorem erc20RetHolds {mem : ByteArray} (hm : MemOk mem) (v : U256) :
    Holds (writeWord mem ((128 : U256) + 0) v) (128 : U256).toNat (wordBytes v) :=
  holds_writeWord hm.1 _ v

theorem erc20RetSize (v : U256) : (wordBytes v).size = ((128 : U256) + 32 - 128).toNat := by
  rw [size_wordBytes]; rfl

section Routines2

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {mem rdata : ByteArray} {st : TransactionState} {C : Nat}
include hF

/-! ## ABI encoding of the return word -/

/-- The `bool` encoder (pc 2033) stores the cleaned word at `m` and returns `m + 32`. -/
theorem erc20EncodeBool {m v ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2033 (m :: v :: ret :: R) mem rdata st C)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true)
    (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat ((m + 32) :: R)
      (writeWord mem (m + 0) (isZero (isZero v))) rdata st C' :=
  ⟨_, erc20_block_2052 hF hret <| erc20_block_2027 hF (by rd_ov) (by jump_dest) <|
    erc20_block_2007 hF (by rd_ov) (by jump_dest) <| erc20_block_2018 hF (by rd_ov) <|
      erc20_block_2033 hF (by rd_ov) h⟩

/-- The `uint256` encoder (pc 2073) stores the word at `m` and returns `m + 32`. -/
theorem erc20EncodeUint {m v ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2073 (m :: v :: ret :: R) mem rdata st C)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true)
    (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat ((m + 32) :: R)
      (writeWord mem (m + 0) v) rdata st C' :=
  ⟨_, erc20_block_2092 hF hret <| erc20_block_2067 hF (by rd_ov) (by jump_dest) <|
    erc20_block_1894 hF (by rd_ov) (by jump_dest) <| erc20_block_2058 hF (by rd_ov) <|
      erc20_block_2073 hF (by rd_ov) h⟩

/-- `approve` returns its `bool` (pc 126 → 139). -/
theorem erc20ReturnBool126 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 126 (v :: R) mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDret fork msg e0 st (wordBytes (isZero (isZero v))) := by
  obtain ⟨_, h1⟩ := erc20EncodeBool hF (erc20_block_126 hF (by rd_ov) hm.2 h) (by jump_dest)
    (by rd_ov)
  exact erc20_block_139 hF (by rd_ov) (hm.writeWord (a := (128 : U256) + 0) _ (by decide)).2
    (erc20RetHolds hm _)
    (erc20RetSize _) h1

/-- `transferFrom` returns its `bool` (pc 204 → 217). -/
theorem erc20ReturnBool204 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 204 (v :: R) mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDret fork msg e0 st (wordBytes (isZero (isZero v))) := by
  obtain ⟨_, h1⟩ := erc20EncodeBool hF (erc20_block_204 hF (by rd_ov) hm.2 h) (by jump_dest)
    (by rd_ov)
  exact erc20_block_217 hF (by rd_ov) (hm.writeWord (a := (128 : U256) + 0) _ (by decide)).2
    (erc20RetHolds hm _)
    (erc20RetSize _) h1

/-- `transfer` returns its `bool` (pc 300 → 313). -/
theorem erc20ReturnBool300 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 300 (v :: R) mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDret fork msg e0 st (wordBytes (isZero (isZero v))) := by
  obtain ⟨_, h1⟩ := erc20EncodeBool hF (erc20_block_300 hF (by rd_ov) hm.2 h) (by jump_dest)
    (by rd_ov)
  exact erc20_block_313 hF (by rd_ov) (hm.writeWord (a := (128 : U256) + 0) _ (by decide)).2
    (erc20RetHolds hm _)
    (erc20RetSize _) h1

/-- `totalSupply` returns its word (pc 156 → 169). -/
theorem erc20ReturnUint156 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 156 (v :: R) mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDret fork msg e0 st (wordBytes v) := by
  obtain ⟨_, h1⟩ := erc20EncodeUint hF (erc20_block_156 hF (by rd_ov) hm.2 h) (by jump_dest)
    (by rd_ov)
  exact erc20_block_169 hF (by rd_ov) (hm.writeWord (a := (128 : U256) + 0) _ (by decide)).2
    (erc20RetHolds hm _)
    (erc20RetSize _) h1

/-- `balanceOf` returns its word (pc 252 → 265). -/
theorem erc20ReturnUint252 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 252 (v :: R) mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDret fork msg e0 st (wordBytes v) := by
  obtain ⟨_, h1⟩ := erc20EncodeUint hF (erc20_block_252 hF (by rd_ov) hm.2 h) (by jump_dest)
    (by rd_ov)
  exact erc20_block_265 hF (by rd_ov) (hm.writeWord (a := (128 : U256) + 0) _ (by decide)).2
    (erc20RetHolds hm _)
    (erc20RetSize _) h1

/-- `allowance` returns its word (pc 348 → 361). -/
theorem erc20ReturnUint348 {v : U256} {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 348 (v :: R) mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDret fork msg e0 st (wordBytes v) := by
  obtain ⟨_, h1⟩ := erc20EncodeUint hF (erc20_block_348 hF (by rd_ov) hm.2 h) (by jump_dest)
    (by rd_ov)
  exact erc20_block_361 hF (by rd_ov) (hm.writeWord (a := (128 : U256) + 0) _ (by decide)).2
    (erc20RetHolds hm _)
    (erc20RetSize _) h1

/-! ## Checked arithmetic -/

/-- Checked `a - b` (pc 2552) without underflow returns `a - b` to `ret`. -/
theorem erc20CheckedSub {a b ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2552 (a :: b :: ret :: R) mem rdata st C)
    (hle : b.toNat ≤ a.toNat)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true)
    (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat ((a - b) :: R) mem rdata st C' := by
  have h1 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2552 hF (by rd_ov) h)
  have h2 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2562 hF (by rd_ov) h1)
  have hc : isZero (greaterThan (a - b) a) ≠ 0 := by
    rw [ugt_zero (by rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hle)]; omega),
      isZero_zero]; decide
  exact ⟨_, erc20_block_2597 hF hret (erc20_block_2573_taken hF (by rd_ov) hc h2)⟩

/-- Checked `a - b` (pc 2552) with underflow panics. -/
theorem erc20CheckedSubRevert {a b ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2552 (a :: b :: ret :: R) mem rdata st C)
    (hlt : a.toNat < b.toNat) (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2552 hF (by rd_ov) h)
  have h2 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2562 hF (by rd_ov) h1)
  have hc : isZero (greaterThan (a - b) a) = 0 := by
    rw [gt_sub_self_of_underflow hlt]; decide
  exact erc20_block_2507 hF (by rd_ov)
    (erc20_block_2589 hF (by rd_ov) (erc20_block_2573_fallthrough hF (by rd_ov) hc h2))

/-- Checked `a + b` (pc 2603) without overflow returns `a + b` to `ret`. -/
theorem erc20CheckedAdd {a b ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2603 (a :: b :: ret :: R) mem rdata st C)
    (hfit : a.toNat + b.toNat < 2 ^ 256)
    (hret : isValidJumpDest (validJumpDestinations erc20Bytecode) ret.toNat = true)
    (hov : R.length + 24 ≤ 1024) :
    ∃ C', RD fork erc20Bytecode msg g e0 ret.toNat ((a + b) :: R) mem rdata st C' := by
  have h1 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2603 hF (by rd_ov) h)
  have h2 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2613 hF (by rd_ov) h1)
  have hc : isZero (greaterThan a (a + b)) ≠ 0 := by
    rw [ugt_zero (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]; omega), isZero_zero]; decide
  exact ⟨_, erc20_block_2648 hF hret (erc20_block_2624_taken hF (by rd_ov) hc h2)⟩

/-- Checked `a + b` (pc 2603) with overflow panics. -/
theorem erc20CheckedAddRevert {a b ret : U256} {R : List U256}
    (h : RD fork erc20Bytecode msg g e0 2603 (a :: b :: ret :: R) mem rdata st C)
    (hover : 2 ^ 256 ≤ a.toNat + b.toNat) (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2603 hF (by rd_ov) h)
  have h2 := erc20_block_1894 hF (by rd_ov) (by jump_dest) (erc20_block_2613 hF (by rd_ov) h1)
  have hc : isZero (greaterThan a (a + b)) = 0 := by
    have hlt := lt_add_self_of_overflow hover
    have : greaterThan a (a + b) = 1 := by
      unfold lessThan at hlt; unfold greaterThan; split at hlt <;> simp_all
    rw [this]; decide
  exact erc20_block_2507 hF (by rd_ov)
    (erc20_block_2640 hF (by rd_ov) (erc20_block_2624_fallthrough hF (by rd_ov) hc h2))

/-! ## `require` failures: `Error(string)` reverts -/

/-- "ERC20: insufficient balance" (pc 874 → 923, from `transferFrom`). -/
theorem erc20BalanceError874 {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 874 R mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_874 hF (by rd_ov) hm.2 h
  have m1 := hm.writeWord (a := 128)
    (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256) (by decide)
  have h2 := erc20_block_2477 hF (by rd_ov) h1
  have m2 := m1.writeWord (a := (4 : U256) + 128 + 0)
    (((4 : U256) + 128 + 32) - ((4 : U256) + 128)) (by decide)
  have h3 := erc20_block_2283 hF (by rd_ov) (by jump_dest) (erc20_block_2443 hF (by rd_ov) h2)
  have m3 := m2.writeWord (a := (4 : U256) + 128 + 32) 27 (by decide)
  have h4 := erc20_block_2403 hF (by rd_ov) (by jump_dest) (erc20_block_2455 hF (by rd_ov) h3)
  have m4 := m3.writeWord (a := (4 : U256) + 128 + 32 + 32 + 0)
    (0x45524332303a20696e73756666696369656e742062616c616e63650000000000 : U256) (by decide)
  have h5 := erc20_block_2500 hF (by jump_dest) (erc20_block_2466 hF (by rd_ov) (by jump_dest) h4)
  exact erc20_block_923 hF (by rd_ov) m4.2 h5

/-- "ERC20: insufficient balance" (pc 1435 → 1484, from `transfer`). -/
theorem erc20BalanceError1435 {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 1435 R mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_1435 hF (by rd_ov) hm.2 h
  have m1 := hm.writeWord (a := 128)
    (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256) (by decide)
  have h2 := erc20_block_2477 hF (by rd_ov) h1
  have m2 := m1.writeWord (a := (4 : U256) + 128 + 0)
    (((4 : U256) + 128 + 32) - ((4 : U256) + 128)) (by decide)
  have h3 := erc20_block_2283 hF (by rd_ov) (by jump_dest) (erc20_block_2443 hF (by rd_ov) h2)
  have m3 := m2.writeWord (a := (4 : U256) + 128 + 32) 27 (by decide)
  have h4 := erc20_block_2403 hF (by rd_ov) (by jump_dest) (erc20_block_2455 hF (by rd_ov) h3)
  have m4 := m3.writeWord (a := (4 : U256) + 128 + 32 + 32 + 0)
    (0x45524332303a20696e73756666696369656e742062616c616e63650000000000 : U256) (by decide)
  have h5 := erc20_block_2500 hF (by jump_dest) (erc20_block_2466 hF (by rd_ov) (by jump_dest) h4)
  exact erc20_block_1484 hF (by rd_ov) m4.2 h5

/-- "ERC20: insufficient allowance" (pc 747 → 796, from `transferFrom`). -/
theorem erc20AllowanceError747 {R : List U256} (hm : MemOk mem)
    (h : RD fork erc20Bytecode msg g e0 747 R mem rdata st C) (hov : R.length + 24 ≤ 1024) :
    RDrev fork msg e0 := by
  have h1 := erc20_block_747 hF (by rd_ov) hm.2 h
  have m1 := hm.writeWord (a := 128)
    (0x8c379a000000000000000000000000000000000000000000000000000000000 : U256) (by decide)
  have h2 := erc20_block_2373 hF (by rd_ov) h1
  have m2 := m1.writeWord (a := (4 : U256) + 128 + 0)
    (((4 : U256) + 128 + 32) - ((4 : U256) + 128)) (by decide)
  have h3 := erc20_block_2283 hF (by rd_ov) (by jump_dest) (erc20_block_2339 hF (by rd_ov) h2)
  have m3 := m2.writeWord (a := (4 : U256) + 128 + 32) 29 (by decide)
  have h4 := erc20_block_2299 hF (by rd_ov) (by jump_dest) (erc20_block_2351 hF (by rd_ov) h3)
  have m4 := m3.writeWord (a := (4 : U256) + 128 + 32 + 32 + 0)
    (0x45524332303a20696e73756666696369656e7420616c6c6f77616e6365000000 : U256) (by decide)
  have h5 := erc20_block_2396 hF (by jump_dest) (erc20_block_2362 hF (by rd_ov) (by jump_dest) h4)
  exact erc20_block_796 hF (by rd_ov) m4.2 h5

end Routines2

/-! ## Dispatch

solc's dispatcher (pcs 0–96) stores the free pointer, reverts on call value (the six functions are
non-payable), reverts on call data shorter than a selector, and compares the selector word with
the six selectors in turn (`approve`, `totalSupply`, `transferFrom`, `balanceOf`, `transfer`,
`allowance`); a miss falls into `REVERT`.  On the Stele side `dispatchMsg` is the first-match scan of
the six transitions. -/

abbrev approveSel : ByteArray := ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩
abbrev totalSupplySel : ByteArray := ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩
abbrev transferFromSel : ByteArray := ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩
abbrev balanceOfSel : ByteArray := ⟨#[0x70, 0xa0, 0x82, 0x31]⟩
abbrev transferSel : ByteArray := ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩
abbrev allowanceSel : ByteArray := ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩

theorem erc20Dispatch_eq (cd : ByteArray) :
    dispatchMsg erc20Contract cd =
      if transferSel == cd.extract 0 4 then some transferTransition
      else if approveSel == cd.extract 0 4 then some approveTransition
      else if transferFromSel == cd.extract 0 4 then some transferFromTransition
      else if balanceOfSel == cd.extract 0 4 then some balanceOfTransition
      else if allowanceSel == cd.extract 0 4 then some allowanceTransition
      else if totalSupplySel == cd.extract 0 4 then some totalSupplyTransition
      else none := by
  rw [dispatchMsg_eq_dispatchList erc20Contract cd rfl rfl]
  simp only [erc20Contract, dispatchList_cons, dispatchList_nil, selectorOf,
    erc20TransferSelectorBytes, erc20ApproveSelectorBytes, erc20TransferFromSelectorBytes,
    erc20BalanceOfSelectorBytes, erc20AllowanceSelectorBytes, erc20TotalSupplySelectorBytes]

theorem erc20Dispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg erc20Contract cd = none := by
  have hf : ∀ sel : ByteArray, sel.size = 4 → (sel == cd.extract 0 4) = false := by
    intro sel hs
    apply Bool.eq_false_iff.mpr
    intro hc
    have := byteArray_size_eq_of_beq hc
    rw [hs, ByteArray.size_extract] at this
    omega
  rw [erc20Dispatch_eq, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl, hf _ rfl]
  rfl

theorem erc20Dispatch_none_nomatch {cd : ByteArray}
    (h0 : (transferSel == cd.extract 0 4) = false) (h1 : (approveSel == cd.extract 0 4) = false)
    (h2 : (transferFromSel == cd.extract 0 4) = false)
    (h3 : (balanceOfSel == cd.extract 0 4) = false)
    (h4 : (allowanceSel == cd.extract 0 4) = false)
    (h5 : (totalSupplySel == cd.extract 0 4) = false) :
    dispatchMsg erc20Contract cd = none := by
  rw [erc20Dispatch_eq, h0, h1, h2, h3, h4, h5]; rfl

/-- Every transition opens with the non-payable guard. -/
theorem erc20BodyReverts_nonPayable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (t : TransitionDecl) (ht : t ∈ erc20Contract.transitions)
    (evm : Evm fork Meter) (locals : Store) (hwv : evm.message.value ≠ 0) :
    ExecTransitionBody fork erc20Config erc20Contract evm locals t.body .reverted imms := by
  simp only [erc20Contract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact bodyReverts_nonPayable hwv

/-- The entry of a matched function: the arm's jump target, the selector word on the stack. -/
abbrev AtEntry (fork : Fork) (msg : Message fork) (state : TransactionState) (substate : Substate)
    (g pc : Nat) : Prop :=
  ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) pc
    [solcSelectorWord msg] solcFreePtrMem .empty state C

section Dispatcher

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue ≠ 0`: the guard reverts. -/
theorem erc20CallvalueRevert (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  erc20_block_12 hF (by rd_ov)
    (erc20_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: past the guard, at the size check (pc 15). -/
theorem erc20Guard (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 15 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, erc20_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState hcode hg)⟩

/-- Call data shorter than a selector: the size check reverts. -/
theorem erc20ShortRevert (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := erc20Guard hF (state := state) (substate := substate) hcode hg hwv
  erc20_block_96 hF (by rd_ov) (erc20_block_15_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

/-- A selector: past the size check, at the first arm (pc 25). -/
theorem erc20AtSelector (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork erc20Bytecode msg g (startFrame msg state substate g) 25 [] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := erc20Guard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, erc20_block_15_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

theorem erc20ReachApprove (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg approveSel) :
    AtEntry fork msg state substate g 100 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, erc20_block_25_taken hF (by rd_ov)
    (by show equal _ (solcSelectorWord msg) ≠ 0; rw [hw]; decide) h⟩

theorem erc20ReachTotalSupply (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg totalSupplySel) :
    AtEntry fork msg state substate g 148 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, erc20_block_41_taken hF (by rd_ov) (by rw [hw]; decide)
    (erc20_block_25_fallthrough hF (by rd_ov)
    (by show equal _ (solcSelectorWord msg) = 0; rw [hw]; decide) h)⟩

theorem erc20ReachTransferFrom (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg transferFromSel) :
    AtEntry fork msg state substate g 178 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, erc20_block_52_taken hF (by rd_ov) (by rw [hw]; decide)
    (erc20_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (erc20_block_25_fallthrough hF (by rd_ov)
    (by show equal _ (solcSelectorWord msg) = 0; rw [hw]; decide) h))⟩

theorem erc20ReachBalanceOf (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg balanceOfSel) :
    AtEntry fork msg state substate g 226 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, erc20_block_63_taken hF (by rd_ov) (by rw [hw]; decide)
    (erc20_block_52_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (erc20_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (erc20_block_25_fallthrough hF (by rd_ov)
    (by show equal _ (solcSelectorWord msg) = 0; rw [hw]; decide) h)))⟩

theorem erc20ReachTransfer (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg transferSel) :
    AtEntry fork msg state substate g 274 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, erc20_block_74_taken hF (by rd_ov) (by rw [hw]; decide)
    (erc20_block_63_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (erc20_block_52_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (erc20_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide)
          (erc20_block_25_fallthrough hF (by rd_ov)
    (by show equal _ (solcSelectorWord msg) = 0; rw [hw]; decide) h))))⟩

theorem erc20ReachAllowance (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg allowanceSel) :
    AtEntry fork msg state substate g 322 := by
  have hsz := selIs_size rfl hsel
  have hw := selWord_of_match hsz rfl hsel
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact ⟨_, erc20_block_85_taken hF (by rd_ov) (by rw [hw]; decide)
    (erc20_block_74_fallthrough hF (by rd_ov) (by rw [hw]; decide)
      (erc20_block_63_fallthrough hF (by rd_ov) (by rw [hw]; decide)
        (erc20_block_52_fallthrough hF (by rd_ov) (by rw [hw]; decide)
          (erc20_block_41_fallthrough hF (by rd_ov) (by rw [hw]; decide)
            (erc20_block_25_fallthrough hF (by rd_ov)
    (by show equal _ (solcSelectorWord msg) = 0; rw [hw]; decide) h)))))⟩

/-- No selector matches: every arm misses and the fallthrough reverts. -/
theorem erc20NoMatchRevert (hcode : msg.code = erc20Bytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (transferSel == msg.data.extract 0 4) = false)
    (h1 : (approveSel == msg.data.extract 0 4) = false)
    (h2 : (transferFromSel == msg.data.extract 0 4) = false)
    (h3 : (balanceOfSel == msg.data.extract 0 4) = false)
    (h4 : (allowanceSel == msg.data.extract 0 4) = false)
    (h5 : (totalSupplySel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := erc20AtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  exact erc20_block_96 hF (by rd_ov)
    (erc20_block_85_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h4)
      (erc20_block_74_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h0)
        (erc20_block_63_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h3)
          (erc20_block_52_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h2)
            (erc20_block_41_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h5)
              (erc20_block_25_fallthrough hF (by rd_ov) (equal_selWord_of_miss hsz rfl h1) h))))))

end Dispatcher

end ERC20
