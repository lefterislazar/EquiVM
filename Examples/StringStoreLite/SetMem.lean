import Examples.StringStoreLite.SetDecode
import Reasoning.HeapMemory

/-!
# StringStoreLite — `set(string)`: the memory the storage write reads

After the argument copy (pc 175) memory holds the free pointer at `0x40`, the string's length at
`0x80`, and its bytes from `0xa0` followed by a zero word.  `SMem` records exactly that; the
storage write only reads it (and overwrites the scratch word at `0`, for its `KECCAK256`s).  The
copied bytes are the Stele decoder's value (`setPay_eq`).
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds holds_memoryWrite size_bufferRead)
open EthLib.Execution.State (TransactionState)

/-- The bytes CALLDATACOPY copies. -/
abbrev setPay (cd : ByteArray) : ByteArray :=
  ⟨(bufferRead cd (setPtr cd).toNat (setLen cd).toNat).toArray⟩

/-- The argument-copy memory, over any length `L` and payload. -/
def padMem (L : U256) (pay : ByteArray) : ByteArray :=
  writeWord (memoryWrite (grow (solcBytesReturnLengthMem L) [((32 : U256) + 128, L)])
    ((32 : U256) + 128).toNat pay) (((32 : U256) + 128) + L) 0

theorem setMem_eq (cd : ByteArray) : setMem cd = padMem (setLen cd) (setPay cd) := rfl

/-- What the storage write needs of memory. -/
structure SMem (mem : ByteArray) (L : U256) (pay : ByteArray) : Prop where
  mod : mem.size % 32 = 0
  fp : Holds mem 64 (wordBytes (solcBytesReturnFreePtr L))
  len : Holds mem 128 (wordBytes L)
  pay : Holds mem 160 (pay ++ wordBytes 0)

theorem SMem.write0 {mem : ByteArray} {L : U256} {pay : ByteArray} (h : SMem mem L pay) (w : U256) :
    SMem (writeWord mem 0 w) L pay :=
  ⟨size_writeWord_mod h.mod 0 w, h.fp.writeWord h.mod w (by simp),
    h.len.writeWord h.mod w (by simp), h.pay.writeWord h.mod w (by simp)⟩

theorem wordBytes_zero_eq : wordBytes 0 = ByteArray.mk (Array.replicate 32 0) := by decide

theorem padMem_smem {L : U256} {pay : ByteArray} (hsize : pay.size = L.toNat)
    (hL : L.toNat ≤ ABI.solcMaxU64) : SMem (padMem L pay) L pay := by
  unfold ABI.solcMaxU64 at hL
  have h160 : ((32 : U256) + 128).toNat = 160 := rfl
  have hadd : (((32 : U256) + 128) + L).toNat = 160 + L.toNat := by
    rw [BitVec.toNat_add, h160, Nat.mod_eq_of_lt (by omega)]
  have hmod0 := solcBytesReturnLengthMem_mod L
  have hsz0 := solcBytesReturnLengthMem_size L
  by_cases hL0 : L = 0
  · subst hL0
    have hp : pay.size = 0 := by rw [hsize]; rfl
    have hW : memoryWrite (grow (solcBytesReturnLengthMem 0) [((32 : U256) + 128, 0)])
        ((32 : U256) + 128).toNat pay = solcBytesReturnLengthMem 0 := by
      rw [grow_zero]; simp [memoryWrite, hp]
    have hpe : pay = ByteArray.empty := by
      cases pay with
      | mk d =>
        have : d = #[] := Array.eq_empty_of_size_eq_zero hp
        subst this; rfl
    unfold padMem
    rw [hW]
    refine ⟨size_writeWord_mod hmod0 _ _,
      (solcBytesReturnLengthMem_holds64 0).writeWord hmod0 _ (by rw [hadd]; simp),
      (solcBytesReturnLengthMem_holds128 0).writeWord hmod0 _ (by rw [hadd]; simp), ?_⟩
    rw [hpe, ByteArray.empty_append]
    have := holds_writeWord hmod0 (((32 : U256) + 128) + 0) 0
    rwa [hadd] at this
  · have hG := le_size_grow (a := (32 : U256) + 128) hmod0 hL0
    rw [h160] at hG
    have hGmod := size_grow_mod hmod0 [((32 : U256) + 128, L)]
    have hfit : 160 + pay.size ≤ (grow (solcBytesReturnLengthMem L) [((32 : U256) + 128, L)]).size := by
      rw [hsize]; exact hG
    have hWsize := size_memoryWrite (start := 160) (value := pay) hfit
    have hWmod : (memoryWrite (grow (solcBytesReturnLengthMem L) [((32 : U256) + 128, L)]) 160
        pay).size % 32 = 0 := by rw [hWsize]; exact hGmod
    have hW64 := ((solcBytesReturnLengthMem_holds64 L).grow [((32 : U256) + 128, L)]).memoryWrite_of_disjoint
      hfit (by simp [size_wordBytes])
    have hW128 := ((solcBytesReturnLengthMem_holds128 L).grow [((32 : U256) + 128, L)]).memoryWrite_of_disjoint
      hfit (by simp [size_wordBytes])
    have hWpay := holds_memoryWrite hfit
    unfold padMem
    rw [h160]
    refine ⟨size_writeWord_mod hWmod _ _,
      hW64.writeWord hWmod _ (by rw [hadd]; simp; omega),
      hW128.writeWord hWmod _ (by rw [hadd]; simp), ?_⟩
    refine (hWpay.writeWord hWmod _ (by rw [hadd, hsize]; omega)).append ?_
    have := holds_writeWord hWmod (((32 : U256) + 128) + L) 0
    rwa [hadd, ← hsize] at this

theorem setMem_smem (cd : ByteArray) (hL : (setLen cd).toNat ≤ ABI.solcMaxU64) :
    SMem (setMem cd) (setLen cd) (setPay cd) :=
  padMem_smem (size_bufferRead _ _ _) hL

/-- A word of the payload (zero-padded) at `0xa0 + 32 j`. -/
theorem SMem.word {mem : ByteArray} {L : U256} {pay : ByteArray} (h : SMem mem L pay) {j : Nat}
    (hj : 32 * j ≤ pay.size) :
    Holds mem (160 + 32 * j) (wordBytes (loadWord pay (32 * j) 32)) := by
  have := EthLib.Execution.Evm.Logic.Holds.wordAt h.pay (off := 32 * j) (by rw [ByteArray.size_append, size_wordBytes]; omega)
  rwa [wordBytes_zero_eq, loadWord_append_zeros] at this

/-- The copied bytes are the Stele decoder's value. -/
theorem setPay_eq {cd : ByteArray}
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hpayload : (setPayload cd).length = (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    setPay cd = setDecodedValueBytes cd := by
  have hle := calldataPayloadStartLen_le_of_payload cd hlenWord hpayload
  have hp : (setPtr cd).toNat = 4 + (calldataWord cd 4).toNat + 32 :=
    calldataPayloadStart_toNat cd hoffMax
  have hl : setLen cd = calldataWord cd (4 + (calldataWord cd 4).toNat) :=
    calldataLengthWord_eq_abi cd hoffMax
  have hcd : (⟨cd.toList.toArray⟩ : ByteArray) = cd := by
    apply ByteArray.ext; simp [byteArray_toList_eq]
  have hb : bufferRead cd (4 + (calldataWord cd 4).toNat + 32)
      (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat = setPayload cd := by
    have := bufferRead_of_le (bytes := cd.toList) (start := 4 + (calldataWord cd 4).toNat + 32)
      (size := (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)
      (by rw [length_toList]; omega)
    rw [hcd] at this
    rw [this, setPayload, List.drop_drop]
    congr 2
  show (⟨(bufferRead cd (setPtr cd).toNat (setLen cd).toNat).toArray⟩ : ByteArray) =
    ⟨(setPayload cd).toArray⟩
  rw [hp, hl, hb]

end StringStoreLite
