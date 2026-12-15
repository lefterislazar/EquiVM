import Reasoning.StorageLoops
import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Reasoning.EVMWord
import Reasoning.Stepping
import Reasoning.Reach
import Examples.StringStoreLite.ClearCurrentLong

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open stringStoreLiteBlocks

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace StringStoreLite

/-- The `set` return path from pc 261: `mload(128)` reads the stored length, which is ABI-encoded
    at the free pointer and returned. -/
theorem stringStoreLiteX_setReturnFrom261 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ' : AccountMap} {k C : ℕ}
    {len payloadStart freePtr sel : UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 ⟨261⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, sel] mem aw rdata σ' k C)
    (h128 : memLoad ⟨128⟩ mem = len)
    (h64 : memLoad (UInt256.ofNat 64) mem = freePtr)
    (hfinal : memLoad (UInt256.ofNat 64)
      (len.toByteArray.write 0 mem (freePtr + ⟨0⟩).toNat 32) = freePtr) :
    RDret fork stringStoreLiteBytecode g s0 σ'
      ((len.toByteArray.write 0 mem (freePtr + ⟨0⟩).toNat 32).readWithPadding freePtr.toNat
        (UInt256.sub (freePtr + ⟨32⟩) freePtr).toNat) := by
  have r1 := stringStoreLite_block_261 (by rd_stack) (by jump_dest) h
  simp only [rd_block] at r1
  rw [h128] at r1
  have r2 := stringStoreLite_block_93 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [h64] at r2
  have r3 := stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_729 (by rd_stack) <| stringStoreLite_block_744 (by rd_stack) r2
  have r4 := stringStoreLite_block_106 (by rd_stack) <|
    stringStoreLite_block_763 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_738 (by rd_stack) (by jump_dest) r3
  simp only [rd_block] at r4
  rw [hfinal] at r4
  exact r4

theorem clearCurrentHashAw6 :
    clearCurrentHashAw (UInt256.ofNat 6) = UInt256.ofNat 6 := by
  decide

theorem clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size :
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem).size = 192 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_eq (UInt256.toByteArray ⟨0⟩) currentLengthZeroReturnMem 0
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroReturnMem_size]; decide)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size,
    currentLengthZeroReturnMem_size]
  omega

theorem clearCurrentBaseMemFrom_currentLengthZeroReturnMem_read64 :
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem).readWithPadding 64 32 =
      UInt256.toByteArray ⟨160⟩ := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) currentLengthZeroReturnMem 0 64
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroReturnMem_size]; decide)
    (by decide)
    (by rw [currentLengthZeroReturnMem_size]; decide)]
  exact currentLengthZeroReturnMem_read64

theorem clearCurrentBaseMemFrom_currentLengthZeroReturnMem_read128 :
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem).readWithPadding 128 32 =
      UInt256.toByteArray ⟨0⟩ := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) currentLengthZeroReturnMem 0 128
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroReturnMem_size]; decide)
    (by decide)
    (by rw [currentLengthZeroReturnMem_size]; decide)]
  exact currentLengthZeroReturnMem_read128

theorem clearCurrentBaseMemFrom_size_of_ge32 (mem : ByteArray) (hmem : 32 ≤ mem.size) :
    (clearCurrentBaseMemFrom mem).size = mem.size := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_eq (UInt256.toByteArray ⟨0⟩) mem 0
    (by rw [toByteArray_size])
    (by omega)]
  have htail : (mem.extract (0 + 32) mem.size).size = mem.size - 32 := by
    rw [ByteArray.size_extract]
    omega
  have hzeroExtract : ((⟨0⟩ : UInt256).toByteArray.extract 0 32).size = 32 := by
    rw [ByteArray.size_extract, toByteArray_size]
    omega
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    htail, hzeroExtract]
  omega

theorem clearCurrentBaseMemFrom_idem {mem : ByteArray} (hmem : 32 ≤ mem.size) :
    clearCurrentBaseMemFrom (clearCurrentBaseMemFrom mem) =
      clearCurrentBaseMemFrom mem := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_eq (UInt256.toByteArray ⟨0⟩)
    (clearCurrentBaseMemFrom mem) 0 (by rw [toByteArray_size])]
  · rw [clearCurrentBaseMemFrom]
    rw [write32_eq (UInt256.toByteArray ⟨0⟩) mem 0
      (by rw [toByteArray_size]) (by omega)]
    have hprefixEmpty : mem.extract 0 0 = ByteArray.empty := by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_empty_of_le (by omega)
    rw [hprefixEmpty, empty_append]
    have hleftEmpty :
        (((UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 ++
            mem.extract (0 + 32) mem.size).extract 0 0) = ByteArray.empty := by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_empty_of_le (by omega)
    rw [hleftEmpty, empty_append]
    have htail :
        (((UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 ++
            mem.extract (0 + 32) mem.size).extract (0 + 32)
          (((UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 ++
            mem.extract (0 + 32) mem.size).size)) =
          mem.extract (0 + 32) mem.size := by
      have hright := extract_append_right_window
        ((UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32)
        (mem.extract (0 + 32) mem.size) 32
        (((UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 ++
          mem.extract (0 + 32) mem.size).size)
        (by rw [ByteArray.size_extract, toByteArray_size]; omega)
      rw [hright, extract_extract_BA]
      simp [hmem]
    rw [htail]
  · rw [clearCurrentBaseMemFrom_size_of_ge32 mem hmem]
    omega

theorem clearCurrentBaseMemFrom_setPaddedMem_read160_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding 160 32 =
      (setPaddedMem cd len payloadStart).readWithPadding 160 32 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart) 0 160
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega)
    (by decide)
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega)]

theorem clearCurrentBaseMemFrom_setPaddedMem_read160_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding 160 32 =
      (setPaddedMem cd len payloadStart).readWithPadding 160 32 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart) 0 160
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)
    (by decide)
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)]

theorem clearCurrentBaseMemFrom_setPaddedMem_read128_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding 128 32 =
      (setPaddedMem cd len payloadStart).readWithPadding 128 32 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart) 0 128
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega)
    (by decide)
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega)]

theorem clearCurrentBaseMemFrom_setPaddedMem_read128_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding 128 32 =
      (setPaddedMem cd len payloadStart).readWithPadding 128 32 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart) 0 128
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)
    (by decide)
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)]

theorem clearCurrentBaseMemFrom_setPaddedMem_read64_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding 64 32 =
      (setPaddedMem cd len payloadStart).readWithPadding 64 32 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart) 0 64
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega)
    (by decide)
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega)]

theorem clearCurrentBaseMemFrom_setPaddedMem_read64_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding 64 32 =
      (setPaddedMem cd len payloadStart).readWithPadding 64 32 := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart) 0 64
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)
    (by decide)
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)]

theorem setCalldataMem_read_payload_word
    (cd : ByteArray) (len payloadStart : UInt256) (i : Nat)
    (hnz : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hi : i < len.toNat / 32) :
    (setCalldataMem cd len payloadStart).readWithPadding (160 + 32 * i) 32 =
      (cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).extract
        (32 * i) (32 * i + 32) := by
  exact solcBytesSetCalldataMem_read_payload_word cd len payloadStart i hnz hsrc hi

theorem setPaddedMem_read_payload_word
    (cd : ByteArray) (len payloadStart : UInt256) (i : Nat)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hi : i < len.toNat / 32) :
    (setPaddedMem cd len payloadStart).readWithPadding (160 + 32 * i) 32 =
      (cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).extract
        (32 * i) (32 * i + 32) := by
  exact solcBytesSetPaddedMem_read_payload_word cd len payloadStart i hnz hlenMax hsrc hi

theorem clearCurrentBaseMemFrom_setPaddedMem_read_payload_word
    (cd : ByteArray) (len payloadStart : UInt256) (i : Nat)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hi : i < len.toNat / 32) :
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
        (160 + 32 * i) 32 =
      (cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).extract
        (32 * i) (32 * i + 32) := by
  rw [clearCurrentBaseMemFrom]
  rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart)
    0 (160 + 32 * i)
    (by rw [toByteArray_size])
    (by
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)
    (by omega)
    (by
      have hfull : 32 * i + 32 ≤ len.toNat := by
        have hlt : i + 1 ≤ len.toNat / 32 := Nat.succ_le_of_lt hi
        have hmul : 32 * (i + 1) ≤ 32 * (len.toNat / 32) :=
          Nat.mul_le_mul_left 32 hlt
        have hle : 32 * (len.toNat / 32) ≤ len.toNat := by
          simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
        nlinarith
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [hsize]
      omega)]
  exact setPaddedMem_read_payload_word cd len payloadStart i hnz hlenMax hsrc hi

theorem clearCurrentBaseMemFrom_setPaddedMem_mload128_short_nonzero_payloadAw
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨128⟩ : UInt256).toNat ≥
          (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
            (⟨128⟩ : UInt256).toNat 32))) = len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256)) (v := len)
    (by
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
      rw [clearCurrentBaseMemFrom_size_of_ge32]
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega)
    (by
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
      rw [clearCurrentBaseMemFrom_setPaddedMem_read128_short_nonzero
        cd len payloadStart hnz hshort hsrc]
      exact setPaddedMem_read128 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort))

theorem clearCurrentBaseMemFrom_setPaddedMem_mload64_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = currentLengthFreePtr len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := currentLengthFreePtr len)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      rw [clearCurrentBaseMemFrom_size_of_ge32]
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      rw [clearCurrentBaseMemFrom_setPaddedMem_read64_short_nonzero
        cd len payloadStart hnz hshort hsrc]
      exact setPaddedMem_read64 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort))

theorem clearCurrentBaseMemFrom_setPaddedMem_mload128_nonzero_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨128⟩ : UInt256).toNat ≥
          (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size then
        ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
            (⟨128⟩ : UInt256).toNat 32))) = len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256))
    (v := len)
    (by
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
      rw [clearCurrentBaseMemFrom_size_of_ge32]
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
        rw [hsize]
        omega
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
        rw [hsize]
        omega)
    (by
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
      rw [clearCurrentBaseMemFrom_setPaddedMem_read128_u64
        cd len payloadStart hnz hlenMax hsrc]
      exact setPaddedMem_read128 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax))

theorem clearCurrentBaseMemFrom_setPaddedMem_mload64_nonzero_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size then
        ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = currentLengthFreePtr len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := currentLengthFreePtr len)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      rw [clearCurrentBaseMemFrom_size_of_ge32]
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
        rw [hsize]
        omega
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
        rw [hsize]
        omega)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      rw [clearCurrentBaseMemFrom_setPaddedMem_read64_u64
        cd len payloadStart hnz hlenMax hsrc]
      exact setPaddedMem_read64 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax))

theorem currentLengthFreePtr_le_setPaddedMem_size_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (currentLengthFreePtr len).toNat ≤ (setPaddedMem cd len payloadStart).size := by
  have hlenLt : len.toNat < 2 ^ 255 := by
    have hmax : ABI.solcMaxU64 < 2 ^ 255 := by
      norm_num [ABI.solcMaxU64]
    omega
  have hpos : 0 < len.toNat := Nat.pos_of_ne_zero hnz
  rw [setPaddedMem_size cd len payloadStart hnz hsrc (solcBytesSetDataEnd_toNat_of_u64 hlenMax)]
  rw [currentLengthFreePtr_toNat_of_len_lt_sign_pos hlenLt hpos]
  have hdiv : 32 * ((len.toNat - 1) / 32) ≤ len.toNat - 1 := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (len.toNat - 1) 32
  omega

theorem currentLengthFreePtr_le_clearCurrentBaseMemFrom_setPaddedMem_size_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (currentLengthFreePtr len).toNat ≤
      (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size := by
  rw [clearCurrentBaseMemFrom_size_of_ge32]
  · exact currentLengthFreePtr_le_setPaddedMem_size_u64 cd len payloadStart hnz hlenMax hsrc
  · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
    rw [hsize]
    omega

theorem stringStoreLiteX_setLongReturnFromWriteAfterClearBase
    {σ A I} {g : Sat256} {len payloadStart : UInt256} {σ' : AccountMap}
    (hnz : len.toNat ≠ 0)
    (hlong : ¬ len.toNat < 32)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨261⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (clearCurrentHashAw (setHelperEntryAw len))
      ByteArray.empty σ' k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ'
      (UInt256.toByteArray len) := by
  obtain ⟨_, _, rd261⟩ := hreach
  have hentryGe5 : 5 ≤ (setHelperEntryAw len).toNat :=
    setHelperEntryAw_ge5_of_u64 (len := len) hlenMax
  have hentryGe1 : 1 ≤ (setHelperEntryAw len).toNat := by omega
  have hawEq : clearCurrentHashAw (setHelperEntryAw len) = setHelperEntryAw len :=
    clearCurrentHashAw_eq_self_of_ge1 hentryGe1
  have hentryGe3 : 3 ≤ (setHelperEntryAw len).toNat := by omega
  have hlenLt : len.toNat < 2 ^ 255 := by
    have hmax : ABI.solcMaxU64 < 2 ^ 255 := by
      norm_num [ABI.solcMaxU64]
    omega
  have hgt31 : UInt256.lt ⟨31⟩ len ≠ ⟨0⟩ := by
    have hgtNat : 31 < len.toNat := by omega
    rw [ult_one (by simpa [show (⟨31⟩ : UInt256).toNat = 31 from by decide] using hgtNat)]
    decide
  have hfreeGe96 : 96 ≤ (currentLengthFreePtr len).toNat :=
    currentLengthFreePtr_ge96_of_long (len := len) hlenLt hgt31
  have hfreeLeMem :
      (currentLengthFreePtr len).toNat ≤
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size :=
    currentLengthFreePtr_le_clearCurrentBaseMemFrom_setPaddedMem_size_u64
      I.calldata len payloadStart hnz hlenMax hsrc
  let returnMem := len.toByteArray.write 0
    (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
    (currentLengthFreePtr len + ⟨0⟩).toNat 32
  have hreturnRead64 :
      returnMem.readWithPadding 64 32 = UInt256.toByteArray (currentLengthFreePtr len) := by
    simpa [returnMem] using
      wordReturnWrite_preserves_read64_zero
        (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
        (len := len) (freePtr := currentLengthFreePtr len) hfreeGe96 hfreeLeMem
        (by
          rw [clearCurrentBaseMemFrom_setPaddedMem_read64_u64
            I.calldata len payloadStart hnz hlenMax hsrc]
          exact setPaddedMem_read64 I.calldata len payloadStart hnz hsrc
            (solcBytesSetDataEnd_toNat_of_u64 hlenMax))
  have hreturnSize64 : 64 < returnMem.size := by
    have hge := writeWord_size_gt64_of_mem
      (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (off := (currentLengthFreePtr len + ⟨0⟩).toNat) (word := len)
      (by
        rw [clearCurrentBaseMemFrom_size_of_ge32]
        · have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
            (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
          rw [hsize]
          omega
        · have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
            (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
          rw [hsize]
          omega)
      (by simpa [setAddZero_toNat] using hfreeLeMem)
    simpa [returnMem] using hge
  have hfinalFreePtr :
      (if (⟨64⟩ : UInt256).toNat ≥ returnMem.size then ⟨0⟩
        else UInt256.ofNat
          (fromByteArrayBigEndian
            (returnMem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        currentLengthFreePtr len := by
    exact mloadWordValue_of_readWithPadding
      (mem := returnMem) (off := (⟨64⟩ : UInt256))
      (v := currentLengthFreePtr len)
      (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using hreturnSize64)
      (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using hreturnRead64)
  have hretLen : (UInt256.sub (currentLengthFreePtr len + ⟨32⟩)
      (currentLengthFreePtr len)).toNat = 32 :=
    currentLengthFreePtr_retLen_of_len_lt_sign_pos (len := len) hlenLt
      (Nat.pos_of_ne_zero hnz)
  have hretBytes :
      returnMem.readWithPadding (currentLengthFreePtr len).toNat
        (UInt256.sub (currentLengthFreePtr len + ⟨32⟩) (currentLengthFreePtr len)).toNat =
        UInt256.toByteArray len := by
    simpa [returnMem] using
      wordReturnWrite_retBytes
        (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
        (len := len) (freePtr := currentLengthFreePtr len) hfreeLeMem hretLen
  rw [← hretBytes]
  exact stringStoreLiteX_setReturnFrom261 rd261
    (clearCurrentBaseMemFrom_setPaddedMem_mload128_nonzero_u64
      I.calldata len payloadStart hnz hlenMax hsrc)
    (clearCurrentBaseMemFrom_setPaddedMem_mload64_nonzero_u64
      I.calldata len payloadStart hnz hlenMax hsrc)
    hfinalFreePtr

def setShortReturnMemAfterClearBase
    (cd : ByteArray) (len payloadStart : UInt256) : ByteArray :=
  len.toByteArray.write 0
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)) 192 32

theorem setShortReturnMemAfterClearBase_mload64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨64⟩ : UInt256).toNat ≥
          (setShortReturnMemAfterClearBase cd len payloadStart).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((setShortReturnMemAfterClearBase cd len payloadStart).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = currentLengthFreePtr len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := currentLengthFreePtr len)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide,
        setShortReturnMemAfterClearBase]
      exact writeWord_size_gt64_of_mem
        (mem := clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart))
        (off := 192) (word := len)
        (by
          rw [clearCurrentBaseMemFrom_size_of_ge32]
          · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
              (solcBytesSetDataEnd_toNat_of_short hshort)
            rw [hsize]
            omega
          · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
              (solcBytesSetDataEnd_toNat_of_short hshort)
            rw [hsize]
            omega)
        (by
          rw [clearCurrentBaseMemFrom_size_of_ge32]
          · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
              (solcBytesSetDataEnd_toNat_of_short hshort)
            rw [hsize]
            omega
          · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
              (solcBytesSetDataEnd_toNat_of_short hshort)
            rw [hsize]
            omega))
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      rw [setShortReturnMemAfterClearBase]
      rw [write32_read_below (UInt256.toByteArray len)
        (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)) 192 64
        (by rw [toByteArray_size])
        (by
          rw [clearCurrentBaseMemFrom_size_of_ge32]
          · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
              (solcBytesSetDataEnd_toNat_of_short hshort)
            rw [hsize]
            omega
          · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
              (solcBytesSetDataEnd_toNat_of_short hshort)
            rw [hsize]
            omega)
        (by decide)]
      rw [clearCurrentBaseMemFrom_setPaddedMem_read64_short_nonzero
        cd len payloadStart hnz hshort hsrc]
      exact setPaddedMem_read64 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort))

theorem setShortReturnMemAfterClearBase_read192
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setShortReturnMemAfterClearBase cd len payloadStart).readWithPadding 192 32 =
      UInt256.toByteArray len := by
  rw [setShortReturnMemAfterClearBase]
  rw [write32_read_back (UInt256.toByteArray len)
    (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)) 192
    (by rw [toByteArray_size])
    (by
      rw [clearCurrentBaseMemFrom_size_of_ge32]
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega
      · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega)]
  rw [toByteArray_extract_all]

theorem clearCurrentBaseMemFrom_currentLengthZeroReturnMem_mload64 :
    (if (⟨64⟩ : UInt256).toNat ≥ (clearCurrentBaseMemFrom currentLengthZeroReturnMem).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((clearCurrentBaseMemFrom currentLengthZeroReturnMem).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = ⟨160⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256)) (v := (⟨160⟩ : UInt256))
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide,
        clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size]
      decide)
    (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
      clearCurrentBaseMemFrom_currentLengthZeroReturnMem_read64)

theorem clearCurrentBaseMemFrom_currentLengthZeroReturnMem_mload128 :
    (if (⟨128⟩ : UInt256).toNat ≥ (clearCurrentBaseMemFrom currentLengthZeroReturnMem).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((clearCurrentBaseMemFrom currentLengthZeroReturnMem).readWithPadding
            (⟨128⟩ : UInt256).toNat 32))) = ⟨0⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256)) (v := (⟨0⟩ : UInt256))
    (by
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide,
        clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size]
      decide)
    (by simpa [show (⟨128⟩ : UInt256).toNat = 128 from by decide] using
      clearCurrentBaseMemFrom_currentLengthZeroReturnMem_read128)

def setEmptyReturnMemLong : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem) 160 32

theorem setEmptyReturnMemLong_size : setEmptyReturnMemLong.size = 192 := by
  rw [setEmptyReturnMemLong]
  rw [write32_eq (UInt256.toByteArray ⟨0⟩)
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem) 160
    (by rw [toByteArray_size])
    (by rw [clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size]; decide)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size,
    clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size]
  omega

theorem setEmptyReturnMemLong_read64 :
    setEmptyReturnMemLong.readWithPadding 64 32 = UInt256.toByteArray ⟨160⟩ := by
  rw [setEmptyReturnMemLong]
  rw [write32_read_below (UInt256.toByteArray ⟨0⟩)
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem) 160 64
    (by rw [toByteArray_size])
    (by rw [clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size]; decide)
    (by decide)]
  exact clearCurrentBaseMemFrom_currentLengthZeroReturnMem_read64

theorem setEmptyReturnMemLong_read160 :
    setEmptyReturnMemLong.readWithPadding 160 32 = UInt256.toByteArray ⟨0⟩ := by
  rw [setEmptyReturnMemLong]
  rw [write32_read_back (UInt256.toByteArray ⟨0⟩)
    (clearCurrentBaseMemFrom currentLengthZeroReturnMem) 160
    (by rw [toByteArray_size])
    (by rw [clearCurrentBaseMemFrom_currentLengthZeroReturnMem_size]; decide)]
  rw [toByteArray_extract_all]

theorem setEmptyReturnMemLong_mload64 :
    (if (⟨64⟩ : UInt256).toNat ≥ setEmptyReturnMemLong.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          (setEmptyReturnMemLong.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = ⟨160⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256)) (v := (⟨160⟩ : UInt256))
    (by rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, setEmptyReturnMemLong_size]; decide)
    (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
      setEmptyReturnMemLong_read64)

/-- Static mode at pc 1123 (`JUMPDEST; DUP3; SSTORE` in the packed-byte store helper): the
    `SSTORE` halts. -/
theorem stringStoreLiteX_static1123 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 : UInt256} {R : List UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1123) (x0 :: x1 :: x2 :: R)
      mem aw rdata σ k C)
    (hpf : ee.perm = false) (hov : R.length + 4 ≤ 1024) :
    RDstatic fork stringStoreLiteBytecode g s0 := by
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1123) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  exact RD.sstoreStatic r2 hpf (d1.next 1 rfl).head (by evm_ov)

theorem stringStoreLiteX_setClearDataWordsLoopDone {σinit A I} {g : Sat256}
    {τ : AccountMap} {idx base count ret : UInt256} {rest : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1164⟩
      (idx :: base :: count :: ret :: rest) mem aw rdata τ k C)
    (hdone : UInt256.lt idx count = ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ret rest mem aw rdata τ k C := by
  obtain ⟨_, _, r⟩ := hreach
  exact ⟨_, _, stringStoreLite_block_1195 (by rd_stack) hret <|
    stringStoreLite_block_1164_taken (by rd_stack) (by rw [hdone]; decide) r⟩

theorem stringStoreLiteX_setClearDataWordsLoopReachStoreHelper {σinit A I}
    {g : Sat256} {τ : AccountMap} {idx base count ret : UInt256}
    {rest : List UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1164⟩
      (idx :: base :: count :: ret :: rest) mem aw rdata τ k C)
    (hcontinue : UInt256.isZero (UInt256.lt idx count) = ⟨0⟩)
    (hov : rest.length + 8 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1138⟩
      ((base + idx) :: ⟨0⟩ :: ⟨1184⟩ :: idx :: base :: count :: ret :: rest)
      mem aw rdata τ k C := by
  obtain ⟨_, _, r⟩ := hreach
  exact ⟨_, _, stringStoreLite_block_1173 (by rd_stack) <|
    stringStoreLite_block_1164_fallthrough (by rd_stack) hcontinue r⟩

theorem stringStoreLiteX_setStoreHelperZero {σinit A I} {g : Sat256}
    {τ : AccountMap} {slot idx base count ret : UInt256} {rest : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1138⟩
      (slot :: ⟨0⟩ :: ⟨1184⟩ :: idx :: base :: count :: ret :: rest)
      mem aw rdata τ k C)
    (hov : rest.length + 64 ≤ 1024) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1184⟩
      (idx :: base :: count :: ret :: rest) mem aw rdata
      (sstoreAccountMap I.codeOwner τ slot ⟨0⟩) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_1094 (by rd_stack) <|
    stringStoreLite_block_1146 (by rd_stack) <|
    stringStoreLite_block_1131 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1138 (by rd_stack) r
  have r2 := stringStoreLite_block_1078 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1073 (by rd_stack) <|
    stringStoreLite_block_1043 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1068 (by rd_stack) <|
    stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1052 (by rd_stack) r1
  obtain ⟨_, _, r3⟩ := stringStoreLite_block_1115 (by rd_stack) <|
    stringStoreLite_block_1085 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1103 (by rd_stack) r2
  have r4 := stringStoreLite_block_1019 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_950 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1009 (by rd_stack) <|
    stringStoreLite_block_950 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_962 (by rd_stack) r3
  simp only [rd_block] at r4
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static1123 r4 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r5⟩ := stringStoreLite_block_1123 (by rd_stack) hperm (by jump_dest) r4
  have r6 := stringStoreLite_block_1157 (by rd_stack) (by jump_dest) r5
  simp only [rd_block] at r6
  have hmaxShift :
      UInt256.shiftLeft
        (UInt256.ofNat
          115792089237316195423570985008687907853269984665640564039457584007913129639935)
        (UInt256.mul ⟨0⟩ (UInt256.ofNat 8)) =
      ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935⟩ := by
    decide
  have hzeroShift : UInt256.shiftLeft ⟨0⟩ (UInt256.mul ⟨0⟩ (UInt256.ofNat 8)) = ⟨0⟩ := by
    decide
  have hnotMax :
      UInt256.lnot
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935⟩ =
      ⟨0⟩ := by
    decide
  rw [hmaxShift, hzeroShift, hnotMax] at r6
  simp only [uint256_land_zero_left, uint256_land_zero_right, uint256_lor_zero_right] at r6
  exact ⟨_, _, r6⟩

theorem stringStoreLiteX_setClearDataWordsLoopStep {σinit A I} {g : Sat256}
    {τ : AccountMap} {idx base count ret : UInt256} {rest : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1164⟩
      (idx :: base :: count :: ret :: rest) mem aw rdata τ k C)
    (hcontinue : UInt256.isZero (UInt256.lt idx count) = ⟨0⟩)
    (hov : rest.length + 64 ≤ 1024) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1164⟩
      (((⟨1⟩ : UInt256) + idx) :: base :: count :: ret :: rest) mem aw rdata
      (sstoreAccountMap I.codeOwner τ (base + idx) ⟨0⟩) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have hhelper := stringStoreLiteX_setClearDataWordsLoopReachStoreHelper
    (g := g) hreach hcontinue (by omega)
  refine permSplit_bind (stringStoreLiteX_setStoreHelperZero
    (g := g) (slot := base + idx) hhelper (by omega)) fun _ hstored => ?_
  obtain ⟨_, _, r⟩ := hstored
  have r1 := stringStoreLite_block_1184 (by rd_stack) r
  simp only [rd_block] at r1
  rw [u256_add_comm idx (UInt256.ofNat 1)] at r1
  exact ⟨_, _, r1⟩

theorem stringStoreLiteX_setClearDataWordsLoopGenerated {σinit A I}
    {g : Sat256} {τ : AccountMap} {idx base count ret : UInt256}
    {rest : List UInt256} {mem rdata : ByteArray} {aw : UInt256} {fuel : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1164⟩
      (idx :: base :: count :: ret :: rest) mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero (UInt256.lt (clearDataWordsLoopIndex idx i) count) = ⟨0⟩)
    (hdone : UInt256.lt (clearDataWordsLoopIndex idx fuel) count = ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 64 ≤ 1024) :
    (∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ret rest mem aw rdata
      (clearDataWordsForwardFrom I.codeOwner τ base idx fuel) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  induction fuel generalizing idx τ with
  | zero =>
      refine Or.inl ?_
      simpa [clearDataWordsLoopIndex, clearDataWordsForwardFrom] using
        stringStoreLiteX_setClearDataWordsLoopDone
          (σinit := σinit) (τ := τ) (idx := idx) (base := base) (count := count)
          (ret := ret) (rest := rest) (mem := mem) (aw := aw) (rdata := rdata)
          hreach hdone hret (by omega)
  | succ n ih =>
      rcases stringStoreLiteX_setClearDataWordsLoopStep
        (σinit := σinit) (τ := τ) (idx := idx) (base := base) (count := count)
        (ret := ret) (rest := rest) (mem := mem) (aw := aw) (rdata := rdata)
        hreach
        (by simpa [clearDataWordsLoopIndex] using hcontinue 0 (Nat.zero_lt_succ n))
        hov with ⟨_, hstep⟩ | hst
      swap
      · exact Or.inr hst
      have hcontinueTail : ∀ i, i < n →
          UInt256.isZero
            (UInt256.lt (clearDataWordsLoopIndex ((⟨1⟩ : UInt256) + idx) i) count) =
              ⟨0⟩ := by
        intro i hi
        simpa [clearDataWordsLoopIndex, clearDataWordsLoopIndex_succ_base] using
          hcontinue (i + 1) (Nat.succ_lt_succ hi)
      have hdoneTail :
          UInt256.lt (clearDataWordsLoopIndex ((⟨1⟩ : UInt256) + idx) n) count =
            ⟨0⟩ := by
        simpa [clearDataWordsLoopIndex, clearDataWordsLoopIndex_succ_base] using hdone
      simpa [clearDataWordsForwardFrom] using
        ih
          (idx := (⟨1⟩ : UInt256) + idx)
          (τ := sstoreAccountMap I.codeOwner τ (base + idx) ⟨0⟩)
          hstep hcontinueTail hdoneTail

theorem stringStoreLiteX_setEmptyWriteZeroFrom1405 {σinit A I}
    {g : Sat256} {τ : AccountMap} {payloadStart len : UInt256} {mem rdata : ByteArray}
    {aw : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [len, ⟨0⟩, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem aw rdata (sstoreAccountMap I.codeOwner τ ⟨0⟩ ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have r1 := stringStoreLite_block_1423_taken (by rd_stack) (by decide) <|
    stringStoreLite_block_1405_fallthrough (by rd_stack) (by decide) hreach
  simp only [rd_block] at r1
  rcases stringStoreLiteX_setWriteShortPackedFrom1436 (len := ⟨0⟩) (oldLen := len)
    (payloadWord := ⟨0⟩) r1 with ⟨hp, k', C', r⟩ | h
  · rw [show setShortPackedHeader ⟨0⟩ ⟨0⟩ = ⟨0⟩ by decide] at r
    exact Or.inl ⟨hp, k', C', r⟩
  · exact Or.inr h

theorem stringStoreLiteX_setWriteLongReachLoopFrom1405
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen : UInt256} {mem rdata : ByteArray}
    {aw : UInt256} {k C : Nat}
    (hlong : ¬ len.toNat < 32)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C) :
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨1470⟩
        [⟨0⟩, clearCurrentBaseWord, UInt256.land len (UInt256.lnot ⟨31⟩),
          UInt256.gt len ⟨31⟩, ⟨32⟩, oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩,
          ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom mem) (clearCurrentHashAw aw) rdata τ k' C' := by
  have hgt31 : UInt256.gt len ⟨31⟩ = ⟨1⟩ := by
    apply ugt_one
    have hge32 : 32 ≤ len.toNat := Nat.le_of_not_gt hlong
    simpa [show (⟨31⟩ : UInt256).toNat = 31 from by decide] using
      (by omega : 31 < len.toNat)
  have r1 := stringStoreLite_block_1468 (by rd_stack) <|
    stringStoreLite_block_917 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1454 (by rd_stack) <|
    stringStoreLite_block_1405_taken (by rd_stack) (by erw [hgt31]; decide) hreach
  simp only [rd_block] at r1
  rw [show keccakWord ⟨0⟩ (UInt256.ofNat 32)
      ((⟨0⟩ : UInt256).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) = clearCurrentBaseWord
      from clearCurrentBaseMemFrom_keccak mem] at r1
  exact ⟨_, _, r1⟩

theorem setDecodedValueBytes_full_chunk_length {I : ExecutionEnv} {len : UInt256} {i : Nat}
    (hsize : (setDecodedValueBytes I).size = len.toNat)
    (hi : i < len.toNat / 32) :
    (((setDecodedValueBytes I).toList.drop (32 * i)).take 32).length = 32 := by
  rw [List.length_take, List.length_drop]
  have hlist : (setDecodedValueBytes I).toList.length = (setDecodedValueBytes I).size := by
    rw [byteArray_toList_eq (setDecodedValueBytes I), Array.length_toList, ByteArray.size_data]
  rw [hlist, hsize]
  have hle : 32 * (i + 1) ≤ len.toNat := by
    have hsucc : i + 1 ≤ len.toNat / 32 := Nat.succ_le_of_lt hi
    have hmul : 32 * (i + 1) ≤ 32 * (len.toNat / 32) := Nat.mul_le_mul_left 32 hsucc
    have hdiv : 32 * (len.toNat / 32) ≤ len.toNat := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
    exact le_trans hmul hdiv
  omega

theorem setDecodedValueBytes_readWithPadding_full_word
    {I : ExecutionEnv} {len : UInt256} {i : Nat}
    (hsize : (setDecodedValueBytes I).size = len.toNat)
    (hi : i < len.toNat / 32) :
    uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding (32 * i) 32) =
      UInt256.ofNat
        (fromBytesBigEndian (((setDecodedValueBytes I).toList.drop (32 * i)).take 32)) := by
  have hread : 32 * i + 32 ≤ (setDecodedValueBytes I).size := by
    rw [hsize]
    have hsucc : i + 1 ≤ len.toNat / 32 := Nat.succ_le_of_lt hi
    have hmul : 32 * (i + 1) ≤ 32 * (len.toNat / 32) := Nat.mul_le_mul_left 32 hsucc
    have hdiv : 32 * (len.toNat / 32) ≤ len.toNat := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
    have hle := le_trans hmul hdiv
    omega
  rw [uInt256OfByteArray_eq]
  unfold fromByteArrayBigEndian
  rw [readWithPadding_eq_extract _ (32 * i) hread]
  rw [byteArray_extract_toList]
  have hwidth : 32 * i + 32 - 32 * i = 32 := by omega
  simp [hwidth]

theorem setDecodedValueBytes_readWithPadding_tail_word
    {I : ExecutionEnv} {len : UInt256}
    (hsize : (setDecodedValueBytes I).size = len.toNat)
    (hlong : ¬ len.toNat < 32)
    (hmod : len.toNat % 32 ≠ 0) :
    uInt256OfByteArray
        ((setDecodedValueBytes I).readWithPadding (32 * (len.toNat / 32)) 32) =
      UInt256.ofNat
        (fromBytesBigEndian
          (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
            List.replicate
              (32 - ((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))).length)
              0)) := by
  have hsize32 : 32 ≤ (setDecodedValueBytes I).size := by
    rw [hsize]
    omega
  have haddr : 32 * (len.toNat / 32) < (setDecodedValueBytes I).size := by
    rw [hsize]
    have hdiv := Nat.div_add_mod len.toNat 32
    have hrem : 0 < len.toNat % 32 := Nat.pos_of_ne_zero hmod
    omega
  have htail : (setDecodedValueBytes I).size < 32 * (len.toNat / 32) + 32 := by
    rw [hsize]
    have hdiv := Nat.div_add_mod len.toNat 32
    have hremLt := Nat.mod_lt len.toNat (by decide : 0 < 32)
    omega
  rw [uInt256OfByteArray_eq]
  unfold fromByteArrayBigEndian
  rw [readWithPadding_tail32_toList (setDecodedValueBytes I) hsize32 haddr htail]

theorem setDecodedValueBytes_tail_length {I : ExecutionEnv} {len : UInt256}
    (hsize : (setDecodedValueBytes I).size = len.toNat) :
    ((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))).length =
      len.toNat % 32 := by
  rw [List.length_drop]
  have hlist : (setDecodedValueBytes I).toList.length = len.toNat := by
    rw [byteArray_toList_eq (setDecodedValueBytes I), Array.length_toList,
      ByteArray.size_data, hsize]
  rw [hlist]
  have hdiv := Nat.div_add_mod len.toNat 32
  omega

theorem setDecodedValueBytes_split_full_tail {I : ExecutionEnv} {len : UInt256} :
    (setDecodedValueBytes I).toList =
      ((setDecodedValueBytes I).toList.take (32 * (len.toNat / 32))) ++
        ((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) := by
  rw [List.take_append_drop]

/-- Static mode at pc 1479 (one iteration of the long-payload copy loop): the `SSTORE` of the
    loaded payload word halts. -/
theorem stringStoreLiteX_static1479 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1479)
      (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    (hpf : ee.perm = false) (hov : R.length + 13 ≤ 1024) :
    RDstatic fork stringStoreLiteBytecode g s0 := by
  have d0 := (Examples.StringStoreLite.Bytecode.decodes_code (t := 1470) rfl).drop 7 1479 rfl
  have r1 := h.dup5 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup10 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  exact RD.sstoreStatic r5 hpf (d4.next 1 rfl).head (by evm_ov)

theorem stringStoreLiteX_setLongDataWordsLoopStep
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {idx slot cutoff gtFlag stride oldLen len ptr ret payloadStart word aw awLoad : UInt256}
    {mem rdata : ByteArray} {mloadCost : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1470⟩
      [idx, slot, cutoff, gtFlag, stride, oldLen, len, ⟨0⟩, ptr, ret,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hcontinue : UInt256.isZero (UInt256.lt idx cutoff) = ⟨0⟩)
    (_hmloadCost : Cₘ (M (aw) (ptr + stride) ⟨32⟩) - Cₘ (aw) = mloadCost)
    (hmload :
      (if (ptr + stride).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        (mem.readWithPadding (ptr + stride).toNat 32))) = word)
    (hawLoad : UInt256.ofNat (MachineState.M aw.toNat (ptr + stride).toNat 32) = awLoad) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨1470⟩
        [(⟨32⟩ : UInt256) + idx, (⟨1⟩ : UInt256) + slot, cutoff, gtFlag,
          (⟨32⟩ : UInt256) + stride, oldLen, len, ⟨0⟩, ptr, ret,
          ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem awLoad rdata
        (sstoreAccountMap I.codeOwner τ slot word) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_1470_fallthrough (by rd_stack) hcontinue r
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static1479 r1 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1479 (by rd_stack) hperm r1
  simp only [rd_block] at r2
  rw [show memLoad (ptr + stride) mem = word from hmload,
    show M aw (ptr + stride) ⟨32⟩ = awLoad from hawLoad,
    u256_add_comm idx, u256_add_comm slot, u256_add_comm stride] at r2
  exact ⟨_, _, r2⟩

theorem currentDataSlot_ofNat_ne {i j : Nat}
    (hi : i < 2 ^ 251) (hj : j < 2 ^ 251) (hne : i ≠ j) :
    bytesLikeDataBase ⟨0⟩ + UInt256.ofNat i ≠
      bytesLikeDataBase ⟨0⟩ + UInt256.ofNat j := by
  apply u256_base_ofNat_ne_of_ne
  · exact lt_trans hi (by norm_num [UInt256.size])
  · exact lt_trans hj (by norm_num [UInt256.size])
  · exact hne

theorem longDataWordsLoopSlot_clearBase :
    ∀ i, longDataWordsLoopSlot clearCurrentBaseWord i =
      clearCurrentBaseWord + UInt256.ofNat i :=
  Reasoning.Theory.longDataWordsLoopSlot_ofNat (slot := clearCurrentBaseWord)

theorem setHelperEntryAw_covers_payload_u64 {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    160 + len.toNat + 32 ≤ (setHelperEntryAw len).toNat * 32 := by
  let copyWords := MachineState.M (UInt256.ofNat 5).toNat 160 len.toNat
  have hcopyNoWrap : copyWords * 32 < UInt256.size := by
    dsimp [copyWords]
    apply machineState_M_mul32_lt_of_bounds
    · change 5 * 32 < UInt256.size
      norm_num [UInt256.size]
    · have hmax : 160 + ABI.solcMaxU64 + 31 < UInt256.size := by
        norm_num [ABI.solcMaxU64, UInt256.size]
      omega
  have hcopySize : copyWords < UInt256.size := by
    have hle : copyWords ≤ copyWords * 32 := by
      simpa using Nat.mul_le_mul_left copyWords (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hcopyNoWrap
  have hcopyToNat : (UInt256.ofNat copyWords).toNat = copyWords :=
    ulit_toNat' copyWords hcopySize
  have hentryNoWrap :
      MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 * 32 <
        UInt256.size := by
    apply machineState_M_mul32_lt_of_bounds
    · exact hcopyNoWrap
    · rw [solcBytesSetDataEnd_toNat_of_u64 hlenMax]
      have hmax : 160 + ABI.solcMaxU64 + 32 + 31 < UInt256.size := by
        norm_num [ABI.solcMaxU64, UInt256.size]
      omega
  have hentrySize :
      MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 <
        UInt256.size := by
    have hle :
        MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 ≤
          MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 * 32 := by
      simpa using Nat.mul_le_mul_left
        (MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32)
        (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hentryNoWrap
  dsimp [setHelperEntryAw]
  change 160 + len.toNat + 32 ≤
    (UInt256.ofNat
      (MachineState.M (UInt256.ofNat copyWords).toNat (((⟨160⟩ : UInt256) + len).toNat)
        32)).toNat * 32
  rw [hcopyToNat, ulit_toNat' _ hentrySize]
  rw [solcBytesSetDataEnd_toNat_of_u64 hlenMax]
  simp only [MachineState.M]
  have hceil : 160 + len.toNat + 32 ≤ ((160 + len.toNat + 32 + 31) / 32) * 32 := by
    have hmod := Nat.mod_lt (160 + len.toNat + 32 + 31) (by decide : 0 < 32)
    have hdiv := Nat.div_add_mod (160 + len.toNat + 32 + 31) 32
    nlinarith
  exact le_trans hceil (Nat.mul_le_mul_right 32 (Nat.le_max_right _ _))

theorem longDataWordsLoopAw_setHelper_eq {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    ∀ i, i ≤ len.toNat / 32 →
      longDataWordsLoopAw (clearCurrentHashAw (setHelperEntryAw len)) ⟨128⟩ ⟨32⟩ i =
        clearCurrentHashAw (setHelperEntryAw len)
  | 0, _ => rfl
  | i + 1, hi => by
      have hiPrev : i ≤ len.toNat / 32 := by omega
      have hiRead : i < len.toNat / 32 := by omega
      have hprev := longDataWordsLoopAw_setHelper_eq hlenMax i hiPrev
      simp [longDataWordsLoopAw, hprev]
      have hentryGe : 1 ≤ (setHelperEntryAw len).toNat := by
        have hge := setHelperEntryAw_ge5_of_u64 (len := len) hlenMax
        omega
      have hawEq : clearCurrentHashAw (setHelperEntryAw len) = setHelperEntryAw len :=
        clearCurrentHashAw_eq_self_of_ge1 hentryGe
      have haddr := longDataWordsLoopReadAddr_toNat (len := len) (i := i) hlenMax hiRead
      have hcover := setHelperEntryAw_covers_payload_u64 (len := len) hlenMax
      have hM : MachineState.M (clearCurrentHashAw (setHelperEntryAw len)).toNat
          ((⟨128⟩ : UInt256) + longDataWordsLoopStride ⟨32⟩ i).toNat 32 =
          (clearCurrentHashAw (setHelperEntryAw len)).toNat := by
        rw [hawEq, haddr]
        simp only [MachineState.M]
        apply max_eq_left
        rw [Nat.div_le_iff_le_mul (by decide : 0 < 32)]
        omega
      rw [hM]
      exact u256_ofNat_toNat (clearCurrentHashAw (setHelperEntryAw len))

theorem longDataWordsLoopWord_setHelper_payload_word
    (cd : ByteArray) (len payloadStart : UInt256) (i : Nat)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hi : i < len.toNat / 32) :
    longDataWordsLoopWord
      (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)) ⟨128⟩ ⟨32⟩ i =
        UInt256.ofNat (fromByteArrayBigEndian
          ((cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).extract
            (32 * i) (32 * i + 32))) := by
  unfold longDataWordsLoopWord
  have haddr := longDataWordsLoopReadAddr_toNat (len := len) (i := i) hlenMax hi
  have hsizeMem :
      (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size =
        (setPaddedMem cd len payloadStart).size := by
    rw [clearCurrentBaseMemFrom_size_of_ge32]
    have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
    rw [hsize]
    omega
  have hsizePadded :
      (setPaddedMem cd len payloadStart).size = 192 + len.toNat :=
    setPaddedMem_size cd len payloadStart hnz hsrc (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
  have hnotSize : ¬((⟨128⟩ : UInt256) + longDataWordsLoopStride ⟨32⟩ i).toNat ≥
      (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).size := by
    rw [haddr, hsizeMem, hsizePadded]
    have hle : 32 * (i + 1) ≤ len.toNat := by
      have hlt : i + 1 ≤ len.toNat / 32 := Nat.succ_le_of_lt hi
      have hmul : 32 * (i + 1) ≤ 32 * (len.toNat / 32) := Nat.mul_le_mul_left 32 hlt
      have hdiv : 32 * (len.toNat / 32) ≤ len.toNat := by
        simpa [Nat.mul_comm] using Nat.div_mul_le_self len.toNat 32
      exact le_trans hmul hdiv
    omega
  rw [if_neg]
  · rw [haddr]
    rw [clearCurrentBaseMemFrom_setPaddedMem_read_payload_word
      cd len payloadStart i hnz hlenMax hsrc hi]
  · exact hnotSize

theorem longDataWordsLoopWord_setHelper_decoded_word {I : ExecutionEnv}
    {len payloadStart : UInt256} {i : Nat}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hi : i < len.toNat / 32)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    longDataWordsLoopWord
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩ ⟨32⟩ i =
        UInt256.ofNat (fromByteArrayBigEndian
          ((setDecodedValueBytes I).extract (32 * i) (32 * i + 32))) := by
  rw [longDataWordsLoopWord_setHelper_payload_word I.calldata len payloadStart i
    hnz hlenMax hsrc hi]
  rw [setDecodedValueBytes_eq_extract (I := I) (len := len) (payloadStart := payloadStart)
    hlenAbi hpayloadStart hoffMax]

theorem longDataWordsLoopWord_setHelper_decoded_list_word {I : ExecutionEnv}
    {len payloadStart : UInt256} {i : Nat}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hi : i < len.toNat / 32)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    longDataWordsLoopWord
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩ ⟨32⟩ i =
        UInt256.ofNat (fromBytesBigEndian
          (((setDecodedValueBytes I).toList.drop (32 * i)).take 32)) := by
  rw [longDataWordsLoopWord_setHelper_decoded_word
    (I := I) (len := len) (payloadStart := payloadStart) (i := i)
    hnz hlenMax hsrc hi hlenAbi hpayloadStart hoffMax]
  unfold fromByteArrayBigEndian
  rw [byteArray_extract_toList]
  simp

theorem longDataWordsLoopWord_setHelper_decoded_list_word_at {I : ExecutionEnv}
    {len payloadStart : UInt256} {i : Nat}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hi : i < len.toNat / 32)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    longDataWordsLoopWord
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩
      (UInt256.ofNat (32 * (i + 1))) 0 =
        UInt256.ofNat (fromBytesBigEndian
          (((setDecodedValueBytes I).toList.drop (32 * i)).take 32)) := by
  have h := longDataWordsLoopWord_setHelper_decoded_list_word
    (I := I) (len := len) (payloadStart := payloadStart) (i := i)
    hnz hlenMax hsrc hi hlenAbi hpayloadStart hoffMax
  simpa [longDataWordsLoopWord, longDataWordsLoopStride, longDataWordsLoopStride_32_ofNat,
    longDataWordsLoopAw_setHelper_eq (len := len) hlenMax i (Nat.le_of_lt hi)] using h

theorem solidityDataWordsForwardFrom_eq_longDataWordsForwardFrom_full
    {I : ExecutionEnv} {len payloadStart : UInt256} {owner : AccountAddress}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hsize : (setDecodedValueBytes I).size = len.toNat)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    ∀ {τ : AccountMap} {i fuel : Nat},
      i + fuel ≤ len.toNat / 32 →
      solidityDataWordsForwardFrom owner τ ⟨0⟩ (setDecodedValueBytes I) i fuel =
        longDataWordsForwardFrom owner τ (clearCurrentBaseWord + UInt256.ofNat i)
          (UInt256.ofNat (32 * (i + 1))) ⟨128⟩
          (clearCurrentHashAw (setHelperEntryAw len))
          (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) fuel
  | τ, i, 0, _hfuel => by
      simp [solidityDataWordsForwardFrom, longDataWordsForwardFrom]
  | τ, i, fuel + 1, hfuel => by
      have hi : i < len.toNat / 32 := by omega
      have htailFuel : i + 1 + fuel ≤ len.toNat / 32 := by omega
      have hwordDirect :
          uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding (i * 32) 32) =
            UInt256.ofNat
              (fromBytesBigEndian (((setDecodedValueBytes I).toList.drop (32 * i)).take 32)) := by
        simpa [Nat.mul_comm] using
          setDecodedValueBytes_readWithPadding_full_word
            (I := I) (len := len) (i := i) hsize hi
      have hwordLoop :
          longDataWordsLoopWord
            (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩
            (UInt256.ofNat (32 * (i + 1))) 0 =
              UInt256.ofNat
                (fromBytesBigEndian (((setDecodedValueBytes I).toList.drop (32 * i)).take 32)) := by
        exact longDataWordsLoopWord_setHelper_decoded_list_word_at
          (I := I) (len := len) (payloadStart := payloadStart) (i := i)
          hnz hlenMax hsrc hi hlenAbi hpayloadStart hoffMax
      have hword :
          uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding (i * 32) 32) =
            longDataWordsLoopWord
              (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩
              (UInt256.ofNat (32 * (i + 1))) 0 := by
        rw [hwordDirect, hwordLoop]
      have hawStep :
          UInt256.ofNat
            (MachineState.M (clearCurrentHashAw (setHelperEntryAw len)).toNat
              (⟨128⟩ + UInt256.ofNat (32 * (i + 1))).toNat 32) =
            clearCurrentHashAw (setHelperEntryAw len) := by
        have hcur := longDataWordsLoopAw_setHelper_eq (len := len) hlenMax i (Nat.le_of_lt hi)
        have hiNext : i + 1 ≤ len.toNat / 32 := by omega
        have hnext := longDataWordsLoopAw_setHelper_eq (len := len) hlenMax (i + 1) hiNext
        simpa [longDataWordsLoopAw, hcur, longDataWordsLoopStride_32_ofNat] using hnext
      have ih := solidityDataWordsForwardFrom_eq_longDataWordsForwardFrom_full
        (I := I) (len := len) (payloadStart := payloadStart) (owner := owner)
        hnz hlenMax hsrc hsize hlenAbi hpayloadStart hoffMax
        (τ := sstoreAccountMap owner τ
          (clearCurrentBaseWord + UInt256.ofNat i)
          (longDataWordsLoopWord
            (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩
            (UInt256.ofNat (32 * (i + 1))) 0))
        (i := i + 1) (fuel := fuel) htailFuel
      simpa [solidityDataWordsForwardFrom, longDataWordsForwardFrom, hword,
        longDataWordsLoopSlot, longDataWordsLoopSlot_clearBase,
        clearCurrentBaseWord_eq_solidityBytesDataBaseSlot,
        solidityBytesDataSlot, u256_base_one_add_ofNat, u256_stride32_succ_ofNat,
        hawStep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem clearCurrentBaseMemFrom_setPaddedMem_read_payload_tail_toList
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (_hmod : len.toNat % 32 ≠ 0) :
    ((clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
        (160 + 32 * (len.toNat / 32)) 32).toList =
      ((cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).toList.drop
          (32 * (len.toNat / 32))) ++
        List.replicate
          (32 - ((cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).toList.drop
            (32 * (len.toNat / 32))).length) 0 := by
  let q := len.toNat / 32
  let payload := cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)
  have hbaseSize :
      (setCalldataMem cd len payloadStart).size = 160 + len.toNat :=
    setCalldataMem_size cd len payloadStart hnz hsrc
  have hpaddedSize :
      (setPaddedMem cd len payloadStart).size = 192 + len.toNat :=
    setPaddedMem_size cd len payloadStart hnz hsrc (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
  have hclearRead :
      (clearCurrentBaseMemFrom (setPaddedMem cd len payloadStart)).readWithPadding
          (160 + 32 * q) 32 =
        (setPaddedMem cd len payloadStart).readWithPadding (160 + 32 * q) 32 := by
    rw [clearCurrentBaseMemFrom]
    rw [write32_read_above (UInt256.toByteArray ⟨0⟩) (setPaddedMem cd len payloadStart)
      0 (160 + 32 * q)
      (by rw [toByteArray_size])
      (by
        rw [hpaddedSize]
        omega)
      (by omega)
      (by
        rw [hpaddedSize]
        have hdiv := Nat.div_add_mod len.toNat 32
        omega)]
  have hspan :
      (setPaddedMem cd len payloadStart).readWithPadding (160 + 32 * q) 32 =
        (setCalldataMem cd len payloadStart).extract (160 + 32 * q) (160 + len.toNat) ++
          (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0
            (160 + 32 * q + 32 - (160 + len.toNat)) := by
    rw [setPaddedMem]
    simpa [q, hbaseSize, solcBytesSetDataEnd_toNat_of_u64 hlenMax] using
      write32_read_span_end (UInt256.toByteArray (⟨0⟩ : UInt256))
        (setCalldataMem cd len payloadStart) (160 + 32 * q)
        (by rw [toByteArray_size])
        (by
          rw [hbaseSize]
          have hdiv := Nat.div_add_mod len.toNat 32
          omega)
        (by
          rw [hbaseSize]
          have hdiv := Nat.div_add_mod len.toNat 32
          omega)
  rw [hclearRead, hspan]
  have hpayloadExtract :
      (setCalldataMem cd len payloadStart).extract (160 + 32 * q) (160 + len.toNat) =
        payload.extract (32 * q) len.toNat := by
    dsimp [payload]
    rw [← setCalldataMem_extract_payload cd len payloadStart hnz hsrc]
    rw [extract_extract_BA]
    simp [q]
  rw [hpayloadExtract]
  rw [byteArray_toList_eq (_ ++ _), ByteArray.data_append, Array.toList_append]
  rw [← byteArray_toList_eq (payload.extract (32 * q) len.toNat)]
  conv_lhs =>
    rw [byteArray_extract_toList]
  have hpayloadLen : payload.toList.length = len.toNat := by
    dsimp [payload]
    rw [byteArray_toList_eq, Array.length_toList, ByteArray.size_data,
      ByteArray.size_extract]
    omega
  have htailTake :
      (payload.toList.drop (32 * q)).take (len.toNat - 32 * q) =
        payload.toList.drop (32 * q) := by
    apply List.take_of_length_le
    rw [List.length_drop, hpayloadLen]
  rw [htailTake]
  rw [zero_toByteArray_eq_zeroes32]
  rw [zeroes32_extract_zeroes (160 + 32 * q + 32 - (160 + len.toNat)) (by
    have hdiv := Nat.div_add_mod len.toNat 32
    omega)]
  rw [byteArray_zeroes_toList]
  dsimp [payload]
  simp only [q]
  congr 1
  have hpayloadLen' :
      (cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).toList.length =
        len.toNat := by
    simpa [payload] using hpayloadLen
  congr 1
  rw [List.length_drop]
  rw [hpayloadLen']
  have hdiv := Nat.div_add_mod len.toNat 32
  omega

theorem longDataWordsLoopWord_setHelper_decoded_tail_word {I : ExecutionEnv}
    {len payloadStart : UInt256}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hmod : len.toNat % 32 ≠ 0)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    longDataWordsLoopWord
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩
      (UInt256.ofNat (32 * (len.toNat / 32 + 1))) 0 =
        UInt256.ofNat (fromBytesBigEndian
          (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
            List.replicate
              (32 - ((setDecodedValueBytes I).toList.drop
                (32 * (len.toNat / 32))).length) 0)) := by
  unfold longDataWordsLoopWord
  have haddr := longDataWordsLoopReadAddr_tail_toNat (len := len) hlenMax hmod
  have hsizeMem :
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size =
        (setPaddedMem I.calldata len payloadStart).size := by
    rw [clearCurrentBaseMemFrom_size_of_ge32]
    have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
    rw [hsize]
    omega
  have hsizePadded :
      (setPaddedMem I.calldata len payloadStart).size = 192 + len.toNat :=
    setPaddedMem_size I.calldata len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
  have hnotSize :
      ¬((⟨128⟩ : UInt256) + UInt256.ofNat (32 * (len.toNat / 32 + 1))).toNat ≥
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size := by
    rw [haddr, hsizeMem, hsizePadded]
    have hdiv := Nat.div_add_mod len.toNat 32
    omega
  simp [longDataWordsLoopStride] at hnotSize ⊢
  rw [if_neg (not_le_of_gt hnotSize)]
  rw [haddr]
  unfold fromByteArrayBigEndian
  apply congrArg UInt256.ofNat
  rw [clearCurrentBaseMemFrom_setPaddedMem_read_payload_tail_toList
    I.calldata len payloadStart hnz hlenMax hsrc hmod]
  rw [setDecodedValueBytes_eq_extract (I := I) (len := len) (payloadStart := payloadStart)
    hlenAbi hpayloadStart hoffMax]
  rw [List.length_drop]

theorem longDataWordsLoopMload_setHelper_decoded_tail_word {I : ExecutionEnv}
    {len payloadStart : UInt256}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hmod : len.toNat % 32 ≠ 0)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    (if (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat ≥
          (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size then
        ⟨0⟩
     else UInt256.ofNat (fromByteArrayBigEndian
      ((clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).readWithPadding
        (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32))) =
      UInt256.ofNat (fromBytesBigEndian
        (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
          List.replicate
            (32 - ((setDecodedValueBytes I).toList.drop
              (32 * (len.toNat / 32))).length) 0)) := by
  change longDataWordsLoopWord
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) ⟨128⟩
      (longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)) 0 =
      UInt256.ofNat (fromBytesBigEndian
        (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
          List.replicate
            (32 - ((setDecodedValueBytes I).toList.drop
              (32 * (len.toNat / 32))).length) 0))
  simpa [longDataWordsLoopStride_32_ofNat] using
    longDataWordsLoopWord_setHelper_decoded_tail_word
      (I := I) (len := len) (payloadStart := payloadStart)
      hnz hlenMax hsrc hmod hlenAbi hpayloadStart hoffMax

theorem longDataWordsLoopMloadCost_setHelper_zero
    {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    ∀ i, i < len.toNat / 32 → Cₘ (M (longDataWordsLoopAw
        (clearCurrentHashAw (setHelperEntryAw len)) ⟨128⟩ ⟨32⟩ i) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ i) ⟨32⟩) - Cₘ (longDataWordsLoopAw
        (clearCurrentHashAw (setHelperEntryAw len)) ⟨128⟩ ⟨32⟩ i) = 0 := by
  intro i hi
  simp only [M, show (⟨32⟩ : UInt256).toNat = 32 from by decide]
  have hcur := longDataWordsLoopAw_setHelper_eq (len := len) hlenMax i (Nat.le_of_lt hi)
  have hnext := longDataWordsLoopAw_setHelper_eq (len := len) hlenMax (i + 1)
    (Nat.succ_le_of_lt hi)
  simp [longDataWordsLoopAw, hcur] at hnext
  rw [hcur, hnext]
  simp

theorem longDataWordsLoopAw_setHelper_tail_mload_eq
    {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hmod : len.toNat % 32 ≠ 0) :
    UInt256.ofNat
      (MachineState.M
        (longDataWordsLoopAw (clearCurrentHashAw (setHelperEntryAw len))
          ⟨128⟩ ⟨32⟩ (len.toNat / 32)).toNat
        (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32) =
      clearCurrentHashAw (setHelperEntryAw len) := by
  have hcur := longDataWordsLoopAw_setHelper_eq (len := len) hlenMax
    (len.toNat / 32) (by omega)
  rw [hcur]
  have hentryGe : 1 ≤ (setHelperEntryAw len).toNat := by
    have hge := setHelperEntryAw_ge5_of_u64 (len := len) hlenMax
    omega
  have hawEq : clearCurrentHashAw (setHelperEntryAw len) = setHelperEntryAw len :=
    clearCurrentHashAw_eq_self_of_ge1 hentryGe
  have haddr := longDataWordsLoopReadAddr_tail_toNat (len := len) hlenMax hmod
  have hcover := setHelperEntryAw_covers_payload_u64 (len := len) hlenMax
  have hM : MachineState.M (clearCurrentHashAw (setHelperEntryAw len)).toNat
      ((⟨128⟩ : UInt256) + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32 =
      (clearCurrentHashAw (setHelperEntryAw len)).toNat := by
    rw [hawEq]
    rw [show longDataWordsLoopStride ⟨32⟩ (len.toNat / 32) =
        UInt256.ofNat (32 * (len.toNat / 32 + 1)) by
      exact longDataWordsLoopStride_32_ofNat (len.toNat / 32)]
    rw [haddr]
    simp only [MachineState.M]
    apply max_eq_left
    rw [Nat.div_le_iff_le_mul (by decide : 0 < 32)]
    have hdiv := Nat.div_add_mod len.toNat 32
    have hremLt := Nat.mod_lt len.toNat (by decide : 0 < 32)
    omega
  rw [hM]
  exact u256_ofNat_toNat (clearCurrentHashAw (setHelperEntryAw len))

theorem longDataWordsLoopTailMloadCost_setHelper_zero
    {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hmod : len.toNat % 32 ≠ 0) :
    Cₘ (M (longDataWordsLoopAw
        (clearCurrentHashAw (setHelperEntryAw len)) ⟨128⟩ ⟨32⟩ (len.toNat / 32)) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)) ⟨32⟩) - Cₘ (longDataWordsLoopAw
        (clearCurrentHashAw (setHelperEntryAw len)) ⟨128⟩ ⟨32⟩ (len.toNat / 32)) = 0 := by
  simp only [M, show (⟨32⟩ : UInt256).toNat = 32 from by decide]
  have hcur := longDataWordsLoopAw_setHelper_eq (len := len) hlenMax
    (len.toNat / 32) (by omega)
  rw [longDataWordsLoopAw_setHelper_tail_mload_eq
    (len := len) hlenMax hmod, hcur]
  simp

theorem stringStoreLiteX_setLongDataWordsLoopGenerated
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {idx slot cutoff gtFlag stride oldLen len ptr ret payloadStart aw : UInt256}
    {mem rdata : ByteArray} {fuel : Nat} {mloadCost : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1470⟩
      [idx, slot, cutoff, gtFlag, stride, oldLen, len, ⟨0⟩, ptr, ret,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (longDataWordsLoopIndex idx i) cutoff) = ⟨0⟩)
    (hmloadCost : ∀ i, i < fuel → Cₘ (M (longDataWordsLoopAw aw ptr stride i) (ptr + longDataWordsLoopStride stride i) ⟨32⟩) - Cₘ (longDataWordsLoopAw aw ptr stride i) = mloadCost) :
    (∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨1470⟩
        [longDataWordsLoopIndex idx fuel, longDataWordsLoopSlot slot fuel, cutoff,
          gtFlag, longDataWordsLoopStride stride fuel, oldLen, len, ⟨0⟩, ptr, ret,
          ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem (longDataWordsLoopAw aw ptr stride fuel) rdata
        (longDataWordsForwardFrom I.codeOwner τ slot stride ptr aw mem fuel) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  induction fuel generalizing idx slot stride aw τ with
  | zero =>
      refine Or.inl ?_
      simpa [longDataWordsLoopIndex, longDataWordsLoopSlot, longDataWordsLoopStride,
        longDataWordsLoopAw, longDataWordsForwardFrom] using hreach
  | succ n ih =>
      rcases stringStoreLiteX_setLongDataWordsLoopStep
        (σinit := σinit) (τ := τ) (idx := idx) (slot := slot) (cutoff := cutoff)
        (gtFlag := gtFlag) (stride := stride) (oldLen := oldLen) (len := len)
        (ptr := ptr) (ret := ret) (payloadStart := payloadStart)
        (word := longDataWordsLoopWord mem ptr stride 0)
        (aw := aw)
        (awLoad := UInt256.ofNat (MachineState.M aw.toNat (ptr + stride).toNat 32))
        (mem := mem) (rdata := rdata) (mloadCost := mloadCost)
        hreach
        (by simpa [longDataWordsLoopIndex] using hcontinue 0 (Nat.zero_lt_succ n))
        (by
          simpa [longDataWordsLoopIndex, longDataWordsLoopSlot,
            longDataWordsLoopStride, longDataWordsLoopAw] using
            hmloadCost 0 (Nat.zero_lt_succ n))
        (by simp [longDataWordsLoopWord, longDataWordsLoopStride])
        rfl with ⟨_, hstep⟩ | hst
      swap
      · exact Or.inr hst
      have hcontinueTail : ∀ i, i < n →
          UInt256.isZero
            (UInt256.lt (longDataWordsLoopIndex ((⟨32⟩ : UInt256) + idx) i) cutoff) =
              ⟨0⟩ := by
        intro i hi
        simpa [longDataWordsLoopIndex, longDataWordsLoopIndex_succ_base] using
          hcontinue (i + 1) (Nat.succ_lt_succ hi)
      have hmloadCostTail : ∀ i, i < n → Cₘ (M (longDataWordsLoopAw
              (UInt256.ofNat (MachineState.M aw.toNat (ptr + stride).toNat 32))
              ptr ((⟨32⟩ : UInt256) + stride) i) (ptr + longDataWordsLoopStride ((⟨32⟩ : UInt256) + stride) i) ⟨32⟩) - Cₘ (longDataWordsLoopAw
              (UInt256.ofNat (MachineState.M aw.toNat (ptr + stride).toNat 32))
              ptr ((⟨32⟩ : UInt256) + stride) i) = mloadCost := by
        intro i hi
        simpa [longDataWordsLoopAw_succ_base, longDataWordsLoopStride_succ_base,
          longDataWordsLoopStride] using
          hmloadCost (i + 1) (Nat.succ_lt_succ hi)
      have htail := ih
        (idx := (⟨32⟩ : UInt256) + idx)
        (slot := (⟨1⟩ : UInt256) + slot)
        (stride := (⟨32⟩ : UInt256) + stride)
        (aw := UInt256.ofNat (MachineState.M aw.toNat (ptr + stride).toNat 32))
        (τ := sstoreAccountMap I.codeOwner τ slot (longDataWordsLoopWord mem ptr stride 0))
        hstep hcontinueTail hmloadCostTail
      simpa [longDataWordsForwardFrom, longDataWordsLoopIndex, longDataWordsLoopSlot,
        longDataWordsLoopStride, longDataWordsLoopAw, longDataWordsLoopIndex_succ_base,
        longDataWordsLoopSlot_succ_base, longDataWordsLoopStride_succ_base,
        longDataWordsLoopAw_succ_base, longDataWordsLoopWord_succ_base] using htail

/-- Static mode at pc 1536 (`JUMPDEST; PUSH1 1; PUSH1 2; DUP9; MUL; ADD; DUP9; SSTORE`, the long
    header store): the `SSTORE` halts. -/
theorem stringStoreLiteX_static1536 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1536)
      (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    (hpf : ee.perm = false) (hov : R.length + 11 ≤ 1024) :
    RDstatic fork stringStoreLiteBytecode g s0 := by
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1536) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 2) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup9 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup9 d6.head (by evm_ov)
  exact RD.sstoreStatic r7 hpf (d6.next 1 rfl).head (by evm_ov)

/-- Static mode at pc 1532 (`JUMPDEST; DUP4; SSTORE`, the masked tail-word store): the `SSTORE`
    halts. -/
theorem stringStoreLiteX_static1532 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1532)
      (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    (hpf : ee.perm = false) (hov : R.length + 5 ≤ 1024) :
    RDstatic fork stringStoreLiteBytecode g s0 := by
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1532) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  exact RD.sstoreStatic r2 hpf (d1.next 1 rfl).head (by evm_ov)

theorem stringStoreLiteX_setLongDataWordsLoopDoneNoTail
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {idx slot cutoff gtFlag stride oldLen len ptr ret payloadStart aw : UInt256}
    {mem rdata : ByteArray}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1470⟩
      [idx, slot, cutoff, gtFlag, stride, oldLen, len, ⟨0⟩, ptr, ret,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hdone : UInt256.lt idx cutoff = ⟨0⟩)
    (hnoTail : UInt256.lt cutoff len = ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ret
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem aw rdata
        (sstoreAccountMap I.codeOwner τ ⟨0⟩
          (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_1507_taken (by rd_stack) (by rw [hnoTail]; decide) <|
    stringStoreLite_block_1470_taken (by rd_stack) (by rw [hdone]; decide) r
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static1536 r1 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1536 (by rd_stack) hperm r1
  exact ⟨_, _, stringStoreLite_block_1549 (by rd_stack) hret r2⟩

theorem solidityDataWordsForwardFrom_eq_longDataWordsForwardFrom_tail
    {I : ExecutionEnv} {len payloadStart wordTail : UInt256} {owner : AccountAddress}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hsize : (setDecodedValueBytes I).size = len.toNat)
    (hlong : ¬ len.toNat < 32)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hmod : len.toNat % 32 ≠ 0)
    (hwordTail :
      wordTail = UInt256.ofNat (fromBytesBigEndian
        (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
          List.replicate
            (32 - ((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))).length)
            0)))
    (τ : AccountMap) :
    solidityDataWordsForwardFrom owner τ ⟨0⟩ (setDecodedValueBytes I) 0
        (len.toNat / 32 + 1) =
      sstoreAccountMap owner
        (longDataWordsForwardFrom owner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
          (clearCurrentHashAw (setHelperEntryAw len))
          (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
          (len.toNat / 32))
        (longDataWordsLoopSlot clearCurrentBaseWord (len.toNat / 32))
        (longDataTailMaskedWord wordTail len) := by
  let fullFuel := len.toNat / 32
  have hfull := solidityDataWordsForwardFrom_eq_longDataWordsForwardFrom_full
    (I := I) (len := len) (payloadStart := payloadStart) (owner := owner)
    hnz hlenMax hsrc hsize hlenAbi hpayloadStart hoffMax
    (τ := τ) (i := 0) (fuel := fullFuel) (by omega)
  have hfullTarget :
      solidityDataWordsForwardFrom owner τ ⟨0⟩ (setDecodedValueBytes I) 0 fullFuel =
        longDataWordsForwardFrom owner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
          (clearCurrentHashAw (setHelperEntryAw len))
          (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
          fullFuel := by
    have hbase0 : clearCurrentBaseWord + UInt256.ofNat 0 = clearCurrentBaseWord := by
      simpa using! uint256_add_zero_right clearCurrentBaseWord
    have hstride : UInt256.ofNat 32 = (⟨32⟩ : UInt256) := rfl
    simpa [fullFuel, hbase0, hstride] using hfull
  have htailWord :
      uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding (fullFuel * 32) 32) =
        wordTail := by
    dsimp [fullFuel]
    rw [Nat.mul_comm]
    exact (setDecodedValueBytes_readWithPadding_tail_word
      (I := I) (len := len) hsize hlong hmod).trans hwordTail.symm
  have htailLen :
      ((setDecodedValueBytes I).toList.drop (32 * fullFuel)).length = len.toNat % 32 := by
    dsimp [fullFuel]
    exact setDecodedValueBytes_tail_length (I := I) (len := len) hsize
  have hmask :
      longDataTailMaskedWord wordTail len = wordTail := by
    exact longDataTailMaskedWord_padded (len := len) (word := wordTail)
      (bytes := (setDecodedValueBytes I).toList.drop (32 * fullFuel))
      htailLen hwordTail
  have hslotEq :
      longDataWordsLoopSlot clearCurrentBaseWord fullFuel =
        solidityBytesDataSlot ⟨0⟩ fullFuel := by
    rw [longDataWordsLoopSlot_clearBase]
    simp [clearCurrentBaseWord_eq_solidityBytesDataBaseSlot, solidityBytesDataSlot,
      solidityBytesDataBaseSlot]
  have hcong := congrArg
    (fun accounts => sstoreAccountMap owner accounts
      (solidityBytesDataSlot ⟨0⟩ fullFuel) wordTail) hfullTarget
  have hsplit :
      solidityDataWordsForwardFrom owner τ ⟨0⟩ (setDecodedValueBytes I) 0
          (fullFuel + 1) =
        sstoreAccountMap owner
          (solidityDataWordsForwardFrom owner τ ⟨0⟩ (setDecodedValueBytes I) 0 fullFuel)
          (solidityBytesDataSlot ⟨0⟩ fullFuel) wordTail := by
    have happ := solidityDataWordsForwardFrom_append owner τ ⟨0⟩
      (setDecodedValueBytes I) 0 fullFuel 1
    rw [happ]
    simp [solidityDataWordsForwardFrom, htailWord]
  rw [hsplit]
  rw [hmask, hslotEq]
  exact hcong

theorem stringStoreLiteX_setLongDataWordsLoopDoneTail
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {idx slot cutoff gtFlag stride oldLen len ptr ret payloadStart word aw awLoad : UInt256}
    {mem rdata : ByteArray} {mloadCost : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1470⟩
      [idx, slot, cutoff, gtFlag, stride, oldLen, len, ⟨0⟩, ptr, ret,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hdone : UInt256.lt idx cutoff = ⟨0⟩)
    (htail : UInt256.isZero (UInt256.lt cutoff len) = ⟨0⟩)
    (_hmloadCost : Cₘ (M (aw) (ptr + stride) ⟨32⟩) - Cₘ (aw) = mloadCost)
    (hmload :
      (if (ptr + stride).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        (mem.readWithPadding (ptr + stride).toNat 32))) = word)
    (hawLoad : UInt256.ofNat (MachineState.M aw.toNat (ptr + stride).toNat 32) = awLoad)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ret
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem awLoad rdata
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner τ slot (longDataTailMaskedWord word len))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_1516 (by rd_stack) <|
    stringStoreLite_block_1507_fallthrough (by rd_stack) htail <|
    stringStoreLite_block_1470_taken (by rd_stack) (by rw [hdone]; decide) r
  have r2 := stringStoreLite_block_1310 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1283 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1295 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad (ptr + stride) mem = word from hmload,
    show M aw (ptr + stride) ⟨32⟩ = awLoad from hawLoad] at r2
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static1532 r2 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r3⟩ := stringStoreLite_block_1532 (by rd_stack) hperm r2
  obtain ⟨_, _, r4⟩ := stringStoreLite_block_1536 (by rd_stack) hperm r3
  exact ⟨_, _, stringStoreLite_block_1549 (by rd_stack) hret r4⟩

theorem stringStoreLiteX_setLongDataWordsGeneratedNoTail
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {idx slot cutoff gtFlag stride oldLen len ptr ret payloadStart aw : UInt256}
    {mem rdata : ByteArray} {fuel : Nat} {mloadCost : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1470⟩
      [idx, slot, cutoff, gtFlag, stride, oldLen, len, ⟨0⟩, ptr, ret,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (longDataWordsLoopIndex idx i) cutoff) = ⟨0⟩)
    (hdone : UInt256.lt (longDataWordsLoopIndex idx fuel) cutoff = ⟨0⟩)
    (hnoTail : UInt256.lt cutoff len = ⟨0⟩)
    (hmloadCost : ∀ i, i < fuel → Cₘ (M (longDataWordsLoopAw aw ptr stride i) (ptr + longDataWordsLoopStride stride i) ⟨32⟩) - Cₘ (longDataWordsLoopAw aw ptr stride i) = mloadCost)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ret
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem (longDataWordsLoopAw aw ptr stride fuel) rdata
        (sstoreAccountMap I.codeOwner
          (longDataWordsForwardFrom I.codeOwner τ slot stride ptr aw mem fuel)
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  refine staticOr_bind (stringStoreLiteX_setLongDataWordsLoopGenerated
    (σinit := σinit) (τ := τ) (idx := idx) (slot := slot) (cutoff := cutoff)
    (gtFlag := gtFlag) (stride := stride) (oldLen := oldLen) (len := len)
    (ptr := ptr) (ret := ret) (payloadStart := payloadStart) (aw := aw)
    (mem := mem) (rdata := rdata) (fuel := fuel) (mloadCost := mloadCost)
    hreach hcontinue hmloadCost) fun hloop => ?_
  exact stringStoreLiteX_setLongDataWordsLoopDoneNoTail
    (σinit := σinit) (τ := longDataWordsForwardFrom I.codeOwner τ slot stride ptr aw mem fuel)
    (idx := longDataWordsLoopIndex idx fuel)
    (slot := longDataWordsLoopSlot slot fuel) (cutoff := cutoff) (gtFlag := gtFlag)
    (stride := longDataWordsLoopStride stride fuel) (oldLen := oldLen) (len := len)
    (ptr := ptr) (ret := ret) (payloadStart := payloadStart)
    (aw := longDataWordsLoopAw aw ptr stride fuel)
    (mem := mem) (rdata := rdata)
    hloop hdone hnoTail hret

theorem stringStoreLiteX_setLongDataWordsGeneratedTail
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {idx slot cutoff gtFlag stride oldLen len ptr ret payloadStart aw awTail wordTail : UInt256}
    {mem rdata : ByteArray} {fuel : Nat} {mloadCost loopMloadCost : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1470⟩
      [idx, slot, cutoff, gtFlag, stride, oldLen, len, ⟨0⟩, ptr, ret,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (longDataWordsLoopIndex idx i) cutoff) = ⟨0⟩)
    (hdone : UInt256.lt (longDataWordsLoopIndex idx fuel) cutoff = ⟨0⟩)
    (htail : UInt256.isZero (UInt256.lt cutoff len) = ⟨0⟩)
    (hloopMloadCost : ∀ i, i < fuel → Cₘ (M (longDataWordsLoopAw aw ptr stride i) (ptr + longDataWordsLoopStride stride i) ⟨32⟩) - Cₘ (longDataWordsLoopAw aw ptr stride i) = loopMloadCost)
    (hmloadCost : Cₘ (M (longDataWordsLoopAw aw ptr stride fuel) (ptr + longDataWordsLoopStride stride fuel) ⟨32⟩) - Cₘ (longDataWordsLoopAw aw ptr stride fuel) = mloadCost)
    (hmload :
      (if (ptr + longDataWordsLoopStride stride fuel).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        (mem.readWithPadding (ptr + longDataWordsLoopStride stride fuel).toNat 32))) =
        wordTail)
    (hawTail :
      UInt256.ofNat
        (MachineState.M (longDataWordsLoopAw aw ptr stride fuel).toNat
          (ptr + longDataWordsLoopStride stride fuel).toNat 32) = awTail)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ret
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem awTail rdata
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner
            (longDataWordsForwardFrom I.codeOwner τ slot stride ptr aw mem fuel)
            (longDataWordsLoopSlot slot fuel) (longDataTailMaskedWord wordTail len))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  refine staticOr_bind (stringStoreLiteX_setLongDataWordsLoopGenerated
    (σinit := σinit) (τ := τ) (idx := idx) (slot := slot) (cutoff := cutoff)
    (gtFlag := gtFlag) (stride := stride) (oldLen := oldLen) (len := len)
    (ptr := ptr) (ret := ret) (payloadStart := payloadStart) (aw := aw)
    (mem := mem) (rdata := rdata) (fuel := fuel) (mloadCost := loopMloadCost)
    hreach hcontinue hloopMloadCost) fun hloop => ?_
  exact stringStoreLiteX_setLongDataWordsLoopDoneTail
    (σinit := σinit) (τ := longDataWordsForwardFrom I.codeOwner τ slot stride ptr aw mem fuel)
    (idx := longDataWordsLoopIndex idx fuel)
    (slot := longDataWordsLoopSlot slot fuel) (cutoff := cutoff) (gtFlag := gtFlag)
    (stride := longDataWordsLoopStride stride fuel) (oldLen := oldLen) (len := len)
    (ptr := ptr) (ret := ret) (payloadStart := payloadStart) (word := wordTail)
    (aw := longDataWordsLoopAw aw ptr stride fuel) (awLoad := awTail)
    (mem := mem) (rdata := rdata) (mloadCost := mloadCost)
    hloop hdone htail hmloadCost hmload hawTail hret

theorem stringStoreLiteX_setWriteLongFrom1405NoTailWithLoopSchedule
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen : UInt256} {mem rdata : ByteArray}
    {aw : UInt256} {k C fuel mloadCost : Nat}
    (hlong : ¬ len.toNat < 32)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (longDataWordsLoopIndex ⟨0⟩ i)
          (UInt256.land len (UInt256.lnot ⟨31⟩))) = ⟨0⟩)
    (hdone :
      UInt256.lt (longDataWordsLoopIndex ⟨0⟩ fuel)
        (UInt256.land len (UInt256.lnot ⟨31⟩)) = ⟨0⟩)
    (hnoTail : UInt256.lt (UInt256.land len (UInt256.lnot ⟨31⟩)) len = ⟨0⟩)
    (hmloadCost : ∀ i, i < fuel → Cₘ (M (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ i) ⟨32⟩) - Cₘ (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) = mloadCost) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom mem)
        (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ fuel) rdata
        (sstoreAccountMap I.codeOwner
          (longDataWordsForwardFrom I.codeOwner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
            (clearCurrentHashAw aw) (clearCurrentBaseMemFrom mem) fuel)
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have hloopStart := stringStoreLiteX_setWriteLongReachLoopFrom1405
    (τ := τ) (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
    (mem := mem) (rdata := rdata) (aw := aw) hlong hreach
  exact stringStoreLiteX_setLongDataWordsGeneratedNoTail
    (σinit := σinit) (τ := τ) (idx := (⟨0⟩ : UInt256)) (slot := clearCurrentBaseWord)
    (cutoff := UInt256.land len (UInt256.lnot ⟨31⟩)) (gtFlag := UInt256.gt len ⟨31⟩)
    (stride := (⟨32⟩ : UInt256)) (oldLen := oldLen) (len := len)
    (ptr := (⟨128⟩ : UInt256)) (ret := (⟨261⟩ : UInt256))
    (payloadStart := payloadStart) (aw := clearCurrentHashAw aw)
    (mem := clearCurrentBaseMemFrom mem) (rdata := rdata)
    (fuel := fuel) (mloadCost := mloadCost)
    hloopStart hcontinue hdone hnoTail hmloadCost (by jump_dest)

theorem stringStoreLiteX_setWriteLongFrom1405TailWithLoopSchedule
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen wordTail awTail : UInt256} {mem rdata : ByteArray}
    {aw : UInt256} {k C fuel mloadCost loopMloadCost : Nat}
    (hlong : ¬ len.toNat < 32)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (longDataWordsLoopIndex ⟨0⟩ i)
          (UInt256.land len (UInt256.lnot ⟨31⟩))) = ⟨0⟩)
    (hdone :
      UInt256.lt (longDataWordsLoopIndex ⟨0⟩ fuel)
        (UInt256.land len (UInt256.lnot ⟨31⟩)) = ⟨0⟩)
    (htail :
      UInt256.isZero (UInt256.lt (UInt256.land len (UInt256.lnot ⟨31⟩)) len) = ⟨0⟩)
    (hloopMloadCost : ∀ i, i < fuel → Cₘ (M (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ i) ⟨32⟩) - Cₘ (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) = loopMloadCost)
    (hmloadCost : Cₘ (M (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ fuel) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ fuel) ⟨32⟩) - Cₘ (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ fuel) = mloadCost)
    (hmload :
      (if (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ fuel).toNat ≥
            (clearCurrentBaseMemFrom mem).size then
          ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        ((clearCurrentBaseMemFrom mem).readWithPadding
          (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ fuel).toNat 32))) = wordTail)
    (hawTail :
      UInt256.ofNat
        (MachineState.M
          (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ fuel).toNat
          (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ fuel).toNat 32) = awTail) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom mem) awTail rdata
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner
            (longDataWordsForwardFrom I.codeOwner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
              (clearCurrentHashAw aw) (clearCurrentBaseMemFrom mem) fuel)
            (longDataWordsLoopSlot clearCurrentBaseWord fuel)
            (longDataTailMaskedWord wordTail len))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have hloopStart := stringStoreLiteX_setWriteLongReachLoopFrom1405
    (τ := τ) (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
    (mem := mem) (rdata := rdata) (aw := aw) hlong hreach
  exact stringStoreLiteX_setLongDataWordsGeneratedTail
    (σinit := σinit) (τ := τ) (idx := (⟨0⟩ : UInt256)) (slot := clearCurrentBaseWord)
    (cutoff := UInt256.land len (UInt256.lnot ⟨31⟩)) (gtFlag := UInt256.gt len ⟨31⟩)
    (stride := (⟨32⟩ : UInt256)) (oldLen := oldLen) (len := len)
    (ptr := (⟨128⟩ : UInt256)) (ret := (⟨261⟩ : UInt256))
    (payloadStart := payloadStart) (aw := clearCurrentHashAw aw) (awTail := awTail)
    (wordTail := wordTail) (mem := clearCurrentBaseMemFrom mem) (rdata := rdata)
    (fuel := fuel) (mloadCost := mloadCost) (loopMloadCost := loopMloadCost)
    hloopStart hcontinue hdone htail hloopMloadCost hmloadCost hmload hawTail
    (by jump_dest)

theorem stringStoreLiteX_setWriteLongFrom1405NoTail
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen aw : UInt256} {mem rdata : ByteArray}
    {k C mloadCost : Nat}
    (hlong : ¬ len.toNat < 32)
    (hnoTailMod : len.toNat % 32 = 0)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hmloadCost : ∀ i, i < len.toNat / 32 → Cₘ (M (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ i) ⟨32⟩) - Cₘ (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) = mloadCost) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom mem)
        (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ (len.toNat / 32)) rdata
        (sstoreAccountMap I.codeOwner
          (longDataWordsForwardFrom I.codeOwner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
            (clearCurrentHashAw aw) (clearCurrentBaseMemFrom mem) (len.toNat / 32))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  exact stringStoreLiteX_setWriteLongFrom1405NoTailWithLoopSchedule
    (σinit := σinit) (τ := τ) (payloadStart := payloadStart) (len := len)
    (oldLen := oldLen) (mem := mem) (rdata := rdata) (aw := aw)
    (fuel := len.toNat / 32) (mloadCost := mloadCost)
    hlong hreach
    (fun i hi => longDataLoopContinue len hi)
    (longDataLoopDone len)
    (longDataNoTail len hnoTailMod)
    hmloadCost

theorem stringStoreLiteX_setWriteLongFrom1405Tail
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen wordTail awTail : UInt256} {mem rdata : ByteArray}
    {aw : UInt256} {k C mloadCost loopMloadCost : Nat}
    (hlong : ¬ len.toNat < 32)
    (htailMod : len.toNat % 32 ≠ 0)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C)
    (hloopMloadCost : ∀ i, i < len.toNat / 32 → Cₘ (M (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ i) ⟨32⟩) - Cₘ (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ i) = loopMloadCost)
    (hmloadCost : Cₘ (M (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ (len.toNat / 32)) (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)) ⟨32⟩) - Cₘ (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ (len.toNat / 32)) = mloadCost)
    (hmload :
      (if (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat ≥
            (clearCurrentBaseMemFrom mem).size then
          ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        ((clearCurrentBaseMemFrom mem).readWithPadding
          (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32))) = wordTail)
    (hawTail :
      UInt256.ofNat
        (MachineState.M
          (longDataWordsLoopAw (clearCurrentHashAw aw) ⟨128⟩ ⟨32⟩ (len.toNat / 32)).toNat
          (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32) = awTail) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom mem) awTail rdata
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner
            (longDataWordsForwardFrom I.codeOwner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
              (clearCurrentHashAw aw) (clearCurrentBaseMemFrom mem) (len.toNat / 32))
            (longDataWordsLoopSlot clearCurrentBaseWord (len.toNat / 32))
            (longDataTailMaskedWord wordTail len))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  exact stringStoreLiteX_setWriteLongFrom1405TailWithLoopSchedule
    (σinit := σinit) (τ := τ) (payloadStart := payloadStart) (len := len)
    (oldLen := oldLen) (wordTail := wordTail) (awTail := awTail)
    (mem := mem) (rdata := rdata) (aw := aw)
    (fuel := len.toNat / 32) (mloadCost := mloadCost)
    (loopMloadCost := loopMloadCost)
    hlong hreach
    (fun i hi => longDataLoopContinue len hi)
    (longDataLoopDone len)
    (longDataTail len htailMod)
    hloopMloadCost hmloadCost hmload hawTail

theorem stringStoreLiteX_setWriteLongFrom1405NoTailAfterClearBase
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hlong : ¬ len.toNat < 32)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hnoTailMod : len.toNat % 32 = 0)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (clearCurrentHashAw (setHelperEntryAw len)) ByteArray.empty τ k C) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
        (clearCurrentHashAw (setHelperEntryAw len)) ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (longDataWordsForwardFrom I.codeOwner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
            (clearCurrentHashAw (setHelperEntryAw len))
            (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
            (len.toNat / 32))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have hentryGe : 1 ≤ (setHelperEntryAw len).toNat := by
    have hge := setHelperEntryAw_ge5_of_u64 (len := len) hlenMax
    omega
  have hawEq : clearCurrentHashAw (setHelperEntryAw len) = setHelperEntryAw len :=
    clearCurrentHashAw_eq_self_of_ge1 hentryGe
  have hmemGe : 32 ≤ (setPaddedMem I.calldata len payloadStart).size := by
    have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
    rw [hsize]
    omega
  have hmemIdem :
      clearCurrentBaseMemFrom
          (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) =
        clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart) :=
    clearCurrentBaseMemFrom_idem hmemGe
  refine permSplit_bind (
    stringStoreLiteX_setWriteLongFrom1405NoTail
      (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
      (aw := clearCurrentHashAw (setHelperEntryAw len))
      (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (rdata := ByteArray.empty)
      hlong hnoTailMod hreach
      (by
        intro i hi
        simpa [hawEq] using
          longDataWordsLoopMloadCost_setHelper_zero
            (len := len)
            hlenMax i hi)) fun _ hrd => ?_
  obtain ⟨k', C', rd⟩ := hrd
  have hawLoop :
      longDataWordsLoopAw (setHelperEntryAw len)
          ⟨128⟩ ⟨32⟩ (len.toNat / 32) =
        setHelperEntryAw len := by
    simpa [hawEq] using
      longDataWordsLoopAw_setHelper_eq (len := len) hlenMax (len.toNat / 32) (by omega)
  refine ⟨k', C', ?_⟩
  simpa [hmemIdem, hawEq, hawLoop] using rd

theorem stringStoreLiteX_setWriteLongFrom1405TailAfterClearBase
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen wordTail : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hlong : ¬ len.toNat < 32)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (htailMod : len.toNat % 32 ≠ 0)
    (hlenAbi : len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart : payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hwordTail :
      wordTail = UInt256.ofNat (fromBytesBigEndian
        (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
          List.replicate
            (32 - ((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))).length)
            0)))
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (clearCurrentHashAw (setHelperEntryAw len)) ByteArray.empty τ k C) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
        (clearCurrentHashAw (setHelperEntryAw len)) ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner
            (longDataWordsForwardFrom I.codeOwner τ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
              (clearCurrentHashAw (setHelperEntryAw len))
              (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
              (len.toNat / 32))
            (longDataWordsLoopSlot clearCurrentBaseWord (len.toNat / 32))
            (longDataTailMaskedWord wordTail len))
          ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have hentryGe : 1 ≤ (setHelperEntryAw len).toNat := by
    have hge := setHelperEntryAw_ge5_of_u64 (len := len) hlenMax
    omega
  have hawEq : clearCurrentHashAw (setHelperEntryAw len) = setHelperEntryAw len :=
    clearCurrentHashAw_eq_self_of_ge1 hentryGe
  have hmemGe : 32 ≤ (setPaddedMem I.calldata len payloadStart).size := by
    have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
    rw [hsize]
    omega
  have hmemIdem :
      clearCurrentBaseMemFrom
          (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) =
        clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart) :=
    clearCurrentBaseMemFrom_idem hmemGe
  have hmloadTail :
      (if (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat ≥
            (clearCurrentBaseMemFrom
              (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))).size then
          ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        ((clearCurrentBaseMemFrom
            (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))).readWithPadding
          (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32))) =
        wordTail := by
    simpa [hmemIdem, hawEq, hwordTail] using
      longDataWordsLoopMload_setHelper_decoded_tail_word
        (I := I) (len := len) (payloadStart := payloadStart)
        hnz hlenMax hsrc htailMod hlenAbi hpayloadStart hoffMax
  refine permSplit_bind (
    stringStoreLiteX_setWriteLongFrom1405Tail
      (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
      (wordTail := wordTail) (awTail := clearCurrentHashAw (setHelperEntryAw len))
      (aw := clearCurrentHashAw (setHelperEntryAw len))
      (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (rdata := ByteArray.empty)
      hlong htailMod hreach
      (by
        intro i hi
        simpa [hawEq] using
          longDataWordsLoopMloadCost_setHelper_zero
            (len := len)
            hlenMax i hi)
      (by
        simpa [hawEq] using
          longDataWordsLoopTailMloadCost_setHelper_zero
            (len := len)
            hlenMax htailMod)
      hmloadTail
      (by
        simpa [hawEq] using
          longDataWordsLoopAw_setHelper_tail_mload_eq (len := len) hlenMax htailMod))
    fun _ hrd => ?_
  obtain ⟨k', C', rd⟩ := hrd
  refine ⟨k', C', ?_⟩
  simpa [hmemIdem, hawEq] using rd

/-- The `set` storage-write prefix from pc 1350: reload the new length from `mload(128)`, check
    it against the `uint64` bound and `SLOAD` the old header for the length decoder at 869. -/
theorem stringStoreLiteX_setReach869 {σ A I} {g : Sat256} {mem rdata : ByteArray}
    {aw len : UInt256} {R : List UInt256} {k C : ℕ}
    (h : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨1350⟩
      (⟨0⟩ :: ⟨128⟩ :: R) mem aw rdata σ k C)
    (h128 : memLoad ⟨128⟩ mem = len) (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hov : R.length + 8 ≤ 1024) :
    ∃ k' C', RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨869⟩
      (currentLengthHeaderWord σ I :: ⟨1394⟩ :: len :: ⟨0⟩ :: ⟨128⟩ :: R)
      mem (M aw ⟨128⟩ ⟨32⟩) rdata σ k' C' := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) h
  simp only [rd_block] at r1
  rw [h128] at r1
  have hgtMax : UInt256.gt len ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 from rfl]
    exact hlenMax
  exact stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by erw [hgtMax]; decide) r1

theorem stringStoreLiteX_setShortValidWriteLongReach1405
    {σ A I} {g : Sat256}
    {payloadStart len oldLen : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (holdLen :
      oldLen = UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩) :
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨1405⟩
        [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
          payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
        ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_setReach869 hreach
    (setPaddedMem_mload128_nonzero_u64 I.calldata len payloadStart hnz hlenMax hsrc) hlenMax
    (by rd_stack)
  rw [show M (setHelperEntryAw len) ⟨128⟩ ⟨32⟩ = setHelperEntryAw len from
    activeWordsMload128_eq_self (setHelperEntryAw_ge5_of_u64 (len := len) hlenMax)] at r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← holdLen] using hvalid
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem ⟨_, _, r1⟩
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← holdLen] at r2
  have hvalid0 : UInt256.sub ⟨0⟩ (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have holdNotGt31 : UInt256.gt oldLen ⟨31⟩ = ⟨0⟩ :=
    u256_gt31_eq_zero_of_lt32 (solidityShortBytesValid_lt32 hvalid0)
  exact ⟨_, _, stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1200_taken (by rd_stack) (by erw [holdNotGt31]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r2⟩

theorem stringStoreLiteX_setEmptyWriteLongValidToClearLoop {σ A I}
    {g : Sat256} {payloadStart len : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    ∃ k' C', RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1162⟩
      [clearCurrentBaseWord + ⟨0⟩,
        UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩,
        ⟨1272⟩, clearCurrentBaseWord + ⟨0⟩, ⟨0⟩,
        UInt256.div (len + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, len,
        ⟨0⟩, ⟨1405⟩, len, ⟨0⟩, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩,
        ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom currentLengthZeroReturnMem)
      (clearCurrentHashAw (UInt256.ofNat 6)) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_setReach869 hreach currentLengthZeroReturnMem_mload128
    (Nat.zero_le _) (by rd_stack)
  rw [show M (UInt256.ofNat 6) ⟨128⟩ ⟨32⟩ = UInt256.ofNat 6 by decide] at r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← hlen] using hvalid
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderLongValidMem ⟨_, _, r1⟩
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← hlen] at r2
  have hgt31 : UInt256.lt ⟨31⟩ len ≠ ⟨0⟩ :=
    solidityBytesLongValid_gt31 (header := currentLengthHeaderWord σ I) (len := len)
      hflag hvalid
  have hgt31One : UInt256.gt len ⟨31⟩ = ⟨1⟩ :=
    ult_eq_one_of_ne_zero hgt31
  have hgtNat : 31 < len.toNat := by
    simpa [show (⟨31⟩ : UInt256).toNat = 31 from by decide] using
      ult_ne_zero_toNat_lt hgt31
  have hgtLen0 : UInt256.gt len ⟨0⟩ = ⟨1⟩ :=
    ugt_one (a := len) (b := ⟨0⟩) (by
      have hpos : 0 < len.toNat := by omega
      simpa [show (⟨0⟩ : UInt256).toNat = 0 from by decide] using hpos)
  have r3 := stringStoreLite_block_1226 (by rd_stack) <|
    stringStoreLite_block_917 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1218 (by rd_stack) <|
    stringStoreLite_block_1210_fallthrough (by rd_stack) (by erw [hgtLen0]; decide) <|
    stringStoreLite_block_1200_fallthrough (by rd_stack) (by erw [hgt31One]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r2
  have r4 := stringStoreLite_block_1244_fallthrough (by rd_stack) (by decide) <|
    stringStoreLite_block_935 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1235 (by rd_stack) <|
    stringStoreLite_block_935 (by rd_stack) (by jump_dest) r3
  have r5 := stringStoreLite_block_1257 (by rd_stack) <| stringStoreLite_block_1254 (by rd_stack) r4
  simp only [rd_block] at r5
  rw [show keccakWord ⟨0⟩ (UInt256.ofNat 32)
      ((⟨0⟩ : UInt256).toByteArray.write 0 currentLengthZeroReturnMem (⟨0⟩ : UInt256).toNat 32) =
      clearCurrentBaseWord from clearCurrentBaseMemFrom_keccak currentLengthZeroReturnMem] at r5
  exact ⟨_, _, r5⟩

theorem stringStoreLiteX_setEmptyWriteLongValidWithLoopSchedule {σ A I}
    {g : Sat256} {payloadStart len : UInt256} {k C fuel : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i)
          (UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩)) = ⟨0⟩)
    (hdone :
      UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ fuel)
        (UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩) = ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom currentLengthZeroReturnMem)
        (clearCurrentHashAw (UInt256.ofNat 6)) ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (clearDataWordsForwardFrom I.codeOwner σ (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩ fuel)
          ⟨0⟩ ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have hloopStart := stringStoreLiteX_setEmptyWriteLongValidToClearLoop
    (g := g) (payloadStart := payloadStart) (len := len)
    hreach hflag hlen hvalid
  obtain ⟨_, _, rd1162⟩ := hloopStart
  have hentry : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1164⟩
      [⟨0⟩, clearCurrentBaseWord + ⟨0⟩,
        UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩,
        ⟨1272⟩, clearCurrentBaseWord + ⟨0⟩, ⟨0⟩,
        UInt256.div (len + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, len,
        ⟨0⟩, ⟨1405⟩, len, ⟨0⟩, ⟨0⟩, ⟨128⟩, ⟨261⟩,
        ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩,
        stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom currentLengthZeroReturnMem)
      (clearCurrentHashAw (UInt256.ofNat 6)) ByteArray.empty σ k C := by
    exact ⟨_, _, stringStoreLite_block_1162 (by rd_stack) rd1162⟩
  refine staticOr_bind (stringStoreLiteX_setClearDataWordsLoopGenerated
    (σinit := σ) (τ := σ) (idx := (⟨0⟩ : UInt256))
    (base := clearCurrentBaseWord + ⟨0⟩)
    (count := UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩)
    (ret := (⟨1272⟩ : UInt256))
    (rest := [clearCurrentBaseWord + ⟨0⟩, ⟨0⟩,
      UInt256.div (len + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, len,
      ⟨0⟩, ⟨1405⟩, len, ⟨0⟩, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩,
      ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I])
    (mem := clearCurrentBaseMemFrom currentLengthZeroReturnMem)
    (aw := clearCurrentHashAw (UInt256.ofNat 6)) (rdata := ByteArray.empty)
    (fuel := fuel)
    hentry hcontinue hdone (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)) fun hloop => ?_
  obtain ⟨_, _, rd1272⟩ := hloop
  have rd1405 := stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1277 (by rd_stack) <| stringStoreLite_block_1272 (by rd_stack) rd1272
  exact stringStoreLiteX_setEmptyWriteZeroFrom1405
    (g := g) (τ := clearDataWordsForwardFrom I.codeOwner σ
      (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩ fuel)
    (payloadStart := payloadStart) (len := len)
    rd1405

theorem stringStoreLiteX_setEmptyWriteLongValid {σ A I}
    {g : Sat256} {payloadStart len : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom currentLengthZeroReturnMem)
        (clearCurrentHashAw (UInt256.ofNat 6)) ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (clearDataWordsForwardFrom I.codeOwner σ (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩
            (UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩).toNat)
          ⟨0⟩ ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  let count := UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩
  have hcontinue : ∀ i, i < count.toNat →
      UInt256.isZero (UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i) count) = ⟨0⟩ := by
    intro i hi
    have hidx : (clearDataWordsLoopIndex ⟨0⟩ i).toNat = i := by
      rw [clearDataWordsLoopIndex_zero_ofNat]
      exact ulit_toNat' i (lt_trans hi count.val.isLt)
    have hlt : UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i) count = ⟨1⟩ :=
      ult_one (by simpa [hidx] using hi)
    rw [hlt]
    decide
  have hdone :
      UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ count.toNat) count = ⟨0⟩ := by
    rw [clearDataWordsLoopIndex_zero_ofNat, u256_ofNat_toNat count]
    exact ult_zero (a := count) (b := count) (Nat.le_refl _)
  simpa [count] using
    stringStoreLiteX_setEmptyWriteLongValidWithLoopSchedule
      (g := g) (payloadStart := payloadStart) (len := len) (fuel := count.toNat)
      hreach hflag hlen hvalid hcontinue hdone

theorem stringStoreLiteX_setShortNonemptyWriteLongValidToClearLoop
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256} {k C : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hshort : newLen.toNat < 32)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩) :
    ∃ k' C', RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1162⟩
      [clearCurrentBaseWord + ⟨0⟩,
        UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩,
        ⟨1272⟩, clearCurrentBaseWord + ⟨0⟩, ⟨0⟩,
        UInt256.div (oldLen + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, oldLen,
        newLen, ⟨1405⟩, oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
      (clearCurrentHashAw (setHelperEntryAw newLen)) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_setReach869 hreach
    (setPaddedMem_mload128_short_nonzero I.calldata newLen payloadStart hnz hshort hsrc)
    (by norm_num [ABI.solcMaxU64]; omega) (by rd_stack)
  rw [show M (setHelperEntryAw newLen) ⟨128⟩ ⟨32⟩ = setHelperEntryAw newLen by
    rw [setHelperEntryAw_eq_7_of_short_nonzero hnz hshort]; decide] at r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← holdLen] using hvalid
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderLongValidMem ⟨_, _, r1⟩
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← holdLen] at r2
  have hgt31 : UInt256.lt ⟨31⟩ oldLen ≠ ⟨0⟩ :=
    solidityBytesLongValid_gt31 (header := currentLengthHeaderWord σ I) (len := oldLen)
      hflag hvalid
  have hgt31One : UInt256.lt ⟨31⟩ oldLen = ⟨1⟩ :=
    ult_eq_one_of_ne_zero hgt31
  have hgtNat : 31 < oldLen.toNat := by
    simpa [show (⟨31⟩ : UInt256).toNat = 31 from by decide] using
      ult_ne_zero_toNat_lt hgt31
  have hgtOldNew : UInt256.gt oldLen newLen = ⟨1⟩ :=
    ugt_one (a := oldLen) (b := newLen) (by omega)
  have hnewLt32Word : UInt256.lt newLen ⟨32⟩ = ⟨1⟩ :=
    ult_one (by
      simpa [show (⟨32⟩ : UInt256).toNat = 32 from by decide] using hshort)
  have r3 := stringStoreLite_block_1226 (by rd_stack) <|
    stringStoreLite_block_917 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1218 (by rd_stack) <|
    stringStoreLite_block_1210_fallthrough (by rd_stack) (by erw [hgtOldNew]; decide) <|
    stringStoreLite_block_1200_fallthrough (by rd_stack) (by erw [show UInt256.gt oldLen (UInt256.ofNat 31) = ⟨1⟩ from hgt31One]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r2
  have r4 := stringStoreLite_block_935 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1235 (by rd_stack) <|
    stringStoreLite_block_935 (by rd_stack) (by jump_dest) r3
  have r5 := stringStoreLite_block_1257 (by rd_stack) <|
    stringStoreLite_block_1254 (by rd_stack) <|
    stringStoreLite_block_1244_fallthrough (by rd_stack) (by erw [hnewLt32Word]; decide) r4
  simp only [rd_block] at r5
  rw [show keccakWord ⟨0⟩ (UInt256.ofNat 32)
      ((⟨0⟩ : UInt256).toByteArray.write 0 (setPaddedMem I.calldata newLen payloadStart)
        (⟨0⟩ : UInt256).toNat 32) = clearCurrentBaseWord from
      clearCurrentBaseMemFrom_keccak (setPaddedMem I.calldata newLen payloadStart)] at r5
  exact ⟨_, _, r5⟩

theorem stringStoreLiteX_setLongNonemptyWriteLongValidToClearLoop
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256} {k C : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hlong : ¬ newLen.toNat < 32)
    (hlenMax : newLen.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩)
    (hgtOldNew : UInt256.gt oldLen newLen = ⟨1⟩) :
    ∃ k' C', RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1162⟩
      [clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
        UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
          (UInt256.div (newLen + ⟨31⟩) ⟨32⟩),
        ⟨1272⟩,
        clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
        UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
        UInt256.div (oldLen + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, oldLen,
        newLen, ⟨1405⟩, oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
      (clearCurrentHashAw (setHelperEntryAw newLen)) ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_setReach869 hreach
    (setPaddedMem_mload128_nonzero_u64 I.calldata newLen payloadStart hnz hlenMax hsrc) hlenMax
    (by rd_stack)
  rw [show M (setHelperEntryAw newLen) ⟨128⟩ ⟨32⟩ = setHelperEntryAw newLen from
    activeWordsMload128_eq_self (setHelperEntryAw_ge5_of_u64 (len := newLen) hlenMax)] at r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← holdLen] using hvalid
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderLongValidMem ⟨_, _, r1⟩
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← holdLen] at r2
  have hgt31 : UInt256.lt ⟨31⟩ oldLen ≠ ⟨0⟩ :=
    solidityBytesLongValid_gt31 (header := currentLengthHeaderWord σ I) (len := oldLen)
      hflag hvalid
  have hgt31One : UInt256.lt ⟨31⟩ oldLen = ⟨1⟩ :=
    ult_eq_one_of_ne_zero hgt31
  have hnewNotLt32 : UInt256.lt newLen ⟨32⟩ = ⟨0⟩ :=
    ult_zero (a := newLen) (b := ⟨32⟩) (by
      have hge : 32 ≤ newLen.toNat := Nat.le_of_not_gt hlong
      simpa [show (⟨32⟩ : UInt256).toNat = 32 from by decide] using hge)
  have r3 := stringStoreLite_block_1226 (by rd_stack) <|
    stringStoreLite_block_917 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1218 (by rd_stack) <|
    stringStoreLite_block_1210_fallthrough (by rd_stack) (by erw [hgtOldNew]; decide) <|
    stringStoreLite_block_1200_fallthrough (by rd_stack) (by erw [show UInt256.gt oldLen (UInt256.ofNat 31) = ⟨1⟩ from hgt31One]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r2
  have r4 := stringStoreLite_block_935 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1235 (by rd_stack) <|
    stringStoreLite_block_935 (by rd_stack) (by jump_dest) r3
  have r5 := stringStoreLite_block_1257 (by rd_stack) <|
    stringStoreLite_block_1244_taken (by rd_stack) (by erw [hnewNotLt32]; decide) r4
  simp only [rd_block] at r5
  rw [show keccakWord ⟨0⟩ (UInt256.ofNat 32)
      ((⟨0⟩ : UInt256).toByteArray.write 0 (setPaddedMem I.calldata newLen payloadStart)
        (⟨0⟩ : UInt256).toNat 32) = clearCurrentBaseWord from
      clearCurrentBaseMemFrom_keccak (setPaddedMem I.calldata newLen payloadStart)] at r5
  exact ⟨_, _, r5⟩

theorem stringStoreLiteX_setLongNonemptyWriteLongValidNoClearTo1405
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256} {k C : Nat}
    (hnz : newLen.toNat ≠ 0)
    (_hlong : ¬ newLen.toNat < 32)
    (hlenMax : newLen.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩)
    (hgtOldNew : UInt256.gt oldLen newLen = ⟨0⟩) :
    ∃ k' C', RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1405⟩
      [oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩,
        newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k' C' := by
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_setReach869 hreach
    (setPaddedMem_mload128_nonzero_u64 I.calldata newLen payloadStart hnz hlenMax hsrc) hlenMax
    (by rd_stack)
  rw [show M (setHelperEntryAw newLen) ⟨128⟩ ⟨32⟩ = setHelperEntryAw newLen from
    activeWordsMload128_eq_self (setHelperEntryAw_ge5_of_u64 (len := newLen) hlenMax)] at r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← holdLen] using hvalid
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderLongValidMem ⟨_, _, r1⟩
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← holdLen] at r2
  have hgt31 : UInt256.lt ⟨31⟩ oldLen ≠ ⟨0⟩ :=
    solidityBytesLongValid_gt31 (header := currentLengthHeaderWord σ I) (len := oldLen)
      hflag hvalid
  have hgt31One : UInt256.lt ⟨31⟩ oldLen = ⟨1⟩ :=
    ult_eq_one_of_ne_zero hgt31
  exact ⟨_, _, stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1277 (by rd_stack) <|
    stringStoreLite_block_1210_taken (by rd_stack) (by erw [hgtOldNew]; decide) <|
    stringStoreLite_block_1200_fallthrough (by rd_stack) (by erw [show UInt256.gt oldLen (UInt256.ofNat 31) = ⟨1⟩ from hgt31One]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r2⟩

theorem stringStoreLiteX_setLongNonemptyWriteLongValidClearTo1405WithLoopSchedule
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256}
    {k C fuel : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hlong : ¬ newLen.toNat < 32)
    (hlenMax : newLen.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩)
    (hgtOldNew : UInt256.gt oldLen newLen = ⟨1⟩)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i)
          (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
            (UInt256.div (newLen + ⟨31⟩) ⟨32⟩))) = ⟨0⟩)
    (hdone :
      UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ fuel)
        (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
          (UInt256.div (newLen + ⟨31⟩) ⟨32⟩)) = ⟨0⟩) :
    (∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨1405⟩
        [oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩,
          newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
        (clearCurrentHashAw (setHelperEntryAw newLen)) ByteArray.empty
        (clearDataWordsForwardFrom I.codeOwner σ
          (clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩)
          ⟨0⟩ fuel) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have hloopStart := stringStoreLiteX_setLongNonemptyWriteLongValidToClearLoop
    (g := g) (payloadStart := payloadStart) (newLen := newLen) (oldLen := oldLen)
    hnz hlong hlenMax hsrc hreach hflag holdLen hvalid hgtOldNew
  obtain ⟨_, _, rd1162⟩ := hloopStart
  have hentry : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1164⟩
      [⟨0⟩, clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
        UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
          (UInt256.div (newLen + ⟨31⟩) ⟨32⟩),
        ⟨1272⟩,
        clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
        UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
        UInt256.div (oldLen + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, oldLen,
        newLen, ⟨1405⟩, oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
      (clearCurrentHashAw (setHelperEntryAw newLen)) ByteArray.empty σ k C := by
    exact ⟨_, _, stringStoreLite_block_1162 (by rd_stack) rd1162⟩
  rcases stringStoreLiteX_setClearDataWordsLoopGenerated
    (σinit := σ) (τ := σ) (idx := (⟨0⟩ : UInt256))
    (base := clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩)
    (count := UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
      (UInt256.div (newLen + ⟨31⟩) ⟨32⟩))
    (ret := (⟨1272⟩ : UInt256))
    (rest := [clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
      UInt256.div (newLen + ⟨31⟩) ⟨32⟩,
      UInt256.div (oldLen + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, oldLen,
      newLen, ⟨1405⟩, oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
      ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I])
    (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
    (aw := clearCurrentHashAw (setHelperEntryAw newLen)) (rdata := ByteArray.empty)
    (fuel := fuel)
    hentry hcontinue hdone (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
    with ⟨_, _, rd1272⟩ | hst
  swap
  · exact Or.inr hst
  have rd1405 := stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1277 (by rd_stack) <| stringStoreLite_block_1272 (by rd_stack) rd1272
  exact Or.inl ⟨_, _, by simpa [rd_block] using rd1405⟩

theorem stringStoreLiteX_setLongNonemptyWriteLongValidClearTo1405
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256}
    {k C : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hlong : ¬ newLen.toNat < 32)
    (hlenMax : newLen.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩)
    (hgtOldNew : UInt256.gt oldLen newLen = ⟨1⟩) :
    (∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨1405⟩
        [oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩,
          newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
        (clearCurrentHashAw (setHelperEntryAw newLen)) ByteArray.empty
        (clearDataWordsForwardFrom I.codeOwner σ
          (clearCurrentBaseWord + UInt256.div (newLen + ⟨31⟩) ⟨32⟩)
          ⟨0⟩
          (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
            (UInt256.div (newLen + ⟨31⟩) ⟨32⟩)).toNat) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  let count := UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩)
    (UInt256.div (newLen + ⟨31⟩) ⟨32⟩)
  have hcontinue : ∀ i, i < count.toNat →
      UInt256.isZero (UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i) count) = ⟨0⟩ := by
    intro i hi
    have hidx : (clearDataWordsLoopIndex ⟨0⟩ i).toNat = i := by
      rw [clearDataWordsLoopIndex_zero_ofNat]
      exact ulit_toNat' i (lt_trans hi count.val.isLt)
    have hlt : UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i) count = ⟨1⟩ :=
      ult_one (by simpa [hidx] using hi)
    rw [hlt]
    decide
  have hdone :
      UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ count.toNat) count = ⟨0⟩ := by
    rw [clearDataWordsLoopIndex_zero_ofNat, u256_ofNat_toNat count]
    exact ult_zero (a := count) (b := count) (Nat.le_refl _)
  simpa [count] using
    stringStoreLiteX_setLongNonemptyWriteLongValidClearTo1405WithLoopSchedule
      (g := g) (payloadStart := payloadStart) (newLen := newLen) (oldLen := oldLen)
      (fuel := count.toNat)
      hnz hlong hlenMax hsrc hreach hflag holdLen hvalid hgtOldNew hcontinue hdone

theorem stringStoreLiteX_setWriteShortNonemptyFrom1405AfterClearBase
    {σinit A I} {g : Sat256} {τ : AccountMap}
    {payloadStart len oldLen : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (clearCurrentHashAw (setHelperEntryAw len))
      ByteArray.empty τ k C) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
        (setHelperPayloadAw len)
        ByteArray.empty
        (sstoreAccountMap I.codeOwner τ ⟨0⟩
          (setShortPackedHeader (setHelperPayloadWord I.calldata len payloadStart) len)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have hnotGt31 : UInt256.lt ⟨31⟩ len = ⟨0⟩ :=
    u256_gt31_eq_zero_of_lt32 hshort
  have hnonzero : len ≠ ⟨0⟩ := by
    intro hzero
    exact hnz (by rw [hzero]; rfl)
  have hlenNotZero : UInt256.isZero len = ⟨0⟩ :=
    isZero_eq_zero_of_ne hnonzero
  have hawEntry : setHelperEntryAw len = ⟨7⟩ :=
    setHelperEntryAw_eq_7_of_short_nonzero hnz hshort
  have hawHash : clearCurrentHashAw (setHelperEntryAw len) = ⟨7⟩ := by
    rw [hawEntry]
    decide
  have hawPayload : setHelperPayloadAw len = ⟨7⟩ :=
    setHelperPayloadAw_eq_7_of_short_nonzero hnz hshort
  have hclearSize :
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size =
        (setPaddedMem I.calldata len payloadStart).size := by
    exact clearCurrentBaseMemFrom_size_of_ge32
      (setPaddedMem I.calldata len payloadStart)
      (by
        have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort)
        rw [hsize]
        omega)
  have hread160 :
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).readWithPadding
          160 32 =
        (setPaddedMem I.calldata len payloadStart).readWithPadding 160 32 :=
    clearCurrentBaseMemFrom_setPaddedMem_read160_short_nonzero
      I.calldata len payloadStart hnz hshort hsrc
  have r1 := stringStoreLite_block_1405_fallthrough (by rd_stack)
    (by erw [show UInt256.gt len ⟨31⟩ = ⟨0⟩ from hnotGt31]; decide) hreach
  have r2 := stringStoreLite_block_1430 (by rd_stack) <|
    stringStoreLite_block_1423_fallthrough (by rd_stack) hlenNotZero r1
  have hmload :
      (if (⟨160⟩ : UInt256).toNat ≥
            (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size
 then
          ⟨0⟩
        else UInt256.ofNat
          (fromByteArrayBigEndian
            ((clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).readWithPadding
              (⟨160⟩ : UInt256).toNat 32))) =
        setHelperPayloadWord I.calldata len payloadStart := by
    rw [if_neg]
    · rw [show (⟨160⟩ : UInt256).toNat = 160 from by decide, hread160]
      exact (setHelperPayloadWord_eq_mload160_short_nonzero
        I.calldata len payloadStart hnz hshort hsrc).symm
    · rw [show (⟨160⟩ : UInt256).toNat = 160 from by decide, hclearSize]
      have hsize := setPaddedMem_size I.calldata len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [hsize]
      omega
  simp only [rd_block] at r2
  rw [show (⟨128⟩ : UInt256) + UInt256.ofNat 32 = ⟨160⟩ by decide,
    show memLoad ⟨160⟩ (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)) =
      setHelperPayloadWord I.calldata len payloadStart from hmload, hawHash,
    show M ⟨7⟩ ⟨160⟩ ⟨32⟩ = setHelperPayloadAw len by rw [hawPayload]; decide] at r2
  exact stringStoreLiteX_setWriteShortPackedFrom1436
    (g := g) (σinit := σinit) (τ := τ)
    (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
    (payloadWord := setHelperPayloadWord I.calldata len payloadStart)
    (aw := setHelperPayloadAw len) r2

theorem stringStoreLiteX_setShortNonemptyWriteLongValidWithLoopSchedule
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256}
    {k C fuel : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hshort : newLen.toNat < 32)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i)
          (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩)) = ⟨0⟩)
    (hdone :
      UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ fuel)
        (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩) = ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
        (setHelperPayloadAw newLen) ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (clearDataWordsForwardFrom I.codeOwner σ (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩ fuel)
          ⟨0⟩ (setShortPackedHeader
            (setHelperPayloadWord I.calldata newLen payloadStart) newLen)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have hloopStart := stringStoreLiteX_setShortNonemptyWriteLongValidToClearLoop
    (g := g) (payloadStart := payloadStart) (newLen := newLen) (oldLen := oldLen)
    hnz hshort hsrc hreach hflag holdLen hvalid
  obtain ⟨_, _, rd1162⟩ := hloopStart
  have hentry : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1164⟩
      [⟨0⟩, clearCurrentBaseWord + ⟨0⟩,
        UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩,
        ⟨1272⟩, clearCurrentBaseWord + ⟨0⟩, ⟨0⟩,
        UInt256.div (oldLen + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, oldLen,
        newLen, ⟨1405⟩, oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
      (clearCurrentHashAw (setHelperEntryAw newLen)) ByteArray.empty σ k C := by
    exact ⟨_, _, stringStoreLite_block_1162 (by rd_stack) rd1162⟩
  refine staticOr_bind (stringStoreLiteX_setClearDataWordsLoopGenerated
    (σinit := σ) (τ := σ) (idx := (⟨0⟩ : UInt256))
    (base := clearCurrentBaseWord + ⟨0⟩)
    (count := UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩)
    (ret := (⟨1272⟩ : UInt256))
    (rest := [clearCurrentBaseWord + ⟨0⟩, ⟨0⟩,
      UInt256.div (oldLen + ⟨31⟩) ⟨32⟩, clearCurrentBaseWord, ⟨0⟩, oldLen,
      newLen, ⟨1405⟩, oldLen, newLen, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
      ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I])
    (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
    (aw := clearCurrentHashAw (setHelperEntryAw newLen)) (rdata := ByteArray.empty)
    (fuel := fuel)
    hentry hcontinue hdone (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)) fun hloop => ?_
  obtain ⟨_, _, rd1272⟩ := hloop
  have rd1405 := stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1277 (by rd_stack) <| stringStoreLite_block_1272 (by rd_stack) rd1272
  exact stringStoreLiteX_setWriteShortNonemptyFrom1405AfterClearBase
    (g := g) (σinit := σ) (τ := clearDataWordsForwardFrom I.codeOwner σ
      (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩ fuel)
    (payloadStart := payloadStart) (len := newLen) (oldLen := oldLen)
    hnz hshort hsrc rd1405

theorem stringStoreLiteX_setShortNonemptyWriteLongValid
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256} {k C : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hshort : newLen.toNat < 32)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (clearCurrentBaseMemFrom (setPaddedMem I.calldata newLen payloadStart))
        (setHelperPayloadAw newLen) ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (clearDataWordsForwardFrom I.codeOwner σ (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩
            (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩).toNat)
          ⟨0⟩ (setShortPackedHeader
            (setHelperPayloadWord I.calldata newLen payloadStart) newLen)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  let count := UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩
  have hcontinue : ∀ i, i < count.toNat →
      UInt256.isZero (UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i) count) = ⟨0⟩ := by
    intro i hi
    have hidx : (clearDataWordsLoopIndex ⟨0⟩ i).toNat = i := by
      rw [clearDataWordsLoopIndex_zero_ofNat]
      exact ulit_toNat' i (lt_trans hi count.val.isLt)
    have hlt : UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ i) count = ⟨1⟩ :=
      ult_one (by simpa [hidx] using hi)
    rw [hlt]
    decide
  have hdone :
      UInt256.lt (clearDataWordsLoopIndex ⟨0⟩ count.toNat) count = ⟨0⟩ := by
    rw [clearDataWordsLoopIndex_zero_ofNat, u256_ofNat_toNat count]
    exact ult_zero (a := count) (b := count) (Nat.le_refl _)
  simpa [count] using
    stringStoreLiteX_setShortNonemptyWriteLongValidWithLoopSchedule
      (g := g) (payloadStart := payloadStart) (newLen := newLen) (oldLen := oldLen)
      (fuel := count.toNat)
      hnz hshort hsrc hreach hflag holdLen hvalid hcontinue hdone

theorem stringStoreLiteX_setShortNonemptyReturnFromWriteAfterClearBase
    {σ A I} {g : Sat256} {len payloadStart : UInt256} {σ' : AccountMap}
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨261⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
      (setHelperPayloadAw len) ByteArray.empty σ' k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ'
      (UInt256.toByteArray len) := by
  obtain ⟨_, _, rd261⟩ := hreach
  have haw : setHelperPayloadAw len = ⟨7⟩ :=
    setHelperPayloadAw_eq_7_of_short_nonzero hnz hshort
  have hfree : currentLengthFreePtr len = ⟨192⟩ :=
    currentLengthFreePtr_eq_192_of_short_nonzero
      (by
        intro hzero
        apply hnz
        rw [hzero]
        decide)
      hshort
  rw [← setShortReturnMemAfterClearBase_read192 I.calldata len payloadStart hnz hshort hsrc]
  exact stringStoreLiteX_setReturnFrom261 (freePtr := ⟨192⟩) rd261
    (clearCurrentBaseMemFrom_setPaddedMem_mload128_short_nonzero_payloadAw
      I.calldata len payloadStart hnz hshort hsrc)
    ((clearCurrentBaseMemFrom_setPaddedMem_mload64_short_nonzero
      I.calldata len payloadStart hnz hshort hsrc).trans hfree)
    ((setShortReturnMemAfterClearBase_mload64 I.calldata len payloadStart hnz hshort hsrc).trans
      hfree)

theorem stringStoreLiteX_setShortNonemptyLongValidReturn
    {σ A I} {g : Sat256} {payloadStart newLen oldLen : UInt256} {k C : Nat}
    (hnz : newLen.toNat ≠ 0)
    (hshort : newLen.toNat < 32)
    (hsrc : payloadStart.toNat + newLen.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, newLen, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata newLen payloadStart) (setHelperEntryAw newLen)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (holdLen : oldLen = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩) :
    (I.perm = true ∧
    RDret fork stringStoreLiteBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner
        (clearDataWordsForwardFrom I.codeOwner σ (clearCurrentBaseWord + ⟨0⟩) ⟨0⟩
          (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩).toNat)
        ⟨0⟩ (setShortPackedHeader
          (setHelperPayloadWord I.calldata newLen payloadStart) newLen))
      (UInt256.toByteArray newLen)) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  exact permSplit_bind (stringStoreLiteX_setShortNonemptyWriteLongValid
    (g := g) (payloadStart := payloadStart) (newLen := newLen) (oldLen := oldLen)
    hnz hshort hsrc hreach hflag holdLen hvalid)
    fun _ hwriteReach => stringStoreLiteX_setShortNonemptyReturnFromWriteAfterClearBase
      (payloadStart := payloadStart) (len := newLen) hnz hshort hsrc hwriteReach

theorem clearDataWordsForwardFrom_succ_last
    {owner : AccountAddress} {τ : AccountMap} :
    ∀ (i fuel : Nat),
      clearDataWordsForwardFrom owner τ (bytesLikeDataBase ⟨0⟩)
          (UInt256.ofNat i) (fuel + 1) =
        sstoreAccountMap owner
          (clearDataWordsForwardFrom owner τ (bytesLikeDataBase ⟨0⟩)
            (UInt256.ofNat i) fuel)
          (bytesLikeDataBase ⟨0⟩ + UInt256.ofNat (i + fuel)) ⟨0⟩ :=
  Reasoning.Theory.clearDataWordsForwardFrom_succ_last (base := bytesLikeDataBase ⟨0⟩)

theorem clearDataWordsForwardFrom_shift_current
    {owner : AccountAddress} {σ : AccountMap} :
    ∀ (offset : Nat) (idx : UInt256) (fuel : Nat),
      offset + fuel < 2 ^ 251 →
      clearDataWordsForwardFrom owner σ
          (bytesLikeDataBase ⟨0⟩ + UInt256.ofNat offset) idx fuel =
        clearDataWordsForwardFrom owner σ
          (bytesLikeDataBase ⟨0⟩) (UInt256.ofNat offset + idx) fuel :=
  Reasoning.Theory.clearDataWordsForwardFrom_shift_ofNat (base := bytesLikeDataBase ⟨0⟩)

theorem clearDataWordsForwardFrom_shift_clearCurrentBase
    {owner : AccountAddress} {σ : AccountMap}
    (offset fuel : Nat)
    (hbound : offset + fuel < 2 ^ 251) :
    clearDataWordsForwardFrom owner σ
        (clearCurrentBaseWord + UInt256.ofNat offset) (UInt256.ofNat 0) fuel =
      clearDataWordsForwardFrom owner σ
        (bytesLikeDataBase ⟨0⟩) (UInt256.ofNat offset) fuel := by
  have hshift := clearDataWordsForwardFrom_shift_current
    (owner := owner) (σ := σ)
    offset (UInt256.ofNat 0) fuel hbound
  have hbase :
      clearCurrentBaseWord + UInt256.ofNat offset =
        bytesLikeDataBase ⟨0⟩ + UInt256.ofNat offset := by
    rw [clearCurrentBaseWord_eq_solidityBytesDataBaseSlot]
    rfl
  have hidx : UInt256.ofNat offset + UInt256.ofNat 0 = UInt256.ofNat offset := by
    simpa using! uint256_add_zero_right (UInt256.ofNat offset)
  simpa [hbase, hidx] using hshift

theorem clearSolidityBytesDataWordsFrom_double_current_accountMap
    (evm : EVM.State) (oldFuel newFuel : Nat) :
    (clearSolidityBytesDataWordsFrom
        (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0 oldFuel)
        ⟨0⟩ 0 newFuel).accountMap =
      clearDataWordsForwardFrom evm.executionEnv.codeOwner
        (clearDataWordsForwardFrom evm.executionEnv.codeOwner evm.accountMap
          (bytesLikeDataBase ⟨0⟩) (UInt256.ofNat 0) oldFuel)
        (bytesLikeDataBase ⟨0⟩) (UInt256.ofNat 0) newFuel := by
  calc
    (clearSolidityBytesDataWordsFrom
        (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0 oldFuel)
        ⟨0⟩ 0 newFuel).accountMap =
      clearDataWordsForwardFrom
        (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0 oldFuel).executionEnv.codeOwner
        (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0 oldFuel).accountMap
        (solidityBytesDataBaseSlot ⟨0⟩) (UInt256.ofNat 0) newFuel := by
        simpa using
          clearSolidityBytesDataWordsFrom_accountMap
            (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0 oldFuel) ⟨0⟩ 0 newFuel
    _ =
      clearDataWordsForwardFrom evm.executionEnv.codeOwner
        (clearDataWordsForwardFrom evm.executionEnv.codeOwner evm.accountMap
          (bytesLikeDataBase ⟨0⟩) (UInt256.ofNat 0) oldFuel)
        (bytesLikeDataBase ⟨0⟩) (UInt256.ofNat 0) newFuel := by
        rw [clearSolidityBytesDataWordsFrom_executionEnv]
        rw [clearSolidityBytesDataWordsFrom_accountMap]
        simp [bytesLikeDataBase, solidityBytesDataBaseSlot]

theorem longDataWordsForwardFrom_tail_zero_comm
    {owner : AccountAddress} {mem : ByteArray} :
    ∀ {τ : AccountMap} {i fuel : Nat} {aw : UInt256},
      i + fuel < 2 ^ 251 →
      longDataWordsForwardFrom owner
          (sstoreAccountMap owner τ
            (bytesLikeDataBase ⟨0⟩ + UInt256.ofNat (i + fuel)) ⟨0⟩)
          (clearCurrentBaseWord + UInt256.ofNat i)
          (UInt256.ofNat (32 * (i + 1))) ⟨128⟩ aw mem fuel =
        sstoreAccountMap owner
          (longDataWordsForwardFrom owner τ
            (clearCurrentBaseWord + UInt256.ofNat i)
            (UInt256.ofNat (32 * (i + 1))) ⟨128⟩ aw mem fuel)
          (bytesLikeDataBase ⟨0⟩ + UInt256.ofNat (i + fuel)) ⟨0⟩
  | τ, i, 0, aw, _hbound => by
      simp [longDataWordsForwardFrom]
  | τ, i, fuel + 1, aw, hbound => by
      let slot := bytesLikeDataBase ⟨0⟩ + UInt256.ofNat i
      let tailSlot := bytesLikeDataBase ⟨0⟩ + UInt256.ofNat (i + fuel + 1)
      let stride := UInt256.ofNat (32 * (i + 1))
      let word := longDataWordsLoopWord mem ⟨128⟩ stride 0
      let awNext := UInt256.ofNat (MachineState.M aw.toNat (⟨128⟩ + stride).toNat 32)
      have hslot_ne_tail : slot ≠ tailSlot := by
        dsimp [slot, tailSlot]
        have hi : i < 2 ^ 251 := by omega
        have htail : i + fuel + 1 < 2 ^ 251 := by omega
        exact currentDataSlot_ofNat_ne hi htail (by omega)
      have hcomm :
          sstoreAccountMap owner
              (sstoreAccountMap owner τ tailSlot ⟨0⟩) slot word =
            sstoreAccountMap owner
              (sstoreAccountMap owner τ slot word) tailSlot ⟨0⟩ := by
        exact (sstoreAccountMap_comm τ owner slot word tailSlot ⟨0⟩
          hslot_ne_tail).symm
      have hcong :
          longDataWordsForwardFrom owner
              (sstoreAccountMap owner
                (sstoreAccountMap owner τ tailSlot ⟨0⟩) slot word)
              (clearCurrentBaseWord + UInt256.ofNat (i + 1))
              (UInt256.ofNat (32 * (i + 2))) ⟨128⟩ awNext mem fuel =
            longDataWordsForwardFrom owner
              (sstoreAccountMap owner
                (sstoreAccountMap owner τ slot word) tailSlot ⟨0⟩)
              (clearCurrentBaseWord + UInt256.ofNat (i + 1))
              (UInt256.ofNat (32 * (i + 2))) ⟨128⟩ awNext mem fuel := by
        simpa [slot, tailSlot, stride, word, awNext] using
          congrArg (fun accounts => longDataWordsForwardFrom owner accounts
            (clearCurrentBaseWord + UInt256.ofNat (i + 1))
            (UInt256.ofNat (32 * (i + 2))) ⟨128⟩ awNext mem fuel) hcomm
      have ih := longDataWordsForwardFrom_tail_zero_comm
        (owner := owner) (mem := mem)
        (τ := sstoreAccountMap owner τ slot word) (i := i + 1)
        (fuel := fuel) (aw := awNext) (by omega)
      have hih :
          longDataWordsForwardFrom owner
              (sstoreAccountMap owner
                (sstoreAccountMap owner τ slot word) tailSlot ⟨0⟩)
              (clearCurrentBaseWord + UInt256.ofNat (i + 1))
              (UInt256.ofNat (32 * (i + 2))) ⟨128⟩ awNext mem fuel =
            sstoreAccountMap owner
              (longDataWordsForwardFrom owner
                (sstoreAccountMap owner τ slot word)
                (clearCurrentBaseWord + UInt256.ofNat (i + 1))
                (UInt256.ofNat (32 * (i + 2))) ⟨128⟩ awNext mem fuel)
              tailSlot ⟨0⟩ := by
        simpa [tailSlot, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
      have htail := Eq.trans hcong hih
      simpa [longDataWordsForwardFrom, slot, tailSlot, stride, word, awNext,
        clearCurrentBaseWord_eq_solidityBytesDataBaseSlot, solidityBytesDataBaseSlot,
        bytesLikeDataBase, u256_base_one_add_ofNat, u256_stride32_succ_ofNat,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

theorem stringStoreLiteX_setEmptyReturnFromWriteLongMem {σ A I}
    {g : Sat256} {payloadStart : UInt256} {σ' : AccountMap}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨261⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom currentLengthZeroReturnMem) (UInt256.ofNat 6)
      ByteArray.empty σ' k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ'
      (UInt256.toByteArray ⟨0⟩) := by
  obtain ⟨_, _, rd261⟩ := hreach
  rw [← setEmptyReturnMemLong_read160]
  exact stringStoreLiteX_setReturnFrom261 (freePtr := ⟨160⟩) rd261
    clearCurrentBaseMemFrom_currentLengthZeroReturnMem_mload128
    clearCurrentBaseMemFrom_currentLengthZeroReturnMem_mload64
    setEmptyReturnMemLong_mload64

theorem stringStoreLiteSetShortNonemptyLongValidRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode)
    (hsize : I.calldata.size < UInt256.size)
        (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat))
    (hnewShort :
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32)
    (hnonzero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) ≠ ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
        ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_some (I := I)
    hsz36 hhi hsizeSign hoffMax hlenWord hlenMax hpayload
  let len : UInt256 :=
    uInt256OfByteArray
      (I.calldata.readBytes
        ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  let oldLen : UInt256 := UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let evmStele1 := Stele.EVM.storageStore
    (clearSolidityBytesDataWordsFrom evmStele0 ⟨0⟩ 0 ((oldLen.toNat + 31) / 32))
    (clearSolidityBytesDataWordsFrom evmStele0 ⟨0⟩ 0
      ((oldLen.toNat + 31) / 32)).executionEnv.codeOwner
    ⟨0⟩ (solidityShortBytesWord (setDecodedValueBytes I))
  have hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) := by
    simpa [len] using calldataLengthWord_eq_abi I.calldata hoffMax
  have hshort : len.toNat < 32 := by
    rw [hlenAbi]
    exact hnewShort
  have hnz : len.toNat ≠ 0 := by
    intro hz
    apply hnonzero
    apply u256_inj
    simpa [len] using hz
  have hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size := by
    dsimp [payloadStart]
    rw [hlenAbi, calldataPayloadStart_toNat I.calldata hoffMax]
    have hle := calldataPayloadStartLen_le_of_payload I.calldata hlenWord hpayload
    omega
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_of_abi I.calldata hoffMax hlenMax
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero_of_payload I.calldata hsize hoffMax hlenWord hlenMax hpayload
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A)
    (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz36 hhi hsize hsel hoffMax hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [len, payloadStart] using rd175₀
  obtain ⟨_, _, rd1350⟩ :=
    stringStoreLiteX_setReachStorageWriteMem (payloadStart := payloadStart) (len := len) rd175
  have hsplit := stringStoreLiteX_setShortNonemptyLongValidReturn
    (oldLen := oldLen) hnz hshort hsrc rd1350 hflag rfl
    (by simpa [oldLen] using hvalid)
  have hload :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hvalueSizeShort : (setDecodedValueBytes I).size < 32 := by
    rw [setDecodedValueBytes_size hpayload]
    simpa [hlenAbi] using hshort
  have hwrite :
      stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] }
        .string (.bytes (setDecodedValueBytes I)) evmStele0 = .ok evmStele1 := by
    have hwrite₀ := writeCurrentShortFromLongPrepared (evm := evmStele0)
      (header := currentLengthHeaderWord σ I) (len := oldLen)
      (value := setDecodedValueBytes I)
      hvalueSizeShort hload hflag rfl (by simpa [oldLen] using hvalid)
    simpa only [evmStele1] using! hwrite₀
  have hretEnc :
      returnEquiv (UInt256.toByteArray len) (some [.int (setDecodedValueBytes I).size])
        [(.elem (.int (.uint ⟨256, by decide⟩)))] := by
    have hlenSize : len.toNat = (setDecodedValueBytes I).size := by
      rw [setDecodedValueBytes_size hpayload, hlenAbi]
    simpa only [hlenSize] using! returnEquiv_of_encode (uint256ReturnEncoding len)
  have hheaderEq :
      setShortPackedHeader (setHelperPayloadWord I.calldata len payloadStart) len =
        solidityShortBytesWord (setDecodedValueBytes I) :=
    setShortPackedHeader_eq_solidityShortBytesWord (I := I) (len := len)
      (payloadStart := payloadStart) hlenAbi rfl hoffMax hnz hshort hsrc hpayload
  have holdLenLt : oldLen.toNat < 2 ^ 255 :=
    u256_div2_toNat_lt_sign
      (header := currentLengthHeaderWord σ I) rfl
  have hdivNat :
      (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩).toNat =
        (oldLen.toNat + 31) / 32 := by
    have hadd : (oldLen + (⟨31⟩ : UInt256)).toNat = oldLen.toNat + 31 := by
      rw [uadd_toNat, show (⟨31⟩ : UInt256).toNat = 31 from by decide]
      exact Nat.mod_eq_of_lt (by
        have hsize' : (2 : Nat) ^ 255 + 31 < UInt256.size := by
          norm_num [UInt256.size]
        nlinarith)
    rw [udiv_toNat, hadd, show (⟨32⟩ : UInt256).toNat = 32 from by decide]
  have hcountNat :
      (UInt256.sub (UInt256.div (oldLen + ⟨31⟩) ⟨32⟩) ⟨0⟩).toNat =
        (oldLen.toNat + 31) / 32 := by
    rw [uint256_sub_zero_right]
    exact hdivNat
  have hcountBound : (oldLen.toNat + 31) / 32 < 2 ^ 251 := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 32 * (2 : Nat) ^ 251 = 2 ^ 256 := by norm_num [pow_succ]
    rw [hpow]
    have hgap : (2 : Nat) ^ 255 + 31 < 2 ^ 256 := by norm_num
    omega
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
  exact setRuntimeOfWriteAccountMapEq (hperm := by assumption) hcode hwv (permSplit_true hperm hsplit) hd hdec hwrite
    (by
      simp [evmStele1, evmStele0, clearSolidityBytesDataWordsFrom_accountMap,
        clearSolidityBytesDataWordsFrom_executionEnv, storageStore_accountMap, initState, hcountNat,
        clearCurrentBaseWord_eq_solidityBytesDataBaseSlot, uint256_add_zero_right,
        hheaderEq]
      rfl)
    hretEnc

theorem stringStoreLiteSetEmptyLongValidRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenZero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
        ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let len : UInt256 := UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩
  let evmStele1 := Stele.EVM.storageStore
    (clearSolidityBytesDataWordsFrom evmStele0 ⟨0⟩ 0 ((len.toNat + 31) / 32))
    (clearSolidityBytesDataWordsFrom evmStele0 ⟨0⟩ 0
      ((len.toNat + 31) / 32)).executionEnv.codeOwner
    ⟨0⟩ ⟨0⟩
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hlenLt : len.toNat < 2 ^ 255 :=
    u256_div2_toNat_lt_sign
      (header := currentLengthHeaderWord σ I) rfl
  have hdivNat :
      (UInt256.div (len + ⟨31⟩) ⟨32⟩).toNat = (len.toNat + 31) / 32 := by
    have hadd : (len + (⟨31⟩ : UInt256)).toNat = len.toNat + 31 := by
      rw [uadd_toNat, show (⟨31⟩ : UInt256).toNat = 31 from by decide]
      exact Nat.mod_eq_of_lt (by
        have hsize' : (2 : Nat) ^ 255 + 31 < UInt256.size := by
          norm_num [UInt256.size]
        nlinarith)
    rw [udiv_toNat, hadd, show (⟨32⟩ : UInt256).toNat = 32 from by decide]
  have hcountNat :
      (UInt256.sub (UInt256.div (len + ⟨31⟩) ⟨32⟩) ⟨0⟩).toNat =
        (len.toNat + 31) / 32 := by
    rw [uint256_sub_zero_right]
    exact hdivNat
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hlenZeroAbi :
      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩ := by
    rw [← calldataLengthWord_eq_abi I.calldata hoffMax]
    exact hlenZero
  have hdec := decodeCalldata_set_empty (I := I) hsz36 hhi hsizeSign hoffMax hlenWord hlenZeroAbi
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_zero I.calldata hlenZero
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero I.calldata hsize hoffMax hlenWord hlenZero
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [payloadStart, hlenZero] using rd175₀
  obtain ⟨_, _, rd1350⟩ := stringStoreLiteX_setEmptyReachStorageWrite
    (payloadStart := payloadStart) rd175
  have hsplit := permSplit_bind (stringStoreLiteX_setEmptyWriteLongValid
    (g := Sat256.ofUInt256 g) (payloadStart := payloadStart) (len := len)
    rd1350 hflag rfl (by simpa [len] using hvalid))
    fun _ hwriteEvm => stringStoreLiteX_setEmptyReturnFromWriteLongMem
      (g := Sat256.ofUInt256 g) (payloadStart := payloadStart)
      (by simpa [clearCurrentHashAw6] using hwriteEvm)
  have hload :
      Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hloadBytes :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simpa [evmStele0, initState] using hload
  have hshortEmpty : solidityShortBytesWord ByteArray.empty = ⟨0⟩ := by
    rw [solidityShortBytesWord, empty_readWithPadding_word_zero]
    rfl
  have hwrite :
      stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] }
        .string (.bytes ByteArray.empty) evmStele0 = .ok evmStele1 := by
    have hwrite₀ := writeCurrentShortFromLongPrepared (evm := evmStele0)
      (header := currentLengthHeaderWord σ I) (len := len) (value := ByteArray.empty)
      (by decide) hloadBytes hflag rfl (by simpa [len] using hvalid)
    simpa only [evmStele1, hshortEmpty] using! hwrite₀
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
  exact setRuntimeOfWriteAccountMapEq (hperm := by assumption) hcode hwv (permSplit_true hperm hsplit) hd hdec hwrite
    (by
      simp [evmStele1, evmStele0, clearSolidityBytesDataWordsFrom_accountMap,
        clearSolidityBytesDataWordsFrom_executionEnv, storageStore_accountMap, initState, hcountNat,
        clearCurrentBaseWord_eq_solidityBytesDataBaseSlot, uint256_add_zero_right]
      rfl)
    (returnEquiv_of_encode (uint256ReturnEncoding (⟨0⟩ : UInt256)))

end StringStoreLite
