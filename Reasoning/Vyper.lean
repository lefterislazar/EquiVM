import Reasoning.MemCascade
import Reasoning.Storage
import Reasoning.SteleBody
import Stele.VyperStorage

/-!
# Vyper storage and mapping-hash bridges

Vyper hashes a mapping's base slot before its key: the slot of `mapping[key]` is
`keccak (wordBytes baseSlot ++ wordBytes key)` (`Stele.vyperMappingSlot`).  The lemmas below
connect the two `MSTORE`s and the `KECCAK256` of a Vyper trace to it, either as the value
`RD.keccak256` pushes or as the `Holds`/`keccak` pair `RD.keccakHolds` asks for.
Scalar leaves use the configured storage layout and the backend-neutral helpers in
`Reasoning.SteleBody`.
-/

open ABI EthLib.Base EthLib.Execution.Evm Stele
open EthLib.Execution.Evm.Logic (Holds)
open Reasoning.Reach (grow)

namespace Reasoning.Theory

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The hash of the Vyper preimage `baseSlot ++ key` is the Stele mapping slot. -/
theorem vyperMappingSlot_hash (baseSlot : U256) (key : KeyValue) :
    keccak (wordBytes baseSlot ++ wordBytes (keyValueToWord key)) =
      vyperMappingSlot baseSlot key := rfl

/-- Address-key version for traces that already hold a canonical address as an EVM word. -/
theorem vyperMappingSlot_hash_address (baseSlot key : U256) (hcanon : key.toNat < 2 ^ 160) :
    keccak (wordBytes baseSlot ++ wordBytes key) =
      vyperMappingSlot baseSlot (.address (toAddressMasked key)) := by
  rw [← vyperMappingSlot_hash, keyValueToWord_address_of_canonical key hcanon]

/-- A held 64-byte preimage at 0 is what `KECCAK256(0, 64)` hashes. -/
private theorem keccak_read0_64_of_holds {mem bytes : ByteArray} (h : Holds mem 0 bytes)
    (hsz : bytes.size = 64) :
    keccak (memoryReadBytes (grow mem [(0, 64)]) (0 : U256).toNat (64 : U256).toNat) =
      keccak bytes := by
  have hle := h.1
  rw [hsz] at hle
  rw [grow_of_le (by simpa using hle)]
  have := h.2
  rw [hsz] at this
  simp [this]

/-- The scratch memory with the base slot at 0 and the key at 32 holds the Vyper preimage. -/
theorem holds_twoWordHashMem_vyper (baseSlot : U256) (key : KeyValue) {mem : ByteArray}
    (hmod : mem.size % 32 = 0) :
    Holds (twoWordHashMem baseSlot (keyValueToWord key) mem) 0
      (wordBytes baseSlot ++ wordBytes (keyValueToWord key)) :=
  holds_twoWordHashMem hmod

/-- `KECCAK256(0, 64)` of the scratch memory with the base slot at 0 and the key at 32 is the
    Vyper mapping slot. -/
theorem twoWordHashMem_vyperMappingSlot (baseSlot : U256) (key : KeyValue) {mem : ByteArray}
    (hmod : mem.size % 32 = 0) :
    keccak (memoryReadBytes (grow (twoWordHashMem baseSlot (keyValueToWord key) mem) [(0, 64)])
      (0 : U256).toNat (64 : U256).toNat) = vyperMappingSlot baseSlot key :=
  keccak_read0_64_of_holds (holds_twoWordHashMem_vyper baseSlot key hmod) (by simp)

/-- Vyper traces commonly write the key at byte 32 before writing the base slot at byte 0:
    the memory holds the Vyper preimage. -/
theorem holds_writeWord_key_base_vyper (baseSlot : U256) (key : KeyValue) {mem : ByteArray}
    (hmod : mem.size % 32 = 0) :
    Holds (writeWord (writeWord mem 32 (keyValueToWord key)) 0 baseSlot) 0
      (wordBytes baseSlot ++ wordBytes (keyValueToWord key)) :=
  holds_writeWord_slot_key hmod

/-- `KECCAK256(0, 64)` after writing the key at 32, then the base slot at 0, is the Vyper
    mapping slot. -/
theorem wordAt0Mem_wordAt32Mem_vyperMappingSlot (baseSlot : U256) (key : KeyValue)
    {mem : ByteArray} (hmod : mem.size % 32 = 0) :
    keccak (memoryReadBytes
      (grow (writeWord (writeWord mem 32 (keyValueToWord key)) 0 baseSlot) [(0, 64)])
      (0 : U256).toNat (64 : U256).toNat) = vyperMappingSlot baseSlot key :=
  keccak_read0_64_of_holds (holds_writeWord_key_base_vyper baseSlot key hmod) (by simp)

/-- Read a scalar leaf through the Vyper backend after validating its reference path. -/
theorem evalExpr_storage_vyper_scalar {cfg : Config} {layout : StorageLayout}
    {bounds : VyperBounds} {stele : Frame} {evm : Evm fork Meter} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc}
    (hbase : stele.locals.get? slot.base = none)
    (her : evalStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.storage er = some (.elem t))
    (hbackend : cfg.storageBackend = vyperStorageBackend layout bounds)
    (hcheck : vyperCheckRef? layout bounds (ownStorage evm) er = .ok ())
    (hloc : layout er = some (.leaf loc)) :
    evalExpr? cfg stele evm (.storage slot) = .ok (storageLocLoad (ownStorage evm) loc) := by
  apply evalExpr_storage_scalar_of_read hbase her hty
  rw [hbackend]
  simp [vyperStorageBackend, hcheck, vyperReadRaw?, vyperLeafLoc?, hloc,
    EvalResult.bind, EvalResult.ofOption, bind, pure]

/-- Write an integer scalar through the Vyper backend. -/
theorem assignStorageRef_storage_vyper_scalar {cfg : Config} {layout : StorageLayout}
    {bounds : VyperBounds} {stele : Frame} {evm evm' : Evm fork Meter}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType}
    {loc : StorageLoc} {n : Int}
    (hbase : stele.locals.get? slot.base = none)
    (her : evalStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.storage er = some ty)
    (hbackend : cfg.storageBackend = vyperStorageBackend layout bounds)
    (hcheck : vyperCheckRef? layout bounds (ownStorage evm) er = .ok ())
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore (ownStorage evm) loc (.int n)).map (setOwnStorage evm) =
      some evm') :
    assignStorageRef? cfg stele evm .storage slot (.int n) = .ok (stele, evm') := by
  cases hs : storageLocStore (ownStorage evm) loc (.int n) with
  | none => rw [hs] at hstore; cases hstore
  | some s' =>
      rw [hs] at hstore
      cases hstore
      apply assignStorageRef_storage_of_write hbase her hty
      rw [hbackend]
      rcases hleaf with ⟨t, rfl⟩ | ⟨name, rfl⟩
      · simp [vyperStorageBackend, hcheck, vyperWriteRaw?, vyperLeafLoc?, hloc,
          hs, EvalResult.bind, EvalResult.ofOption, bind]
      · simp [vyperStorageBackend, hcheck, vyperWriteRaw?, vyperLeafLoc?, hloc,
          hs, EvalResult.bind, EvalResult.ofOption, bind]

/-- Full-word uint256 read through the Vyper backend. -/
theorem evalExpr_storage_vyper_uint256_backend {cfg : Config} {layout : StorageLayout}
    {bounds : VyperBounds} {stele : Frame} {evm : Evm fork Meter} {slot : StorageRef}
    {er : EvaledStorageRef} {physicalSlot : U256}
    (hbase : stele.locals.get? slot.base = none)
    (her : evalStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.storage er =
      some (.elem (.int (.uint ⟨256, by decide⟩))))
    (hbackend : cfg.storageBackend = vyperStorageBackend layout bounds)
    (hcheck : vyperCheckRef? layout bounds (ownStorage evm) er = .ok ())
    (hloc : layout er = some (.leaf (vyperUint256Loc physicalSlot))) :
    evalExpr? cfg stele evm (.storage slot) =
      .ok (.int (Int.ofNat ((ownStorage evm).load physicalSlot).toNat)) := by
  have hread := evalExpr_storage_vyper_scalar hbase her hty hbackend hcheck hloc
  have hlocEq : vyperUint256Loc physicalSlot = uint256Loc physicalSlot := rfl
  rw [hlocEq, storageLocLoad_uint256] at hread
  exact hread

end Reasoning.Theory
