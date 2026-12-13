import EVM.Types
import Stele.Value
import Stele.Result
import EthLib.Execution.State.Tracker
import EthLib.Execution.Evm.Instructions.Keccak

/-!
# The storage that Stele reads and writes

A storage backend acts on one account's storage, a `SlotMap`: the packed load and store of a value
at some bytes of a slot, and the backend interface, are stated over it.  `OwnStorage` takes the
map of an account out of EthLib's `TransactionState` and puts it back.

Stele's storage accesses do not record the reads of EIP-7928: a slot can occur more often in a
specification than the bytecode reads it.
-/

namespace Stele

open ABI EthLib.Base
open EthLib.Execution.State (TransactionState)

/-! ## One account's storage

A backend reads and writes one account's storage only: a map from keys to words, EthLib's
`Std.ExtTreeMap Bytes32 U256`.  The semantics hands it the executing account's map (`ownStorage`,
`ownTransient`) and writes the result back (`setOwnStorage`, `setOwnTransient`), so a backend
cannot read or change anything else. -/

/-- A storage map: one account's persistent or transient storage.  A key with no entry holds 0. -/
abbrev SlotMap := Std.ExtTreeMap Bytes32 U256

namespace SlotMap

/-- The word at a slot, zero if absent (`SLOAD`/`TLOAD`). -/
def load (s : SlotMap) (slot : U256) : U256 := s.getD (U256.toBeBytes slot) 0

/-- Write the word at a slot (`SSTORE`/`TSTORE`); zero removes the key, so a map holds no zero. -/
def store (s : SlotMap) (slot value : U256) : SlotMap :=
  if value = 0 then s.erase (U256.toBeBytes slot) else s.insert (U256.toBeBytes slot) value

/-- `words` over `base`: the words of `words` where it has one, those of `base` elsewhere. -/
def overlay (base words : SlotMap) : SlotMap := base.insertMany words.toList

end SlotMap

namespace OwnStorage

/-- The persistent storage of `address`, as the transaction sees it: the state before the block,
then the block's wipe and writes, then the transaction's wipe and writes; without the zeros. -/
def ownStorage (tx : TransactionState) (address : Address) : SlotMap :=
  let pre : SlotMap :=
    if address ∈ tx.parent.storageClears then ∅
    else tx.parent.preState.storage.getD address ∅
  let block := pre.overlay (tx.parent.storageWrites.getD address ∅)
  let base : SlotMap := if address ∈ tx.storageClears then ∅ else block
  (base.overlay (tx.storageWrites.getD address ∅)).filter fun _ word => word != 0

/-- Make `storage` the persistent storage of `address`: the transaction writes each key whose
word changes, and no other. -/
def setOwnStorage (tx : TransactionState) (address : Address) (storage : SlotMap) :
    TransactionState :=
  let old := ownStorage tx address
  let keys := old.keys ++ storage.keys
  let changed := keys.filter fun key => storage.getD key 0 != old.getD key 0
  { tx with
    storageWrites := tx.storageWrites.insert address
      (changed.foldl (fun writes key => writes.insert key (storage.getD key 0))
        (tx.storageWrites.getD address ∅)) }

/-- The transient storage of `address`. -/
def ownTransient (tx : TransactionState) (address : Address) : SlotMap :=
  tx.transientStorage.getD address ∅

/-- Make `storage` the transient storage of `address`. -/
def setOwnTransient (tx : TransactionState) (address : Address) (storage : SlotMap) :
    TransactionState :=
  { tx with transientStorage := tx.transientStorage.insert address storage }

end OwnStorage

/-- The word that the 32 bytes of `bytes` from `start` write big-endian, with zeros past its end. -/
def wordAt (bytes : ByteArray) (start : Nat) : U256 :=
  BitVec.ofNat 256 (ByteOrder.ofBE ((bytes.toList.drop start ++ List.replicate 32 0).take 32))

/-- The 32 big-endian bytes of a word. -/
def wordBytes (w : U256) : ByteArray := bytesOfVector (U256.toBeBytes w)

structure StorageLoc where
  slot    : U256      -- storage slot in which item is stored
  offset  : Fin 32        -- offset within that slot in bytes
  size    : Fin 33        -- size within that slot in bytes
  hbound  : offset.val + size.val - 1 < 32
                          -- proof that we are withing slot bounds
  bitOffset : Option (Fin 8) := .none -- offset within byte in bits; Needed for packed bytes
  type    : ElemType      -- A value to be loaded from storage must be a primitive
  deriving Repr


/-- The value at `loc`: the bytes `loc.offset` to `loc.offset + loc.size - 1` of its slot,
counted from the least significant byte, shifted right by `loc.bitOffset` bits if it has one. -/
def storageLocLoad (self : SlotMap) (loc : StorageLoc) : Value :=
  let slot := self.load loc.slot
  let word : U256 :=
    BitVec.ofNat 256 ((slot.toNat / 2 ^ (8 * loc.offset.val)) % 2 ^ (8 * loc.size.val))
  match loc.bitOffset with
  | .some bo => wordToElem loc.type (word >>> bo.val)
  | .none => wordToElem loc.type word

/-- The word to write at a location with a bit offset: the value above the `bitOffset` low bits
that the slot already holds there. -/
def storageLocWriteWord (slot : U256) (startByte : Nat)
    (bitOffset : Option (Fin 8)) (valueWord : U256) : U256 :=
  match bitOffset with
  | .none => valueWord
  | .some bo =>
      let lowBits := 2 ^ bo.val
      let previousLowBits := (slot.toNat / 2 ^ (8 * startByte)) % lowBits
      BitVec.ofNat 256 (valueWord.toNat * lowBits + previousLowBits)

/-- `slot` with its bytes `start` to `start + size - 1`, counted from the least significant byte,
replaced by the `size` low bytes of `w`. -/
def replaceBytes (slot w : U256) (start size : Nat) : U256 :=
  BitVec.ofNat 256
    (slot.toNat % 2 ^ (8 * start)
      + w.toNat % 2 ^ (8 * size) * 2 ^ (8 * start)
      + slot.toNat / 2 ^ (8 * (start + size)) * 2 ^ (8 * (start + size)))

/-- Store `value` at `loc`, leaving the other bytes of its slot as they are.

It fails on a value that is not a word. -/
def storageLocStore (self : SlotMap) (loc : StorageLoc) (value : Value) : Option SlotMap := do
  let slot := self.load loc.slot
  let valueWord <- valueToWord value
  let writeWord := storageLocWriteWord slot loc.offset.val loc.bitOffset valueWord
  some (self.store loc.slot (replaceBytes slot writeWord loc.offset.val loc.size.val))

/-- Where a storage reference lives. This is a pure function of the reference: anything whose
    physical position depends on the current state (the short/long encoding of Solidity bytes)
    is left symbolic here and resolved by the backend. -/
inductive StorageAddr where
  /-- A primitive value at fixed bits of a fixed slot. -/
  | leaf : StorageLoc -> StorageAddr
  /-- The header slot of a dynamically-sized value (dynamic array length, bytes/string header). -/
  | anchor : U256 -> StorageAddr
  /-- The `index`-th byte of the bytes/string value whose header is at slot `header`. -/
  | byte : (header : U256) -> (index : Nat) -> StorageAddr
  deriving Repr

/-- Locate a storage reference. Representation-sensitive operations, including Solidity
    bytes and strings, belong to `StorageBackend` rather than this locator. -/
abbrev StorageLayout := EvaledStorageRef -> Option StorageAddr

/-- Storage operations selected by a configuration. `locate?` is for proofs and diagnostics;
    execution uses the operations themselves. -/
structure StorageBackend where
  read : EvaledStorageRef -> StorageType -> SlotMap -> EvalResult Value
  write : EvaledStorageRef -> StorageType -> Value -> SlotMap -> EvalResult SlotMap
  clear : EvaledStorageRef -> StorageType -> SlotMap -> EvalResult SlotMap
  length : EvaledStorageRef -> StorageType -> SlotMap -> EvalResult Nat
  push : EvaledStorageRef -> StorageType -> Option Value -> SlotMap -> EvalResult SlotMap
  pop : EvaledStorageRef -> StorageType -> SlotMap -> EvalResult SlotMap
  locate? : StorageLayout := fun _ => none

/-- No storage declarations are configured. Accesses report an invalid storage reference. -/
def StorageBackend.empty : StorageBackend where
  read := fun _ _ _ ↦ .error .storageError
  write := fun _ _ _ _ ↦ .error .storageError
  clear := fun _ _ _ ↦ .error .storageError
  length := fun _ _ _ ↦ .error .storageError
  push := fun _ _ _ _ ↦ .error .storageError
  pop := fun _ _ _ ↦ .error .storageError


def intTypeSize (t : IntType) : Fin 33 :=
  match t with
  | .uint ⟨bw,hbw⟩ => ⟨bw/8, by apply Nat.lt_succ_of_le; apply Nat.div_le_of_le_mul; simp; omega⟩
  | .sint ⟨bw,hbw⟩ => ⟨bw/8, by apply Nat.lt_succ_of_le; apply Nat.div_le_of_le_mul; simp; omega⟩

def fixedTypeSize (t : FixedType) : Fin 33 :=
  match t with
  | .ufixed ⟨bw,hbw⟩ _ => ⟨bw/8, by apply Nat.lt_succ_of_le; apply Nat.div_le_of_le_mul; simp; omega⟩
  | .fixed ⟨bw,hbw⟩ _ => ⟨bw/8,  by apply Nat.lt_succ_of_le; apply Nat.div_le_of_le_mul; simp; omega⟩
