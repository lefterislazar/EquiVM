import EVM.Types
import ABI.Types
import ABI.Encode
import Stele.Value
import Stele.Storage

namespace Stele

open EthLib.Base
open EthLib.Execution.Evm (wordBytes)
open ABI

/-! Shared Solidity storage-layout primitives. Compile-time layout generation lives in `Stele.MetaSolidityLayout`. -/

def elemTypeSoliditySize (t : ElemType) : Fin 33 :=
  match t with
  | .bool => 1
  | .address => 20
  | .int it => intTypeSize it
  | .fixed ft => fixedTypeSize ft
  | .bytes n => ⟨n+1, by omega⟩
  | .function => 24

def checkBytesPacked (slot : U256) (state : SlotMap) : Bool :=
  let slot := state.load slot
  (slot.toNat % 2) == 0

def solidityBytesDataBaseSlot (baseSlot : U256) : U256 :=
  EthLib.Execution.Evm.keccak (wordBytes baseSlot)

def solidityBytesDataSlot (baseSlot : U256) (wordIndex : Nat) : U256 :=
  solidityBytesDataBaseSlot baseSlot + BitVec.ofNat 256 wordIndex

/-- ABI-encode constructor arguments and append them to the pure initialization bytecode. -/
def genSolidityConstructorDeployment (params : List Param) (pureInit : ByteArray) (values : List Value) : Option ByteArray := do
  let args ← ABI.encodeABIValues? (params.map Param.ty) values
  pureInit ++ args.toByteArray

end Stele
