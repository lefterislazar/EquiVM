import EthLib.Base.U256
import EthLib.Base.Address
import EthLib.Base.ByteOrder

/-!
# Numbers of fixed width

EquiVM takes the words, addresses and bytes of the EVM from EthLib, under EthLib's own names:
`U256`, `Address`, `Bytes32`, `ByteArray`, and the conversions `BitVec.ofNat 256`,
`U256.fromSigned`, `U256.toSigned`, `U256.toBeBytes`, `U256.fromBeBytes`, `Address.toU256` and
`toAddressMasked`.  An address literal is `toAddressMasked (BitVec.ofNat 256 n)`.

This file adds only what EthLib does not have: the moduli and the unsigned numbers of a given
width that the ABI uses.
-/

namespace EVM

def twoPow (n : Nat) : Nat := 2 ^ n
def wordModulus : Nat := twoPow 256
def addressModulus : Nat := twoPow 160
def signBit : Nat := twoPow 255

/-- An unsigned number of `bits` bits. -/
abbrev UIntN (bits : Nat) := Fin (twoPow bits)

/-- `n` modulo `2 ^ bits`. -/
def uintN (bits n : Nat) : UIntN bits :=
  ⟨n % twoPow bits, Nat.mod_lt _ (by unfold twoPow; exact Nat.pow_pos (by decide : 0 < 2))⟩

end EVM
