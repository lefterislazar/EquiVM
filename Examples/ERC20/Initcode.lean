import Examples.ERC20.Spec
import Stele.Semantics
import Ethereum.Semantics
import Examples.ERC20.Bytecode
import Examples.ERC20.CreationBytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-! ## Constructor/initcode bytecode

For constructor-equivalence we use compact straight-line initcode, following `CtorStore` and
`SimpleAuction`: it enforces the nonpayable constructor guard, copies the appended ABI
`initialSupply` word, writes `balanceOf[msg.sender]`, writes `totalSupply`, and returns the deployed
runtime above.
-/

/-- Constructor prefix; the deployed runtime starts at byte offset 55: the bytes of
    `creation.hex`, listed with their disassembly in `CreationBytecode.lean`.

    `CALLVALUE` guard (revert at pc 6, continue at the `JUMPDEST` at pc 9); store the free-memory
    pointer; `CODECOPY` the `initialSupply` ABI word (at byte 2763, after the runtime) to memory
    `0x40` and `MLOAD` it; `SSTORE` it to `balanceOf[msg.sender]` (hash of `caller` and slot `0`)
    and to `totalSupply` (slot `2`); `CODECOPY` the 2708-byte runtime from offset 55 to memory 0
    and `RETURN` it. -/
abbrev erc20CtorPrefix : ByteArray := erc20CreationBytecode

/-- Pure creation/initcode for `ERC20`, without appended constructor ABI arguments. -/
def erc20Initcode : ByteArray := erc20CtorPrefix ++ erc20Bytecode
