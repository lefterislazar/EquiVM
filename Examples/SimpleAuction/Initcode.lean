import Examples.SimpleAuction.Spec
import Stele.Semantics
import Ethereum.Semantics
import Examples.SimpleAuction.Bytecode
import Examples.SimpleAuction.CreationBytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-! ## Constructor/initcode bytecode

For constructor-equivalence we use a compact straight-line initcode, following `CtorStore`: it
copies the ABI-encoded constructor arguments appended by `selfDeployment`, stores
`beneficiaryAddress` in slot 0 using solc's packed address layout, stores checked
`block.timestamp + biddingTime` in slot 1, and then returns the deployed runtime above.  The
checked-add overflow path cleanly reverts.
-/

/-- Constructor prefix; the deployed runtime starts at byte offset 115: the bytes of
    `creation.hex`, listed with their disassembly in `CreationBytecode.lean`.

    `CALLVALUE` guard (revert at pc 6, continue at the `JUMPDEST` at pc 9); `CODECOPY` the
    `beneficiaryAddress` ABI word (at byte 1194) to memory 0, `MLOAD` it and `SSTORE` it into the
    low 160 bits of slot 0; `CODECOPY` the `biddingTime` ABI word (at byte 1162) to memory 0 and
    revert at pc 111 if `block.timestamp + biddingTime` overflows, else `SSTORE` the sum to slot 1;
    `CODECOPY` the 1047-byte runtime from offset 115 to memory 0 and `RETURN` it. -/
abbrev simpleAuctionCtorPrefix : ByteArray := simpleAuctionCreationBytecode

/-- Pure creation/initcode for `SimpleAuction`, without appended constructor ABI arguments. -/
def simpleAuctionInitcode : ByteArray := simpleAuctionCtorPrefix ++ simpleAuctionBytecode
