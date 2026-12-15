import Examples.BlindAuction.Spec
import Stele.Semantics
import Ethereum.Semantics
import Examples.BlindAuction.Bytecode
import Examples.BlindAuction.CreationBytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-! ## Constructor/initcode bytecode

For constructor-equivalence we use compact straight-line initcode, following `SimpleAuction`: it
enforces the nonpayable constructor guard, copies the appended ABI words, stores
`beneficiaryAddress`, stores checked `block.timestamp + biddingTime`, stores checked
`biddingEnd + revealTime`, and returns the deployed runtime above.
-/

/-- Constructor prefix; the deployed runtime starts at byte offset 146: the bytes of
    `creation.hex`, listed with their disassembly in `CreationBytecode.lean`.

    `CALLVALUE` guard (revert at pc 6, continue at the `JUMPDEST` at pc 9); `CODECOPY` the
    `beneficiaryAddress` ABI word (at byte 2347) to memory 0, `MLOAD` it and `SSTORE` it into the
    low 160 bits of slot 0; `CODECOPY` the `biddingTime` ABI word (at byte 2283) to memory 0 and
    jump to the revert at pc 142 if `block.timestamp + biddingTime` overflows, else `SSTORE` the
    sum to slot 1; `CODECOPY` the `revealTime` ABI word (at byte 2315) and likewise check
    `biddingEnd + revealTime` and `SSTORE` it to slot 2; `CODECOPY` the 2137-byte runtime from
    offset 146 to memory 0 and `RETURN` it. -/
abbrev blindAuctionCtorPrefix : ByteArray := blindAuctionCreationBytecode

/-- Pure creation/initcode for `BlindAuction`, without appended constructor ABI arguments. -/
def blindAuctionInitcode : ByteArray := blindAuctionCtorPrefix ++ blindAuctionBytecode
