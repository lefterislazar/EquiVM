import Examples.CtorStore.Spec
import Ethereum.Semantics
import Reasoning.Initcode
import Examples.CtorStore.Bytecode
import Examples.CtorStore.CreationBytecode
import Reasoning.JumpDest

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM Reasoning.Theory

/-- Pure creation/initcode for `CtorStore`, without appended constructor ABI arguments: the
    bytes of `creation.hex`, listed with their disassembly in `CreationBytecode.lean`. -/
abbrev ctorStoreInitcode : ByteArray := ctorStoreCreationBytecode

/-- The `JUMPDEST` positions of the pure `ctorStoreInitcode`. -/
@[valid_jumps] theorem ctorStoreInitcodeValidJumps :
    Ethereum.EVM.D_J ctorStoreInitcode 0 = #[]
  := by decide +kernel
