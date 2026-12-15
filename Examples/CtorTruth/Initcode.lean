import Examples.CtorTruth.Spec
import Stele.Semantics
import Ethereum.Semantics
import Reasoning.Initcode
import Examples.CtorTruth.Bytecode
import Examples.CtorTruth.CreationBytecode
import Reasoning.JumpDest

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM Reasoning.Theory

/-- Pure creation/initcode for `CtorTruth`, without appended constructor ABI arguments: the
    bytes of `creation.hex`, listed with their disassembly in `CreationBytecode.lean`. -/
abbrev ctorTruthInitcode : ByteArray := ctorTruthCreationBytecode

/-- The `JUMPDEST` positions of `ctorTruthInitcode`. -/
@[valid_jumps] theorem ctorTruthInitcodeValidJumps :
    Ethereum.EVM.D_J ctorTruthInitcode 0
      = #[⟨29⟩, ⟨53⟩, ⟨57⟩, ⟨63⟩, ⟨74⟩, ⟨83⟩, ⟨91⟩, ⟨102⟩, ⟨109⟩,
          ⟨115⟩, ⟨132⟩]
  := by decide +kernel
