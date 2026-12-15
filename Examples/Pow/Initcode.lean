import Examples.Pow.Spec
import Stele.Semantics
import Ethereum.Semantics
import Examples.Pow.Bytecode
import Examples.Pow.CreationBytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal empty-constructor initcode that copies and returns `powBytecode`: the bytes of
    `creation.hex`, listed with their disassembly in `CreationBytecode.lean`, followed by the
    runtime. -/
def powInitcode : ByteArray :=
  powCreationBytecode ++ powBytecode
