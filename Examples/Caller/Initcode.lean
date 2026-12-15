import Examples.Caller.Spec
import Stele.Semantics
import Ethereum.Semantics
import Examples.Caller.Bytecode
import Examples.Caller.CreationBytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal empty-constructor initcode that copies and returns `callerBytecode`: the bytes of
    `creation.hex`, listed with their disassembly in `CreationBytecode.lean`, followed by the
    runtime. -/
def callerInitcode : ByteArray :=
  callerCreationBytecode ++ callerBytecode
