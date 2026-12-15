import Examples.VyperERC20.Spec
import Examples.ERC20.Bytecode
import Stele.Semantics
import Ethereum.Semantics
import Examples.VyperERC20.Bytecode
import Examples.VyperERC20.CreationBytecode

/-! The initcode: the constructor of `creation.hex` followed by the runtime. -/

open Stele Ethereum Ethereum.EVM

/--
`vyper --no-bytecode-metadata -f bytecode Examples/VyperERC20/ERC20.vy`
without appended constructor ABI arguments.
-/
def vyperERC20Initcode : ByteArray :=
  vyperERC20CreationBytecode ++ vyperERC20Bytecode
