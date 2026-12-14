import Examples.VyperImmutable.ImmutableCode

open Stele EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Reasoning.VyperImmutables

namespace Examples.VyperImmutable

private def sampleImmutables : Store :=
  ((∅ : Store).insert "OWNER" (.address (toAddressMasked 1)))
    |>.insert "LIMIT" (.int 7)
    |>.insert "TAG" (.fixedBytes ⟨3, by decide⟩ [0xde, 0xad, 0xbe, 0xef])

#guard immutableLayout.suffix? sampleImmutables =
  some (wordBytes 1 ++ wordBytes 7 ++
    ByteArray.mk (#[0xde, 0xad, 0xbe, 0xef] ++ Array.replicate 28 0))

#guard immutableLayout.suffixWords (wordsOf sampleImmutables) =
  (immutableLayout.suffix? sampleImmutables).getD (zeroBytes immutableLayout.size)

#guard (deployedRuntime sampleImmutables).size = immutableBytecode.size + 96

-- a CODECOPY of the section to 64 leaves `TAG` at 64 + 64
#guard memoryReadBytes
    (memoryWrite (grow .empty [((64 : U256), (96 : U256))]) 64
      ⟨(bufferRead (deployedRuntime sampleImmutables) immutableBytecode.size 96).toArray⟩) 128 32 =
  ByteArray.mk (#[0xde, 0xad, 0xbe, 0xef] ++ Array.replicate 28 0)

end Examples.VyperImmutable
