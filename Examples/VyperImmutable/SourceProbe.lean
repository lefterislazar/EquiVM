import Examples.VyperImmutable.RuntimeBlocks_001
import Examples.VyperImmutable.ImmutableCode

/-!
# Probe: an immutable read through the generated summaries

`matches_limit(x)` copies the `LIMIT` slot of the appended immutable section to memory 0, compares
it with `x` and returns the result (the generated summary `immutable_block_106`).  Over the
runtime with the word suffix `immutableLayout.suffixWords w`, the copy is the MSTORE of
`w "LIMIT"` (`immutableCopyWord_LIMIT`), so the summary returns `x == w "LIMIT"`.
-/

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Reasoning.Theory Reasoning.Reach Reasoning.VyperImmutables

namespace Examples.VyperImmutable

variable {fork : Fork}

theorem immutableMatchesLimitReturn (hF : Fork.dencun ≤ fork) {w : String → U256}
    {msg : Message fork} {g : Nat} {e0 : Evm fork Nat} {mem rdata : ByteArray}
    {st : TransactionState} {C : Nat} {R : List U256} (hstack : R.length + 3 ≤ 1024)
    (hmod : mem.size % 32 = 0)
    (h : RD fork (immutableBytecode ++ immutableLayout.suffixWords w) msg g e0 106 R mem rdata st
      C) :
    RDret fork msg e0 st (wordBytes (equal (loadWord msg.data 4 32) (w "LIMIT"))) := by
  have hcopy : memoryWrite (grow mem [((0 : U256), (32 : U256))]) 0
      ⟨(bufferRead (immutableBytecode ++ immutableLayout.suffixWords w) 175 32).toArray⟩ =
      writeWord mem 0 (w "LIMIT") :=
    immutableCopyWord_LIMIT w mem 0
  refine immutableBlocks.immutable_block_106 hF hstack (m114 := w "LIMIT") ?_ ?_
    (size_wordBytes _) h
  · rw [hcopy]; exact holds_writeWord hmod 0 _
  · rw [hcopy]; exact holds_writeWord (size_writeWord_mod hmod 0 _) 64 _

end Examples.VyperImmutable
