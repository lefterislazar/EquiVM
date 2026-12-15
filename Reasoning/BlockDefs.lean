import Ethereum.Semantics

/-!
# BlockDefs — unfolding generated block summaries

`scripts/generate_rd_blocks.py` names the final stack and memory of each block summary by a
`def` (`<prefix>_block_<pc>_stack`, `…_memory`) and tags it `@[rd_block]`.  Chaining two
summaries needs the stack length of the first one's result; `rd_stack` unfolds those
definitions and closes the bound.
-/

/-- Simp set holding the final-stack and final-memory definitions of generated block summaries. -/
register_simp_attr rd_block

/-- Discharge the `hstack` bound of a generated block summary whose input stack is the output
of earlier summaries. -/
macro "rd_stack" : tactic =>
  `(tactic| first
    | (simp only [List.length_cons, List.length_nil]; omega)
    | (simp only [rd_block, List.length_cons, List.length_nil]; omega)
    | omega)
