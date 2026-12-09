import Benchmarks.LeanXMSS.Fallback
import Stele.Refine

/-!
# LeanXmssVerifier correctness capstone

Thin top-level: the bytecode has no selector dispatch, so the runtime refinement is the
refinement of the `fallback` (`Fallback.lean`).

There is no whole-contract theorem (`contractRefinement`): `ethereum/sys-asm` has no creation
code for the `leanxmss_test` wrapper (`bytecode/leanxmss_test/` holds `main.hex` only), so there
is no constructor to refine.  The specification's empty constructor is never run.

This file is written by hand in the shape `scripts/proof_skeleton.py` gives a capstone; the
generated one states the constructor and contract theorems, which need creation code.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace Benchmarks.LeanXMSS

set_option maxRecDepth 2000000

theorem leanXmssVerifierCorrect :
    runtimeRefinement config leanXmssVerifierBytecode contract := by
  refine ⟨fun fork _hfork σ σ₀ g A I hcode hsize ↦ ?_⟩
  exact leanXmssVerifierFallbackBody hcode hsize

end Benchmarks.LeanXMSS
