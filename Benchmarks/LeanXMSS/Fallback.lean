import Benchmarks.LeanXMSS.Dispatch

/-!
# LeanXmssVerifier `fallback`

The contract's only entry point: the bytecode has no selector dispatch, so every message runs
the verifier on the raw calldata (`publicKey ‖ message ‖ signature`, 1966 bytes).

This file is written by hand in the shape of a `scripts/proof_skeleton.py` function stub: the
generator has no stub for a `fallback`.  The Stele dispatch facts are proved; the body theorem
is the stub the proving session closes (`HANDOFF.md`).

pc ranges (`LeanXmssVerifier.report.md`): the size check `0..8`, the digest `9..122`, the
codeword check `123..209`, the buffers of the chain steps `210..260`, the 18 passes of 4 chains
`261..594`, the leaf `595..603`, the path `604..677`, the root check `678..689`, `RETURN` of the
word `1` at `690..697`, `REVERT` at `698..701`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace Benchmarks.LeanXMSS

set_option maxRecDepth 2000000

/-- The `fallback`, the contract's only entry point. -/
def fallbackTransition : TransitionDecl := contract.fallback.getD default

/-! ## Stele dispatch: every message reaches the `fallback` -/

theorem fallback_eq : contract.fallback = some fallbackTransition := by rfl

theorem selectorDispatch_none (cd : ByteArray) : selectorDispatchMsg contract cd = none := by rfl

theorem receiveDispatch_none (cd : ByteArray) : receiveDispatchMsg contract cd = none := by
  simp [receiveDispatchMsg, contract, Syntax.contractSyntax]

theorem dispatch_fallback (cd : ByteArray) : dispatchMsg contract cd = some fallbackTransition := by
  simp [dispatchMsg, selectorDispatch_none, receiveDispatch_none, fallback_eq]

/-- The `fallback` takes the whole calldata as `input`. -/
theorem fallbackCallargs_eq (cd : ByteArray) :
    fallbackCallargs cd fallbackTransition.params = some ((∅ : Store).insert "input" (.bytes cd)) := by
  rfl

/-- The `fallback` returns raw bytes: the word `1`, not an ABI-encoded `bytes`. -/
theorem fallbackReturnConvention_eq :
    fallbackReturnConvention fallbackTransition = some .rawBytes := by rfl

/-! ## The body -/

/-- The `fallback`: the theorem `Correct.lean` routes every message to. -/
theorem leanXmssVerifierFallbackBody {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanXmssVerifierBytecode) (hsize : I.calldata.size < UInt256.size) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  sorry

end Benchmarks.LeanXMSS
