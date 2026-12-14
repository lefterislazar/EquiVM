import Examples.TinyImmutable.Constructor
import Examples.TinyImmutable.Owner
import Examples.TinyImmutable.Quote
import Examples.TinyImmutable.Scale
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.RefineNat
import Stele.Refine

/-!
# TinyImmutable correctness

The contract refines its spec in the immutable-aware sense (`contractRefinementNat`): every
deployment returns solc's runtime template patched with the words of the immutables the
constructor set (`immutableLayout.deployed`), and that code refines the spec run with those
immutables.  The runtime half is proved for every valuation `v` (`tinyImmutableCorrect`); the
constructor passes on that its immutables are well typed (`immutablesFit`).
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open TinyImmutable.Immutables

namespace TinyImmutable

variable {fork : Fork}

/-- With call value, every transition reverts at its non-payable check. -/
theorem tinyNonPayable (v : TinyImmutables) {msg : Message fork} {state : TransactionState}
    {substate : Substate} {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}
    (h : RDrev fork msg (startFrame msg state substate g)) (hwv : msg.value ≠ 0) :
    runtimeRefinementFor fork config contract msg state substate g held (immStore v) := by
  by_cases hdisp : dispatchMsg contract msg.data = none
  · exact h.reEquivNoDispatch hdisp
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
    have htmem : t ∈ contract.transitions := by
      rw [dispatchMsg_eq_dispatchList contract msg.data] at ht
      exact dispatchList_some_mem ht
    by_cases hdec : config.externalABI.decodeCalldata? (t.params.map Param.name)
        (transitionSignature t).paramTypes msg.data = none
    · exact h.reEquivDecodingFailed ht hdec
    · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
      simp only [contract, transitions, List.mem_cons, List.not_mem_nil, or_false] at htmem
      exact h.reEquivExecutionRevert ht hca
        (by rcases htmem with rfl | rfl | rfl <;> exact bodyReverts_nonPayable hwv)

/-- **Runtime refinement** for every valuation of the immutables, at every supported fork, at the
    meter `Nat`. -/
theorem tinyImmutableCorrect (v : TinyImmutables) :
    runtimeRefinementNat config (deployedRuntime v) contract (immStore v) := by
  refine runtimeRefinementNatOn.intro fun fork hF msg state substate g held hcode hsize => ?_
  have hg : g ≤ msg.gas := held
  have hcode' := hcode.trans (deployedRuntime_eq v)
  by_cases hwv : msg.value = 0
  · by_cases hshort : msg.data.size < 4
    · exact (tinyBlocksX_short hF (state := state) (substate := substate) hcode' hg hwv hshort)
        |>.reEquivNoDispatch (tinyDispatch_none_short hshort)
    rw [Nat.not_lt] at hshort
    cases howner : (ownerSelBytes == msg.data.extract 0 4)
    · cases hquote : (quoteSelBytes == msg.data.extract 0 4)
      · cases hscale : (scaleSelBytes == msg.data.extract 0 4)
        · exact (tinyBlocksX_noMatch hF (state := state) (substate := substate) hcode' hg hwv
            hshort hsize howner hquote hscale).reEquivNoDispatch
            (tinyDispatch_none_nomatch howner hquote hscale)
        · exact tinyScaleBodyCore hF v hcode hsize hwv howner hquote hscale
      · exact tinyQuoteBodyCore hF v hcode hsize hwv howner hquote
    · exact tinyOwnerBodyCore hF v hcode hsize hwv howner
  · exact tinyNonPayable v (tinyBlocksX_callvalue_ne hF hcode' hg hwv) hwv

/-- Runtime refinement of the code deployed with any well-typed immutables store. -/
theorem tinyImmutableRuntimeCorrect (imms : Store) (hfit : immutablesFit contract imms) :
    runtimeRefinementNat config (immutableLayout.deployed tinyImmutableBytecode imms) contract
      (restrictImmutables contract imms) := by
  obtain ⟨v, hv⟩ := restrictImmutables_of_fit hfit
  rw [← Reasoning.Immutables.Layout.deployed_restrict immutableLayout_keys, hv]
  exact tinyImmutableCorrect v

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime code it
    deploys for the immutables it set. -/
theorem tinyImmutableContractCorrect :
    contractRefinementNat config tinyImmutableInitcode contract :=
  contractRefinementWFNat.of_runtime tinyImmutableConstructorCorrect
    fun imms hfit => tinyImmutableRuntimeCorrect imms hfit

end TinyImmutable
