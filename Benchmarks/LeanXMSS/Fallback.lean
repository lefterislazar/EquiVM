import Benchmarks.LeanXMSS.Dispatch
import Benchmarks.LeanXMSS.SourceVerify
import Benchmarks.LeanXMSS.TracePath

/-!
# LeanXmssVerifier `fallback`

The contract's only entry point: the bytecode has no selector dispatch, so every message runs
the verifier on the raw calldata (`publicKey ‖ message ‖ signature`, 1966 bytes).

This file is written by hand in the shape of a `scripts/proof_skeleton.py` function stub: the
generator has no stub for a `fallback`.  The Stele dispatch facts are proved; the body theorem
is proved from the trace files (`Trace*.lean`) and the Stele side (`Source*.lean`).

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

/-! ## Bridges: an `RD` terminal and a `fallback` body to the refinement

`Reasoning/Dispatch.lean`'s bridges assume `contract.fallback = none`; these go through
`steleExec.fallback`.  GENERALIZES Reasoning.Dispatch.RDret.reEquivExecutionGen (fallback form). -/

theorem fbBody_eq : fallbackTransition.body = fbBody := rfl

theorem fb_revert {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = leanXmssVerifierBytecode)
    (h : RDrev fork leanXmssVerifierBytecode g (initState σ σ₀ g A I))
    (hbody : ExecTransitionBody fork config contract (initState σ σ₀ g A I)
      (fbLocals I.calldata) fbBody .reverted) :
    runtimeRefinementFor fork config contract σ σ₀ g.toUInt256 A I :=
  h.reEquivElim hcode fun _ _ hrev => by
    have hbody' : ExecTransitionBody fork config contract
        (initState σ σ₀ (Sat256.ofUInt256 g.toUInt256) A I)
        (fbLocals I.calldata) fallbackTransition.body .reverted := by
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hbody
    refine runtimeRefinementFor.execution rfl
      (steleExec.fallback (selectorDispatch_none _) (receiveDispatch_none _) fallback_eq
        (fallbackCallargs_eq _) fallbackReturnConvention_eq rfl hbody') ?_
    rw [hrev]; exact execResultsEquiv.revert rfl rfl

theorem fb_return {σ σ₀ A I} {g : Sat256} {o : ByteArray} {cs}
    (hcode : I.code = leanXmssVerifierBytecode)
    (h : RDret fork leanXmssVerifierBytecode g (initState σ σ₀ g A I) σ o)
    (hbody : ExecTransitionBody fork config contract (initState σ σ₀ g A I)
      (fbLocals I.calldata) fbBody (.returned cs (initState σ σ₀ g A I) (some [.bytes o]))) :
    runtimeRefinementFor fork config contract σ σ₀ g.toUInt256 A I := by
  rcases h with hoog | ⟨s, hX, hsacc⟩
  · exact reEquiv_outOfGas (Xi_error_of_X (g := g.toUInt256) (by
      rw [← hcode] at hoog
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hoog))
  · have hxi := Xi_success_of_X (g := g.toUInt256) (by
      rw [← hcode] at hX
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hX)
    have hbody' : ExecTransitionBody fork config contract
        (initState σ σ₀ (Sat256.ofUInt256 g.toUInt256) A I)
        (fbLocals I.calldata) fallbackTransition.body
        (.returned cs (initState σ σ₀ g A I) (some [.bytes o])) := by
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hbody
    refine runtimeRefinementFor.execution rfl
      (steleExec.fallback (selectorDispatch_none _) (receiveDispatch_none _) fallback_eq
        (fallbackCallargs_eq _) fallbackReturnConvention_eq rfl hbody') ?_
    rw [hxi]
    exact execResultsEquiv.success rfl rfl (by rw [hsacc]; simp [initState])
      (returnDataEquiv.rawBytes rfl)

/-! ## The body -/

/-- The source's `verify` on the three slices of the calldata is the model's `accepts`. -/
theorem sVerify_eq_accepts (C : Model.Bytes) :
    sVerify (Model.sl C 0 36) (Model.sl C 36 72) (Model.sl C 72 1966) = Model.accepts C := by
  have e1 : Model.sl (Model.sl C 72 1966) 0 4 = Model.sl C 72 76 := sl_sl _ _ _ _ _ (by omega) (by omega)
  have e2 : Model.sl (Model.sl C 72 1966) 4 22 = Model.sl C 76 94 := sl_sl _ _ _ _ _ (by omega) (by omega)
  have e3 : Model.sl (Model.sl C 72 1966) 22 1318 = Model.sl C 94 1390 := sl_sl _ _ _ _ _ (by omega) (by omega)
  have e4 : Model.sl (Model.sl C 72 1966) 1318 1894 = Model.sl C 1390 1966 :=
    sl_sl _ _ _ _ _ (by omega) (by omega)
  have e5 : Model.sl (Model.sl C 0 36) 18 36 = Model.sl C 18 36 := sl_sl _ _ _ _ _ (by omega) (by omega)
  have e6 : Model.sl (Model.sl C 0 36) 0 18 = Model.sl C 0 18 := sl_sl _ _ _ _ _ (by omega) (by omega)
  have e7 : Model.sl (Model.sl C 36 72) 0 36 = Model.sl C 36 72 := sl_sl _ _ _ _ _ (by omega) (by omega)
  have hidx : sIdx (Model.sl C 72 1966) = Model.leafIdx C := by unfold sIdx Model.leafIdx; rw [e1]
  have hdig : sDig (Model.sl C 0 36) (Model.sl C 36 72) (Model.sl C 72 1966) = Model.dig C := by
    unfold sDig Model.dig Model.param Model.pkRoot; rw [hidx, e2, e5, e6, e7]
  have hreach : sReached (Model.sl C 0 36) (Model.sl C 36 72) (Model.sl C 72 1966) = Model.reached C := by
    unfold sReached Model.reached Model.theLeaf Model.param; rw [hdig, hidx, e3, e4, e5]
  unfold sVerify Model.accepts Model.pkRoot
  rw [hdig, hreach, e6]
  have hbs : ∀ a b : Model.Bytes, (Model.bs a = Model.bs b) ↔ a = b := fun a b =>
    ⟨fun h => by simpa using congrArg ByteArray.toList h, fun h => h ▸ rfl⟩
  simp only [hbs]

/-- The `fallback`: the theorem `Correct.lean` routes every message to. -/
theorem leanXmssVerifierFallbackBody {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanXmssVerifierBytecode) (hsize : I.calldata.size < UInt256.size) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  show runtimeRefinementFor fork config contract σ σ₀ (Sat256.ofUInt256 g).toUInt256 A I
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode
  by_cases hs : I.calldata.size = 1966
  · have hl := calldata_len I hs
    have hbs : Model.bs I.calldata.toList = I.calldata := Model.bs_toList_self _
    have hacc := sVerify_eq_accepts I.calldata.toList
    obtain ⟨aw, k, C, h123⟩ := trace_digest h0 hs
    by_cases hd : Model.digitSum (Model.dig I.calldata.toList) = 147
    · obtain ⟨aw, k, C, h261⟩ := trace_to_loop h123 hs hd
      obtain ⟨m, hm, hr⟩ := (loop hs ⟨aw, k, C, h261⟩ 18 le_rfl).2 rfl
      obtain ⟨tacc, trej⟩ := trace_tail hs hm hr
      by_cases hroot : Model.reached I.calldata.toList = Model.pkRoot I.calldata.toList
      · obtain ⟨mem, hret⟩ := tacc hroot
        rw [ret_one] at hret
        have hv : sVerify (Model.sl I.calldata.toList 0 36) (Model.sl I.calldata.toList 36 72)
            (Model.sl I.calldata.toList 72 1966) = true := by
          rw [hacc]; simp [Model.accepts, hd, hroot]
        obtain ⟨cs, hb⟩ := fallback_accept (fork := fork) (cfg := config) (imms := ∅)
          (evm := initState σ σ₀ (Sat256.ofUInt256 g) A I) hl hv
        rw [hbs] at hb
        exact fb_return hcode hret hb
      · have hv : sVerify (Model.sl I.calldata.toList 0 36) (Model.sl I.calldata.toList 36 72)
            (Model.sl I.calldata.toList 72 1966) = false := by
          rw [hacc]; simp [Model.accepts, hroot]
        have hb := fallback_reject (fork := fork) (cfg := config) (imms := ∅)
          (evm := initState σ σ₀ (Sat256.ofUInt256 g) A I) hl hv
        rw [hbs] at hb
        exact fb_revert hcode (trej hroot) hb
    · have hv : sVerify (Model.sl I.calldata.toList 0 36) (Model.sl I.calldata.toList 36 72)
          (Model.sl I.calldata.toList 72 1966) = false := by
        rw [hacc]; simp [Model.accepts, hd]
      have hb := fallback_reject (fork := fork) (cfg := config) (imms := ∅)
        (evm := initState σ σ₀ (Sat256.ofUInt256 g) A I) hl hv
      rw [hbs] at hb
      exact fb_revert hcode (trace_codeword_fail h123 hs hd) hb
  · exact fb_revert hcode (trace_badlen h0 hs hsize) (fallback_badlen hs)

end Benchmarks.LeanXMSS
