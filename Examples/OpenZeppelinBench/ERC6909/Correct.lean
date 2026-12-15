import Examples.OpenZeppelinBench.ERC6909.Allowance
import Examples.OpenZeppelinBench.ERC6909.Approve
import Examples.OpenZeppelinBench.ERC6909.BalanceOf
import Examples.OpenZeppelinBench.ERC6909.IsOperator
import Examples.OpenZeppelinBench.ERC6909.SetOperator
import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.SupportsInterface
import Examples.OpenZeppelinBench.ERC6909.Transfer
import Examples.OpenZeppelinBench.ERC6909.TransferFrom
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-!
# ERC6909 benchmark — top-level dispatcher/revert assembly

The dispatcher traces (`erc6909ReachBody`, `erc6909X_*`) are in `Common`; this file assembles the
per-function `…BodyCore` theorems.
-/

/-! ## Shared dispatch and revert traces -/

theorem erc6909Dispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg contract cd = none := by
  rw [dispatchMsg_eq_dispatchList contract cd (by rfl)]
  change dispatchList
    [allowanceTransition, approveTransition, balanceOfTransition, isOperatorTransition,
      setOperatorTransition, supportsInterfaceTransition, transferTransition,
      transferFromTransition] cd = none
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [selectorOf, erc6909AllowanceSelectorBytes]; rfl
    · rw [selectorOf, erc6909ApproveSelectorBytes]; rfl
    · rw [selectorOf, erc6909BalanceOfSelectorBytes]; rfl
    · rw [selectorOf, erc6909IsOperatorSelectorBytes]; rfl
    · rw [selectorOf, erc6909SetOperatorSelectorBytes]; rfl
    · rw [selectorOf, erc6909SupportsInterfaceSelectorBytes]; rfl
    · rw [selectorOf, erc6909TransferSelectorBytes]; rfl
    · rw [selectorOf, erc6909TransferFromSelectorBytes]; rfl) h

theorem erc6909Dispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 8 → (erc6909SelBytes i == cd.extract 0 4) = false) :
    dispatchMsg contract cd = none := by
  apply dispatchMsg_none_of_all_ne (hfallback := by rfl)
  intro t ht
  simp [contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes]
    simpa [erc6909SelBytes] using hnm 5 (by omega)
  · rw [selectorOf, erc6909ApproveSelectorBytes]
    simpa [erc6909SelBytes] using hnm 3 (by omega)
  · rw [selectorOf, erc6909BalanceOfSelectorBytes]
    simpa [erc6909SelBytes] using hnm 0 (by omega)
  · rw [selectorOf, erc6909IsOperatorSelectorBytes]
    simpa [erc6909SelBytes] using hnm 6 (by omega)
  · rw [selectorOf, erc6909SetOperatorSelectorBytes]
    simpa [erc6909SelBytes] using hnm 4 (by omega)
  · rw [selectorOf, erc6909SupportsInterfaceSelectorBytes]
    simpa [erc6909SelBytes] using hnm 1 (by omega)
  · rw [selectorOf, erc6909TransferSelectorBytes]
    simpa [erc6909SelBytes] using hnm 2 (by omega)
  · rw [selectorOf, erc6909TransferFromSelectorBytes]
    simpa [erc6909SelBytes] using hnm 7 (by omega)

theorem erc6909BodyReverts_nonPayable (t : TransitionDecl) (ht : t ∈ contract.transitions)
    (evm : EVM.State) (locals : Store) (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals t.body .reverted := by
  simp [contract] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact bodyReverts_nonPayable h

theorem erc6909NonPayable {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  exact (erc6909X_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivElim hcode
    fun _ _ hrev => by
      by_cases hdisp : dispatchMsg contract I.calldata = none
      · exact reEquiv_noDispatch hdisp hrev
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
        have htmem : t ∈ contract.transitions := by
          rw [dispatchMsg_eq_dispatchList contract I.calldata (by rfl)] at ht
          exact dispatchList_some_mem ht
        by_cases hdec : decodeCalldata (t.params.map Param.name)
            (transitionSignature t).paramTypes I.calldata = none
        · exact reEquiv_decodingFailed ht hdec hrev
        · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
          exact reEquiv_execution ht hca
            (erc6909BodyReverts_nonPayable t htmem
              (initState σ (Sat256.ofUInt256 g) A I)
              callargs (by simp only [initState]; exact hwv))
            (by rw [hrev]; exact execResultsEquiv.revert rfl rfl)

theorem erc6909ShortRevert {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  exact (erc6909X_short (g := Sat256.ofUInt256 g) hcode hwv hsz).reEquivNoDispatch hcode
    (erc6909Dispatch_none_short hsz)

theorem erc6909NoDispatch {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hnm : ∀ i, i < 8 → (erc6909SelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  by_cases hsz : 4 ≤ I.calldata.size
  · exact (erc6909X_noMatch (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hnm)
      |>.reEquivNoDispatch hcode (erc6909Dispatch_none_nomatch hnm)
  · have hshort : I.calldata.size < 4 := by omega
    exact (erc6909X_short (g := Sat256.ofUInt256 g) hcode hwv hshort)
      |>.reEquivNoDispatch hcode (erc6909Dispatch_none_short hshort)

/-- The deployed ERC6909 benchmark runtime bytecode refines the Stele specification. -/
theorem erc6909Correct :
    runtimeRefinement config erc6909BenchBytecode contract := by
  refine ⟨fun fork _hfork σ g A I hcode hsize
      => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hsz : 4 ≤ I.calldata.size
    · by_cases h0 : selIs I (erc6909SelBytes 0)
      · exact erc6909BalanceOfBodyCore hcode hsize hwv
          (by simpa [selIs, erc6909SelBytes] using h0)
          (erc6909ReachBody 0 (by omega) hcode hwv hsz hsize
            (by simpa [selIs] using h0))
      · by_cases h1 : selIs I (erc6909SelBytes 1)
        · exact erc6909SupportsInterfaceBodyCore hcode hsize hwv h1
            (erc6909ReachBody 1 (by omega) hcode hwv hsz hsize
              (by simpa [selIs] using h1))
        · by_cases h2 : selIs I (erc6909SelBytes 2)
          · exact erc6909TransferBodyCore hcode hsize hwv h2
              (erc6909ReachBody 2 (by omega) hcode hwv hsz hsize
                (by simpa [selIs] using h2))
          · by_cases h3 : selIs I (erc6909SelBytes 3)
            · exact erc6909ApproveBodyCore hcode hsize hwv h3
                (erc6909ReachBody 3 (by omega) hcode hwv hsz hsize
                  (by simpa [selIs] using h3))
            · by_cases h4 : selIs I (erc6909SelBytes 4)
              · exact erc6909SetOperatorBodyCore hcode hsize hwv h4
                  (erc6909ReachBody 4 (by omega) hcode hwv hsz hsize
                    (by simpa [selIs] using h4))
              · by_cases h5 : selIs I (erc6909SelBytes 5)
                · exact erc6909AllowanceBodyCore hcode hsize hwv
                    (by simpa [selIs, erc6909SelBytes] using h5)
                    (erc6909ReachBody 5 (by omega) hcode hwv hsz hsize
                      (by simpa [selIs] using h5))
                · by_cases h6 : selIs I (erc6909SelBytes 6)
                  · exact erc6909IsOperatorBodyCore hcode hsize hwv
                      (by simpa [selIs, erc6909SelBytes] using h6)
                      (erc6909ReachBody 6 (by omega) hcode hwv hsz hsize
                        (by simpa [selIs] using h6))
                  · by_cases h7 : selIs I (erc6909SelBytes 7)
                    · exact erc6909TransferFromBodyCore hcode hsize hwv h7
                        (erc6909ReachBody 7 (by omega) hcode hwv hsz hsize
                          (by simpa [selIs] using h7))
                    · refine erc6909NoDispatch hcode hsize hwv ?_
                      intro i hi
                      interval_cases i
                      · simpa [selIs, erc6909SelBytes] using h0
                      · simpa [selIs, erc6909SelBytes] using h1
                      · simpa [selIs, erc6909SelBytes] using h2
                      · simpa [selIs, erc6909SelBytes] using h3
                      · simpa [selIs, erc6909SelBytes] using h4
                      · simpa [selIs, erc6909SelBytes] using h5
                      · simpa [selIs, erc6909SelBytes] using h6
                      · simpa [selIs, erc6909SelBytes] using h7
    · exact erc6909ShortRevert hcode hsize hwv (by omega)
  · exact erc6909NonPayable hcode hwv

end OpenZeppelinBench.ERC6909
