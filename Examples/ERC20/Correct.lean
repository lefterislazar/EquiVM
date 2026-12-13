import Examples.ERC20.SpecSyntax
import Examples.ERC20.TotalSupply
import Examples.ERC20.BalanceOf
import Examples.ERC20.Allowance
import Examples.ERC20.Approve
import Examples.ERC20.Transfer
import Examples.ERC20.TransferFrom
import Examples.ERC20.Initcode

/-!
# ERC20 — whole-contract refinement

`erc20Correct` routes every runtime call: a non-zero call value reverts at the dispatcher's guard
(and in every Stele body), calldata shorter than a selector or matching no selector reverts (Stele
dispatches to nothing), and a matched selector reaches its function's body entry
(`erc20Reach*`, `Common.lean`), handed to that function's refinement (`erc20*Body`).
`erc20ConstructorCorrect` (`Initcode.lean`) covers the constructor; `erc20ContractCorrect` combines
the two.  All at every supported fork, at the meter `Nat`.
-/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- `callvalue ≠ 0`: both sides revert (every transition is non-payable). -/
theorem erc20NonPayable (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value ≠ 0) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have h := erc20CallvalueRevert hF (state := state) (substate := substate) hcode held hwv
  by_cases hdisp : dispatchMsg erc20Contract msg.data = none
  · exact h.reEquivNoDispatch hdisp
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
    have htmem : t ∈ erc20Contract.transitions := by
      rw [dispatchMsg_eq_dispatchList erc20Contract msg.data] at ht
      exact dispatchList_some_mem ht
    by_cases hdec : decodeCalldata (t.params.map Param.name)
        (transitionSignature t).paramTypes msg.data = none
    · exact h.reEquivDecodingFailed ht hdec
    · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
      exact h.reEquivExecutionRevert ht hca
        (erc20BodyReverts_nonPayable t htmem _ callargs hwv)

/-- Calldata shorter than a selector: the size guard reverts before dispatch. -/
theorem erc20ShortCalldata (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held :=
  (erc20ShortRevert hF (state := state) (substate := substate) hcode held hwv
    hsz).reEquivNoDispatch (erc20Dispatch_none_short hsz)

/-- No selector matches: the dispatcher falls through to its revert. -/
theorem erc20NoDispatch (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (transferSel == msg.data.extract 0 4) = false)
    (h1 : (approveSel == msg.data.extract 0 4) = false)
    (h2 : (transferFromSel == msg.data.extract 0 4) = false)
    (h3 : (balanceOfSel == msg.data.extract 0 4) = false)
    (h4 : (allowanceSel == msg.data.extract 0 4) = false)
    (h5 : (totalSupplySel == msg.data.extract 0 4) = false) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held :=
  (erc20NoMatchRevert hF (state := state) (substate := substate) hcode held hwv hsz hsize
    h0 h1 h2 h3 h4 h5).reEquivNoDispatch (erc20Dispatch_none_nomatch h0 h1 h2 h3 h4 h5)

/-- The deployed ERC20 runtime refines the Stele specification, at every supported fork, at the
    meter `Nat`. -/
theorem erc20Correct : runtimeRefinementNat erc20Config erc20Bytecode erc20Contract :=
  runtimeRefinementNatOn.intro fun _ hF msg _ _ _ held hcode hsize => by
    by_cases hwv : msg.value = 0
    · by_cases hsz : 4 ≤ msg.data.size
      · by_cases h0 : selIs msg transferSel
        · exact erc20TransferBody hF hcode hwv hsize h0
        by_cases h1 : selIs msg approveSel
        · exact erc20ApproveBody hF hcode hwv hsize h1
        by_cases h2 : selIs msg transferFromSel
        · exact erc20TransferFromBody hF hcode hwv hsize h2
        by_cases h3 : selIs msg balanceOfSel
        · exact erc20BalanceOfBody hF hcode hwv hsize h3
        by_cases h4 : selIs msg allowanceSel
        · exact erc20AllowanceBody hF hcode hwv hsize h4
        by_cases h5 : selIs msg totalSupplySel
        · exact erc20TotalSupplyBody hF hcode hwv hsize h5
        exact erc20NoDispatch hF hcode hwv hsz hsize (Bool.eq_false_iff.mpr h0)
          (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2) (Bool.eq_false_iff.mpr h3)
          (Bool.eq_false_iff.mpr h4) (Bool.eq_false_iff.mpr h5)
      · exact erc20ShortCalldata hF hcode hwv (by omega)
    · exact erc20NonPayable hF hcode hwv

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime it
    deploys. -/
theorem erc20ContractCorrect : contractRefinementNat erc20Config erc20Initcode erc20Contract :=
  contractRefinementNat.of_constant erc20ConstructorCorrect erc20Correct

/-- The creation and runtime bytecode refine the Solidity-style surface specification. -/
theorem erc20ContractSyntaxCorrect :
    contractRefinementNat erc20Config erc20Initcode Syntax.contractSyntax := by
  rw [Syntax.contractSyntax_eq]
  exact erc20ContractCorrect

end ERC20
