import Examples.VyperERC20.SpecSyntax
import Examples.VyperERC20.TotalSupply
import Examples.VyperERC20.BalanceOf
import Examples.VyperERC20.Allowance
import Examples.VyperERC20.Approve
import Examples.VyperERC20.Transfer
import Examples.VyperERC20.TransferFrom
import Examples.VyperERC20.Initcode

/-!
# Vyper ERC20 — whole-contract refinement

The Vyper-compiled ERC20 artifact against the ERC20 Stele contract with Vyper's storage layout
(`Spec.lean`).

`runtimeCorrect` routes every runtime call: a matched selector reaches its function's bucket arm
(`vyperERC20Reach*`, `Common.lean`), handed to that function's refinement (`vyperERC20*Body`), which
also covers a non-zero call value (Vyper checks it per function, together with the call data size).
Calldata matching no selector — including calldata shorter than a selector — reverts in its jump
table bucket (`vyperERC20NoMatchRevert`), and Stele dispatches to nothing.  `constructorCorrect`
(`vyperERC20ConstructorCorrect`, `Initcode.lean`) covers the constructor; `contractCorrect`
combines the two.  All at every supported fork, at the meter `Nat`.
-/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

abbrev contract : ContractDecl := erc20Contract

abbrev config : Config := vyperERC20Config

/-- The deployed Vyper ERC20 runtime refines the Stele specification, at every supported fork, at
    the meter `Nat`. -/
theorem runtimeCorrect : runtimeRefinementNat config vyperERC20Bytecode contract :=
  runtimeRefinementNatOn.intro fun _ hF msg _ _ _ held hcode hsize => by
    by_cases h0 : selIs msg approveSel
    · exact vyperERC20ApproveBody hF hcode hsize h0
    by_cases h1 : selIs msg totalSupplySel
    · exact vyperERC20TotalSupplyBody hF hcode h1
    by_cases h2 : selIs msg transferFromSel
    · exact vyperERC20TransferFromBody hF hcode hsize h2
    by_cases h3 : selIs msg balanceOfSel
    · exact vyperERC20BalanceOfBody hF hcode hsize h3
    by_cases h4 : selIs msg transferSel
    · exact vyperERC20TransferBody hF hcode hsize h4
    by_cases h5 : selIs msg allowanceSel
    · exact vyperERC20AllowanceBody hF hcode hsize h5
    have e0 := Bool.eq_false_iff.mpr h0
    have e1 := Bool.eq_false_iff.mpr h1
    have e2 := Bool.eq_false_iff.mpr h2
    have e3 := Bool.eq_false_iff.mpr h3
    have e4 := Bool.eq_false_iff.mpr h4
    have e5 := Bool.eq_false_iff.mpr h5
    exact (vyperERC20NoMatchRevert hF hcode held e0 e1 e2 e3 e4 e5).reEquivNoDispatch
      (vyperERC20Dispatch_none e0 e1 e2 e3 e4 e5)

/-- The initcode refines the Stele constructor and deploys `vyperERC20Bytecode`. -/
theorem constructorCorrect :
    typedConstructorRefinementNat config vyperERC20Initcode contract
      (fun _ => vyperERC20Bytecode) :=
  vyperERC20ConstructorCorrect

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime it
    deploys. -/
theorem contractCorrect : contractRefinementNat config vyperERC20Initcode contract :=
  contractRefinementNat.of_constant constructorCorrect runtimeCorrect

/-- The creation and runtime bytecode refine the Vyper surface specification. -/
theorem contractSyntaxCorrect :
    contractRefinementNat config vyperERC20Initcode Syntax.contractSyntax := by
  rw [Syntax.contractSyntax_eq]
  exact contractCorrect

end VyperERC20
