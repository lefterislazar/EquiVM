import Examples.Ballot.SpecSyntax
import Examples.Ballot.Chairperson
import Examples.Ballot.Voters
import Examples.Ballot.Proposals
import Examples.Ballot.GiveRightToVote
import Examples.Ballot.Vote
import Examples.Ballot.WinningProposal
import Examples.Ballot.WinnerName
import Examples.Ballot.Delegate
import Reasoning.RefineNat

/-!
# Ballot — whole-runtime refinement

`ballotCorrect` routes every runtime call: a non-zero call value reverts at the dispatcher's guard
(and in every Stele body), calldata shorter than a selector or matching no selector reverts (Stele
dispatches to nothing), and a matched selector reaches its function's body entry through the
binary-search dispatcher (`ballotReach*`, `Common.lean`), handed to that function's refinement
(`ballot*Body`).  At every supported fork, at the meter `Nat`.

The constructor (a `bytes32[]` decoder and a loop pushing `Proposal`s) is not covered.
-/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- `callvalue ≠ 0`: both sides revert (every transition is non-payable). -/
theorem ballotNonPayable (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value ≠ 0) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have h := ballotCallvalueRevert hF (state := state) (substate := substate) hcode held hwv
  by_cases hdisp : dispatchMsg ballotContract msg.data = none
  · exact h.reEquivNoDispatch hdisp
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
    have htmem : t ∈ ballotContract.transitions := by
      rw [dispatchMsg_eq_dispatchList ballotContract msg.data] at ht
      exact dispatchList_some_mem ht
    by_cases hdec : decodeCalldata (t.params.map Param.name)
        (transitionSignature t).paramTypes msg.data = none
    · exact h.reEquivDecodingFailed ht hdec
    · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
      exact h.reEquivExecutionRevert ht hca
        (ballotBodyReverts_nonPayable t htmem _ callargs hwv)

/-- Calldata shorter than a selector: the size check reverts before dispatch. -/
theorem ballotShortCalldata (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held :=
  (ballotShortRevert hF (state := state) (substate := substate) hcode held hwv
    hsz).reEquivNoDispatch (ballotDispatch_none_short hsz)

/-- No selector matches: the dispatcher's half reverts. -/
theorem ballotNoDispatch (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (h0 : (voteSel == msg.data.extract 0 4) = false)
    (h1 : (proposalsSel == msg.data.extract 0 4) = false)
    (h2 : (chairpersonSel == msg.data.extract 0 4) = false)
    (h3 : (delegateSel == msg.data.extract 0 4) = false)
    (h4 : (winningProposalSel == msg.data.extract 0 4) = false)
    (h5 : (giveRightToVoteSel == msg.data.extract 0 4) = false)
    (h6 : (votersSel == msg.data.extract 0 4) = false)
    (h7 : (winnerNameSel == msg.data.extract 0 4) = false) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held :=
  (ballotNoMatchRevert hF (state := state) (substate := substate) hcode held hwv hsz hsize
    h0 h1 h2 h3 h4 h5 h6 h7).reEquivNoDispatch
    (ballotDispatch_none_nomatch h0 h1 h2 h3 h4 h5 h6 h7)

/-- The deployed Ballot runtime refines the Stele specification, at every supported fork, at the
    meter `Nat`. -/
theorem ballotCorrect : runtimeRefinementNat ballotConfig ballotBytecode ballotContract :=
  runtimeRefinementNatOn.intro fun _ hF msg _ _ _ held hcode hsize => by
    by_cases hwv : msg.value = 0
    · by_cases hsz : 4 ≤ msg.data.size
      · by_cases h0 : selIs msg voteSel
        · exact ballotVoteBody hF hcode hwv hsize h0
        by_cases h1 : selIs msg proposalsSel
        · exact ballotProposalsBody hF hcode hwv hsize h1
        by_cases h2 : selIs msg chairpersonSel
        · exact ballotChairpersonBody hF hcode hwv hsize h2
        by_cases h3 : selIs msg delegateSel
        · exact ballotDelegateBody hF hcode hwv hsize h3
        by_cases h4 : selIs msg winningProposalSel
        · exact ballotWinningProposalBody hF hcode hwv hsize h4
        by_cases h5 : selIs msg giveRightToVoteSel
        · exact ballotGiveRightToVoteBody hF hcode hwv hsize h5
        by_cases h6 : selIs msg votersSel
        · exact ballotVotersBody hF hcode hwv hsize h6
        by_cases h7 : selIs msg winnerNameSel
        · exact ballotWinnerNameBody hF hcode hwv hsize h7
        exact ballotNoDispatch hF hcode hwv hsz hsize (Bool.eq_false_iff.mpr h0)
          (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2) (Bool.eq_false_iff.mpr h3)
          (Bool.eq_false_iff.mpr h4) (Bool.eq_false_iff.mpr h5) (Bool.eq_false_iff.mpr h6)
          (Bool.eq_false_iff.mpr h7)
      · exact ballotShortCalldata hF hcode hwv (by omega)
    · exact ballotNonPayable hF hcode hwv

/-- The runtime refines the Solidity-style surface specification. -/
theorem ballotSyntaxCorrect :
    runtimeRefinementNat ballotConfig ballotBytecode Syntax.contractSyntax := by
  rw [Syntax.contractSyntax_eq]
  exact ballotCorrect

end Ballot
