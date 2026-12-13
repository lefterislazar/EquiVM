import Examples.SimpleAuction.Bid
import Examples.SimpleAuction.Withdraw
import Examples.SimpleAuction.AuctionEnd
import Examples.SimpleAuction.Beneficiary
import Examples.SimpleAuction.AuctionEndTime
import Examples.SimpleAuction.HighestBidder
import Examples.SimpleAuction.HighestBid
import Examples.SimpleAuction.Initcode
import Reasoning.RefineNat

/-! # SimpleAuction — top-level correctness

The dispatcher (`Common.lean`) drives each message to its function's entry; each function file
proves that function's refinement.

**Open: the value-sending calls.**  `withdraw()` and `auctionEnd()` pay with a `CALL` that sends
value.  The messages that reach those calls (`withdrawReachesCall`, `auctionEndReachesCall`) are
not proved: Reasoning has no RD stepper for a value-sending `CALL`, and Stele's `lowLevelCall` runs
the callee from the Stele frame, whose state and substate differ from the EVM frame's at the call
(ETHLIB-NOTES §11).  `SimpleAuctionCallsRefine` states their refinement, and the top theorems take
it as a hypothesis.  Every other message is proved. -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

/-- **The unproved part**: the messages that reach a value-sending `CALL` refine the spec. -/
def SimpleAuctionCallsRefine : Prop :=
  ∀ (fork : Fork), Fork.dencun ≤ fork →
    ∀ (msg : Message fork) (state : TransactionState) (substate : Substate) (g : Nat)
      (held : GasMeter.gasHeld g ≤ msg.gas),
      msg.code = simpleAuctionBytecode →
      msg.data.size < 2 ^ 256 →
      (selIs msg withdrawSel ∧ withdrawReachesCall msg state) ∨
        (selIs msg auctionEndSel ∧ auctionEndReachesCall msg state) →
      runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g held

/-- Every message to the runtime code refines the spec, given `SimpleAuctionCallsRefine`. -/
theorem simpleAuctionReEquiv (hcalls : SimpleAuctionCallsRefine) {fork : Fork}
    (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
    {substate : Substate} {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}
    (hcode : msg.code = simpleAuctionBytecode) (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract msg state substate g
      held := by
  have hg : g ≤ msg.gas := held
  by_cases hsz : msg.data.size < 4
  · exact (simpleAuctionShortRevert hF (state := state) (substate := substate) hcode hg
      hsz).reEquivNoDispatch (simpleAuctionDispatch_none_short hsz)
  rw [Nat.not_lt] at hsz
  cases h0 : (bidSel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionBidBody hF h0 (simpleAuctionReachBid hF hcode hg hsize h0)
  cases h1 : (withdrawSel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionWithdrawBody hF h1 (simpleAuctionReachWithdraw hF hcode hg hsize h1)
      fun hc => hcalls fork hF msg state substate g held hcode hsize (.inl ⟨h1, hc⟩)
  cases h2 : (auctionEndSel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionAuctionEndBody hF h2 (simpleAuctionReachAuctionEnd hF hcode hg hsize h2)
      fun hc => hcalls fork hF msg state substate g held hcode hsize (.inr ⟨h2, hc⟩)
  cases h3 : (beneficiarySel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionBeneficiaryBody hF h3
      (simpleAuctionReachBeneficiary hF hcode hg hsize h3)
  cases h4 : (auctionEndTimeSel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionAuctionEndTimeBody hF h4
      (simpleAuctionReachAuctionEndTime hF hcode hg hsize h4)
  cases h5 : (highestBidderSel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionHighestBidderBody hF h5
      (simpleAuctionReachHighestBidder hF hcode hg hsize h5)
  cases h6 : (highestBidSel == msg.data.extract 0 4)
  swap
  · exact simpleAuctionHighestBidBody hF h6 (simpleAuctionReachHighestBid hF hcode hg hsize h6)
  have hnone : dispatchMsg simpleAuctionContract msg.data = none := by
    rw [simpleAuctionDispatch_eq, h0, h1, h2, h3, h4, h5, h6]; rfl
  exact (simpleAuctionNoMatchRevert hF (state := state) (substate := substate) hcode hg hsz hsize
    h0 h1 h2 h3 h4 h5 h6).reEquivNoDispatch hnone

/-- **The runtime bytecode refines the spec**, at every supported fork, at the meter `Nat`, given
    `SimpleAuctionCallsRefine`. -/
theorem simpleAuctionCorrect (hcalls : SimpleAuctionCallsRefine) :
    runtimeRefinementNat simpleAuctionConfig simpleAuctionBytecode simpleAuctionContract :=
  runtimeRefinementNatOn.intro fun _ hfork _ _ _ _ _ hcode hsize =>
    simpleAuctionReEquiv hcalls hfork hcode hsize

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime code it
    deploys, given `SimpleAuctionCallsRefine`. -/
theorem simpleAuctionContractCorrect (hcalls : SimpleAuctionCallsRefine) :
    contractRefinementNat simpleAuctionConfig simpleAuctionInitcode
      simpleAuctionContract :=
  contractRefinementNat.of_constant simpleAuctionConstructorCorrect (simpleAuctionCorrect hcalls)

end SimpleAuction
