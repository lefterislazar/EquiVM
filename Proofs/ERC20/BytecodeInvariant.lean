import Proofs.ERC20.API

/-!
# ERC20 — the supply invariant on the bytecode

`Proofs.ERC20.API` proves `Inv` for every run of the Stele spec.  The refinement proofs of
`Examples/ERC20` (`erc20Correct`, `erc20ConstructorCorrect`) match every EVM execution of the
compiled code with such a run ending in an equivalent transaction state (`EVM.StateEquiv`), so the
invariant transfers to the bytecode:

* `erc20_bytecode_preserves_inv`: a message to the runtime bytecode (`EVM.Ξ`) that succeeds
  returns a transaction state satisfying `Inv` at the contract's address if the initial one did
  and the slots the call writes are unshared (`CallClean`);
* `erc20_initcode_establishes_inv`: a deployment that succeeds, from a state without balances,
  returns a transaction state satisfying `Inv` and deploys `erc20Bytecode`, assuming
  `SupplyClean` and `BalClean` for the deployer.

Both hold at every supported fork, at the gas meter `Nat` (the meter of the refinement proofs).
A run that reverts, halts or runs out of gas returns no committed state, so there is nothing to
show.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

namespace ERC20

variable {fork : Fork}

/-! ## The invariant on a transaction state

`Ξ` returns a frame whose state is a `TransactionState`; `Inv` reads only the storage of the
contract's address in it. -/

/-- `Inv` for the storage of `owner` in the transaction state `σ`. -/
def InvAt (σ : TransactionState) (owner : Address) : Prop :=
  Inv (OwnStorage.ownStorage σ owner)

/-- `balanceOf[a]` in the storage of `owner`, in the transaction state `σ`. -/
def balOfAt (σ : TransactionState) (owner a : Address) : ℕ :=
  balOf (OwnStorage.ownStorage σ owner) a

/-- Equivalent transaction states agree on `InvAt`. -/
theorem invAt_of_stateEquiv {σ τ : TransactionState} (h : EVM.StateEquiv σ τ) (owner : Address) :
    InvAt σ owner ↔ InvAt τ owner :=
  Inv_congr fun k => by rw [load_ownStorage, load_ownStorage, h.storage]

/-! ## Runtime -/

/-- **Every call to the ERC20 bytecode preserves the supply invariant.**  If the EVM runs
    `erc20Bytecode` on a message — any caller, value and calldata whose written slots are unshared
    (`CallClean`), any transaction state, substate and gas — and succeeds, the transaction state
    it returns satisfies `Inv` at the contract's address if the initial one did. -/
theorem erc20_bytecode_preserves_inv (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} {after : Evm fork Nat}
    (hclean : CallClean msg.caller msg.data)
    (hcode : msg.code = erc20Bytecode) (hsize : msg.data.size < 2 ^ 256)
    (hInv : InvAt state msg.currentTarget)
    (hΞ : EVM.Ξ fork msg state substate g held = .ok after) (hok : after.error = none) :
    InvAt after.state msg.currentTarget := by
  have hr : runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held :=
    erc20Correct fork hF msg state substate g held hcode hsize trivial trivial
  cases hr with
  | execution hstele hequiv =>
    cases hequiv with
    | success h1 _ h3 hst _ =>
      rw [hΞ] at h1; cases h1
      subst h3
      obtain ⟨hmsg, hInv'⟩ := erc20_steleExec_preserves_inv
        (evm := startFrame msg state substate g) hclean hInv hstele
      refine (invAt_of_stateEquiv hst _).mpr ?_
      have hInv'' : InvAt _ _ := hInv'
      rwa [hmsg] at hInv''
    | revert h1 h2 _ | noMatch h1 h2 _ | decodingFailed h1 h2 _ | invalidHalt h1 h2 _
    | staticHalt h1 h2 _ =>
      rw [hΞ] at h1; cases h1
      rw [hok] at h2; cases h2
  | unconstrained hu =>
    rcases hu with ⟨a, ha, herr⟩ | ⟨e, he, -⟩
    · rw [hΞ] at ha; cases ha
      rw [hok] at herr; cases herr
    · rw [hΞ] at he; cases he

/-! ## Deployment -/

/-- **Deploying the ERC20 establishes the supply invariant.**  If the EVM runs the initcode of a
    deployment (`erc20Initcode` followed by the encoded constructor argument, as
    `erc20Config.selfDeployment` produces it) from a state in which the contract has no balances
    and succeeds, the transaction state it returns satisfies `Inv` at the contract's address, and
    the code it deploys is `erc20Bytecode`.  Assumes no balance slot is the `totalSupply` slot
    (`SupplyClean`) and the deployer's balance slot is unshared (`BalClean msg.caller`). -/
theorem erc20_initcode_establishes_inv (hsup : SupplyClean) (hF : Fork.dencun ≤ fork)
    {msg : Message fork} {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} {after : Evm fork Nat}
    {args : List Value} {deployedInitcode : ByteArray}
    (hcd : BalClean msg.caller)
    (hdeploy : erc20Config.selfDeployment erc20Initcode args = some deployedInitcode)
    (hcode : msg.code = deployedInitcode) (hcalldata : msg.data = .empty)
    (hstatic : msg.isStatic = false)
    (hzero : ∀ a, balOfAt state msg.currentTarget a = 0)
    (hΞ : EVM.Ξ fork msg state substate g held = .ok after) (hok : after.error = none) :
    InvAt after.state msg.currentTarget ∧ after.output = erc20Bytecode := by
  have hr : typedConstructorRefinementFor fork erc20Config erc20Contract args msg state substate g
      held (fun _ => erc20Bytecode) :=
    erc20ConstructorCorrect fork hF msg state substate g held args deployedInitcode
      hdeploy hcode hcalldata hstatic
  cases hr with
  | execution hstele hequiv _ =>
    cases hequiv with
    | success h1 _ h3 hst h5 | successVoidReturn h1 _ h3 hst h5 =>
      rw [hΞ] at h1; cases h1
      subst h3
      obtain ⟨hmsg, hInv⟩ := erc20_deployment_establishes_inv
        (evm := startFrame msg state substate g) hsup hcd hdeploy hzero hstele
      refine ⟨(invAt_of_stateEquiv hst _).mpr ?_, h5⟩
      have hInv' : InvAt _ _ := hInv
      rwa [hmsg] at hInv'
    | revert h1 h2 _ | invalidHalt h1 h2 _ =>
      rw [hΞ] at h1; cases h1
      rw [hok] at h2; cases h2
  | unconstrained hu =>
    rcases hu with ⟨a, ha, herr⟩ | ⟨e, he, -⟩
    · rw [hΞ] at ha; cases ha
      rw [hok] at herr; cases herr
    · rw [hΞ] at he; cases he

end ERC20
