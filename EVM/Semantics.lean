import EthLib.Execution.Evm.Interpreter
import EthLib.Execution.Evm.Call.MessageCall

/-!
# The execution function `Ξ`

EquiVM states the refinement of a contract over the Yellow Paper's `Ξ`, the run of the code of one
message.  In EthLib that run is `runFrameWith`, started from `startFrame`: it is what
`processMessageWith` runs for a call, after the value transfer and the precompile dispatch, and
what `processCreateMessageWith` runs for a creation, between `prepareCreation` and `depositCode`.

`runFrameWith` takes the runner of the messages that a step sends.  EthLib gives it inside
`processMessageWith`, as a function with no name; `EVM.runChild` is that function, and
`processMessage_eq_Ξ` says that `processMessage` runs `Ξ` on code that is not a precompile.
-/

namespace EVM

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The runner of the messages that the steps of a frame send: `Θ` for a call, `Λ` for a
creation, each from the state of the caller and a child of its substate. -/
def runChild (fork : Fork) (bound : Nat) : MessageRunner fork Meter bound :=
  fun caller child _ =>
    match child.target with
    | some _ => processMessageWith fork (fun _ => pure ()) child caller.state caller.substate.child
    | none =>
      processCreateMessageWith fork (fun _ => pure ()) child caller.state caller.substate.child

/-- `Ξ`: the run of the code of `message`, from the state, the substate and the meter it starts
with, to the frame that ends it.

The frame says how the code ended: `error = none` for success, `some .revert` for a revert, and
any other error for an exceptional halt.  On a revert or a halt, its state is not yet rolled back.

The run fails only with an error that aborts the whole execution (`EvmError.aborts`). -/
def Ξ (fork : Fork) (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas) :
    Except EvmError (Evm fork Meter) :=
  Subtype.val <$>
    runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) message.gas
      (runChild fork message.gas) (startFrame message state substate meter) held

/-- `processMessage` on code that is not a precompile: the touch and the value transfer of
`startState` and `moveEther`, the transfer log of EIP-7708, then `Ξ`, then the rollback of the state
on a revert or a halt. -/
theorem processMessage_eq_Ξ (fork : Fork) (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (code : precompileAddress fork message = none) :
    Subtype.val <$> processMessage fork message state substate meter held =
      (do
        let entered := startState fork message state
        let transfers := message.shouldTransferValue ∧ message.value ≠ 0
        let entered ← if transfers then
            (entered.moveEther fork message.caller message.currentTarget message.value).mapError
              EvmError.state
          else pure entered
        let substate := if transfers then
            { substate with
              logs := pushTransferLog fork substate.logs message.caller message.currentTarget
                message.value
              simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
                message.currentTarget message.value message.isCallCode }
          else substate
        rollbackOnError state <$> Ξ fork message entered substate meter held) := by
  unfold processMessage Ξ runChild
  rw [processMessageWith]
  simp only [code]
  split
  · simp only [liftExcept]
    cases (TransactionState.moveEther fork (startState fork message state) message.caller
      message.currentTarget message.value).mapError EvmError.state with
    | error e => rfl
    | ok st => simp only [Functor.map_map]; rfl
  · simp only [Functor.map_map]; rfl
/-- Two transaction states that no read of the EVM tells apart: the same accounts, storage words,
original storage words, code, transient storage words and created accounts.

They can differ as logs of writes and reads: a write of the word already there, or a read that
one run makes and the other does not, which the block access lists of EIP-7928 record. -/
structure StateEquiv (s t : TransactionState) : Prop where
  accounts : ∀ a, s.getAccountOptional a = t.getAccountOptional a
  storage : ∀ a k, s.getStorage a k = t.getStorage a k
  original : ∀ a k, s.getStorageOriginal a k = t.getStorageOriginal a k
  code : ∀ h, s.getCode h = t.getCode h
  transient : ∀ a k, s.getTransientStorage a k = t.getTransientStorage a k
  created : s.createdAccounts = t.createdAccounts

theorem StateEquiv.refl (s : TransactionState) : StateEquiv s s :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

theorem StateEquiv.trans {s t u : TransactionState} (h₁ : StateEquiv s t) (h₂ : StateEquiv t u) :
    StateEquiv s u :=
  ⟨fun a => (h₁.accounts a).trans (h₂.accounts a), fun a k => (h₁.storage a k).trans (h₂.storage a k),
    fun a k => (h₁.original a k).trans (h₂.original a k), fun c => (h₁.code c).trans (h₂.code c),
    fun a k => (h₁.transient a k).trans (h₂.transient a k), h₁.created.trans h₂.created⟩

end EVM
