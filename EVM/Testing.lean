import EthLib.Execution.Evm.Call.MessageCall

/-!
# Concrete EthLib frames for tests

A block and transaction environment with zero fields, accounts and a transaction state built from
lists, and the frame that starts a message.  These are fixtures for `#guard` tests and examples;
nothing in the semantics depends on them.
-/

namespace EVM.Testing

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

/-- The block environment whose fields are zero, at the fork `fork`. -/
def blockEnv (fork : Fork) : BlockEnvironment fork where
  chainId := 1
  coinbase := ByteOrder.toBE 20 0
  number := 0
  gasLimit := 30000000
  timestamp := 0
  difficulty := 0
  blockHashes := []
  baseFeePerGas := fun _ => 0
  prevRandao := fun _ => Vector.replicate 32 0
  excessBlobGas := fun _ => 0
  parentBeaconBlockRoot := fun _ => Vector.replicate 32 0
  slotNumber := fun _ => 0

/-- The transaction environment of a transaction from `origin` with gas price zero. -/
def txEnv (fork : Fork) (origin : Address) : TransactionEnvironment fork where
  origin := origin
  gasPrice := 0
  blobVersionedHashes := fun _ => []

/-- An account with the code `code`. -/
def account (balance : Nat := 0) (code : ByteArray := .empty) (nonce : Nat := 0) : Account where
  nonce := nonce
  balance := BitVec.ofNat 256 balance
  codeHash := EthLib.Cryptography.Hash.Keccak.keccak256 code

/-- A transaction state with no writes yet, over a state with the accounts `accounts` (each with
    its code) and the storage `storage`. -/
def state (accounts : List (Address × Nat × ByteArray)) (storage : List (Address × List (U256 × U256)) := []) :
    TransactionState :=
  let pre : State :=
    { accounts := Std.ExtTreeMap.ofList (accounts.map fun (a, balance, code) => (a, account balance code))
      storage := Std.ExtTreeMap.ofList (storage.map fun (a, slots) =>
        (a, Std.ExtTreeMap.ofList (slots.map fun (k, v) => (U256.toBeBytes k, v))))
      code := Std.ExtTreeMap.ofList (accounts.filterMap fun (_, _, code) =>
        if code.isEmpty then none else some (EthLib.Cryptography.Hash.Keccak.keccak256 code, code)) }
  TransactionState.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩

/-- A message from `caller` that runs `code` as `currentTarget`. -/
def message (fork : Fork) (caller currentTarget : Address) (code : ByteArray := .empty)
    (data : ByteArray := .empty) (value : U256 := 0) (isStatic : Bool := false)
    (gas : Nat := 1000000) (depth : Nat := 0) : Message fork where
  blockEnv := blockEnv fork
  txEnv := txEnv fork caller
  caller := caller
  target := some currentTarget
  currentTarget := currentTarget
  gas := gas
  value := value
  data := data
  codeAddress := some currentTarget
  code := code
  depth := depth
  shouldTransferValue := false
  isStatic := isStatic
  disablePrecompiles := false

/-- The frame that starts the message `message` in the state `state`, with an empty substate and
    EthLib's plain gas meter. -/
def frame (message : Message fork) (state : TransactionState) : Evm fork Nat :=
  startFrame message state Substate.empty (GasMeter.start message.gas message.reservoir)

end EVM.Testing
