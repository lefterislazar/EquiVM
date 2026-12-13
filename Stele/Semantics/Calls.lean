import Stele.Semantics.Types
import Stele.Semantics.StorageOps

import EVM.Semantics
import EthLib.Execution.Evm.Call.Instructions
import EthLib.Execution.Evm.Call.Create

/-! Bridges from Stele's external calls and contract creations to EthLib's messages.

A call or a `new` runs a child message with EthLib's `processMessage` or `processCreateMessage`, as
the `CALL`/`STATICCALL`/`DELEGATECALL` and `CREATE`/`CREATE2` instructions do.  Stele tracks no gas:
the gas, the reservoir and the substate that the message starts with are quantified. -/

namespace Stele

open ABI EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

def externalValueToWord? : Value -> Option U256
  | .int i => some (U256.fromSigned i)
  | .bool b => some (if b then 1 else 0)
  | .address a => some a.toU256
  | .unit => some 0
  | _ => none

def wordsOfValues? (values : List Value) : Option (List U256) :=
  match values with
  | [] => some []
  | value :: rest => do
      let word <- externalValueToWord? value
      let words <- wordsOfValues? rest
      some (word :: words)

def defaultEncodeCall? (_name : Ident) (args : List Value) : Option ByteArray := do
  let words <- wordsOfValues? args
  some (words.foldl (fun bytes word => bytes ++ wordBytes word) ByteArray.empty)

def defaultDecodeReturn? (_name : Ident) (bytes : ByteArray) : Option (List Value) :=
  -- Default typed external calls expect one `uint256` return word.  The ABI decoder models solc's
  -- generated signed-size guard, so under-length and huge return data both decode to `none`.
  ABI.decodeReturnValues? [.elem (.int (.uint ⟨256, by decide⟩))] bytes

def defaultExternalCallABI : ExternalCallABI :=
  { encode? := defaultEncodeCall?, decode? := defaultDecodeReturn? }

/-- The code that a call to `address` runs, as EthLib's `bindDelegation` resolves it: from
Pectra, the code of the delegate that a delegation indicator names.

Stele tracks no gas, so the price of the access to the delegate is 0 here. -/
def calleeOf (evm : Evm fork Meter) (address : Address) : Callee :=
  let code := codeAt evm address
  match (if fork ≥ .pectra then delegatedAddress code else none) with
  | some delegate => ⟨delegate, codeAt evm delegate, true, 0⟩
  | none => ⟨address, code, false, 0⟩

/-- The message of a call of kind `kind` from the frame `evm` to `target`, with the value `value`
and the data `calldata`: EthLib's `callMessage`, with the data given rather than read from
memory. -/
def callMessageOf (evm : Evm fork Meter) (kind : CallKind) (target : Address) (value : U256)
    (calldata : ByteArray) (gas reservoir : Nat) : Message fork :=
  let current := evm.message.currentTarget
  let to := if kind = .call ∨ kind = .staticcall then target else current
  let callee := calleeOf evm target
  { blockEnv := evm.message.blockEnv
    txEnv := evm.message.txEnv
    caller := if kind = .delegatecall then evm.message.caller else current
    target := some to
    currentTarget := to
    gas
    reservoir
    value := if kind = .delegatecall then evm.message.value else value
    data := calldata
    codeAddress := some callee.codeAddress
    code := callee.code
    depth := evm.message.depth + 1
    shouldTransferValue := kind != .delegatecall
    isStatic := kind == .staticcall || evm.message.isStatic
    disablePrecompiles := callee.delegated
    isCallCode := kind == .callcode }

/-- Whether a call of kind `kind` with the value `value` runs its message: the frame can pay the
value, and the depth limit is not reached (EthLib's `finishCall` and `genericCall`). -/
def callRuns (evm : Evm fork Meter) (kind : CallKind) (value : U256) : Prop :=
  (if kind.sendsValue then value else 0) ≤ (evm.state.getAccount evm.message.currentTarget).balance
    ∧ evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT

instance (evm : Evm fork Meter) (kind : CallKind) (value : U256) :
    Decidable (callRuns evm kind value) := by
  unfold callRuns; infer_instance

/-- A message call of kind `kind` from `evm` to `target`, with verbatim `calldata`: the result is
whether the callee succeeded, the frame after, and the output of the callee.

* `callMade`: the call runs its message, with some gas, reservoir and starting substate, and the
  caller takes the state and the substate that the callee leaves.
* `callNotMade`: the frame cannot pay the value, or the depth limit is reached; the call only
  warms the target, as EthLib's call does before it checks. -/
inductive messageCall (fork : Fork) (kind : CallKind) (evm : Evm fork Meter) (target : Address)
    (value : U256) (calldata : ByteArray) : (Bool × Evm fork Meter × ByteArray) → Prop where
  | callMade (gas reservoir : Nat) (substate : Substate) (child : Evm fork Meter) :
      callRuns evm kind value
      → Subtype.val <$> processMessage fork (callMessageOf evm kind target value calldata gas reservoir)
          evm.state substate = .ok child
      → messageCall fork kind evm target value calldata
          (child.error.isNone, { evm with state := child.state, substate := child.substate },
            child.output)
  | callNotMade :
      ¬ callRuns evm kind value
      → messageCall fork kind evm target value calldata
          (false, (accessAddress evm target).2, ByteArray.empty)

/-- A raw message call to `target` with the value `value` and verbatim `calldata`.  The last
parameter is the opcode's own permission bit: `CALL` uses the default `true`, `STATICCALL` uses
`false`, whose callee runs static. -/
def callViaEVM (fork : Fork) (evm : Evm fork Meter) (target : Address) (value : Int)
    (calldata : ByteArray) (result : Bool × Evm fork Meter × ByteArray) (perm : Bool := true) :
    Prop :=
  messageCall fork (if perm then .call else .staticcall) evm target (U256.fromSigned value) calldata
    result

/-- A raw `DELEGATECALL` to `target` with verbatim `calldata`: the code of `target` runs as the
current account, with the sender and the value of the current message, and moves no ether. -/
def delegateCallViaEVM (fork : Fork) (evm : Evm fork Meter) (target : Address)
    (calldata : ByteArray) (result : Bool × Evm fork Meter × ByteArray) : Prop :=
  messageCall fork .delegatecall evm target 0 calldata result

/-- A typed external call: ABI-encode `name`/`args` into calldata, then make a raw `callViaEVM`.
    The return decode (and its failure) stays in the `ExecStmt` rules over the output bytes. -/
def typedCallViaEVM (fork : Fork) (cfg : Config) (evm : Evm fork Meter) (target : Address)
    (name : Ident) (value : Int) (args : List Value)
    (result : Bool × Evm fork Meter × ByteArray) (perm : Bool := true) : Prop :=
  ∃ calldata, cfg.externalABI.encode? name args = some calldata
            ∧ callViaEVM fork evm target value calldata result perm

/-- Whether a creation from `evm` with the value `value` sends a message (EthLib's
`launchCreate`): the frame can pay the value, its nonce is below `2^64 - 1`, and the depth limit
is not reached. -/
def createRuns (evm : Evm fork Meter) (value : U256) : Prop :=
  let sender := evm.state.getAccount evm.message.currentTarget
  value ≤ sender.balance ∧ sender.nonce ≠ MAX_NONCE ∧ evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT

instance (evm : Evm fork Meter) (value : U256) : Decidable (createRuns evm value) := by
  unfold createRuns; infer_instance

/-- The message that runs the init code `initCode` at `address`, from `evm`. -/
def createMessageOf (evm : Evm fork Meter) (address : Address) (value : U256)
    (initCode : ByteArray) (gas reservoir : Nat) : Message fork :=
  { blockEnv := evm.message.blockEnv
    txEnv := evm.message.txEnv
    caller := evm.message.currentTarget
    target := none
    currentTarget := address
    gas
    reservoir
    value
    data := .empty
    codeAddress := none
    code := initCode
    depth := evm.message.depth + 1
    shouldTransferValue := true
    isStatic := false
    disablePrecompiles := false }

/-- Contract creation (`new`), as EthLib's `CREATE` (`salt = none`) and `CREATE2` run it.  The
result is the new address, the frame after, and whether the creation succeeded.

* `created`: the init code runs as a message at the new address, after the nonce of the creator
  grows, with some gas, reservoir and starting substate.
* `collision`: the new address has code or a nonce (EIP-684); only the nonce grows.
* `notCreated`: the creator cannot pay, its nonce is at its cap, or the depth limit is reached.

Init code longer than the limit of EIP-3860 halts the creating frame instead; no rule here
covers it. -/
inductive newViaEVM (fork : Fork) (cfg : Config) (evm : Evm fork Meter)
    (name : Ident) (value : Int) (args : List Value) (salt : Option ByteArray) :
    (Address × Evm fork Meter × Bool) → Prop where
  | created (gas reservoir : Nat) (substate : Substate) (child : Evm fork Meter) :
      cfg.creationCode name args = .some initCode
      → ¬ (fork ≥ .shapella ∧ maxInitCodeSize fork < initCode.size)
      → createRuns evm (U256.fromSigned value)
      → creationAddress evm.message.currentTarget
          (evm.state.getAccount evm.message.currentTarget).nonce
          (salt.map fun s => BitVec.ofNat 256 (ByteOrder.ofBE s.toList)) initCode = .ok addr
      → evm.state.accountDeployable addr = true
      → evm.state.incrementNonce fork evm.message.currentTarget = .ok bumped
      → Subtype.val <$> processCreateMessage fork
          (createMessageOf evm addr (U256.fromSigned value) initCode gas reservoir) bumped substate
          = .ok child
      → newViaEVM fork cfg evm name value args salt
          (addr, { evm with state := child.state, substate := child.substate }, child.error.isNone)
  | collision :
      cfg.creationCode name args = .some initCode
      → ¬ (fork ≥ .shapella ∧ maxInitCodeSize fork < initCode.size)
      → createRuns evm (U256.fromSigned value)
      → creationAddress evm.message.currentTarget
          (evm.state.getAccount evm.message.currentTarget).nonce
          (salt.map fun s => BitVec.ofNat 256 (ByteOrder.ofBE s.toList)) initCode = .ok addr
      → evm.state.accountDeployable addr = false
      → evm.state.incrementNonce fork evm.message.currentTarget = .ok bumped
      → newViaEVM fork cfg evm name value args salt
          (addr, { (accessAddress evm addr).2 with state := bumped }, false)
  | notCreated :
      cfg.creationCode name args = .some initCode
      → ¬ (fork ≥ .shapella ∧ maxInitCodeSize fork < initCode.size)
      → ¬ createRuns evm (U256.fromSigned value)
      → newViaEVM fork cfg evm name value args salt (ByteOrder.toBE 20 0, evm, false)

end Stele
