import Stele.Interp
import EVM.Testing

/-! The interpreter runs the messages of calls and creations under the caller's fork. -/

open EthLib.Base EthLib.Execution.Evm Stele.Interp EVM.Testing

namespace Stele.ForkTests

private def caller : Address := ByteOrder.toBE 20 0x1000
private def target : Address := ByteOrder.toBE 20 0x2000
private def delegate : Address := ByteOrder.toBE 20 0x3000
private def return42 : ByteArray := ⟨#[0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

private def accounts : List (Address × Nat × ByteArray) :=
  [(caller, 0, .empty), (target, 0, delegationIndicator delegate), (delegate, 0, return42)]

private def callerFrame (fork : Fork) (depth : Nat := 0) : Evm fork Nat :=
  frame (message fork caller caller (depth := depth)) (state accounts)

private def word (n : Nat) : ByteArray := bytesOfVector (U256.toBeBytes (BitVec.ofNat 256 n))

private def delegatedCall (fork : Fork) : Option (Bool × ByteArray) :=
  match callViaEVMRun (fixedOracle (Meter := Nat) (fork := fork) 100000) () (callerFrame fork)
      target 0 .empty true with
  | .ok ((ok, _, out), _) => some (ok, out)
  | .error _ => none

-- The callee runs under the caller's fork: delegations exist from Pectra.
#guard (delegatedCall .dencun).map (·.1) == some false
#guard delegatedCall .pectra == some (true, word 42)
#guard delegatedCall .fusaka == some (true, word 42)

private def depthLimitedCall (fork : Fork) : Bool :=
  match callViaEVMRun (fixedOracle (Meter := Nat) (fork := fork) 100000) () (callerFrame fork 1024)
      target 0 .empty true with
  | .ok ((false, evm', _), _) => evm'.substate.accessedAddresses.contains delegate
  | _ => false

-- Pectra also warms the delegation target when the depth limit prevents the call.
#guard !depthLimitedCall .dencun
#guard depthLimitedCall .pectra

private def depthLimitedDelegateCall (fork : Fork) : Bool :=
  match delegateCallViaEVMRun (fixedOracle (Meter := Nat) (fork := fork) 100000) ()
      (callerFrame fork 1024) target .empty with
  | .ok ((false, evm', _), _) => evm'.substate.accessedAddresses.contains delegate
  | _ => false

#guard !depthLimitedDelegateCall .dencun
#guard depthLimitedDelegateCall .pectra

-- CLZ is available from Fusaka. A creation passes the caller's fork to the init code.
private def clzInit : ByteArray := ⟨#[0x5f, 0x1e, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

private def clzConfig : Config :=
  { storageBackend := .empty, externalABI := defaultExternalCallABI,
    creationCode := fun _ _ => some clzInit, selfDeployment := fun _ _ => none }

private def createWithClz (fork : Fork) : Option (Bool × ByteArray) :=
  match newViaEVMRun (fixedOracle (Meter := Nat) (fork := fork) 100000) () clzConfig
      (callerFrame fork) "C" 0 [] none with
  | .ok ((addr, evm', ok), _) =>
      let account := evm'.state.getAccount addr
      some (ok, (evm'.state.getCode account.codeHash).toOption.getD .empty)
  | .error _ => none

#guard (createWithClz .dencun).map (·.1) == some false
#guard (createWithClz .pectra).map (·.1) == some false
#guard createWithClz .fusaka == some (true, word 256)
#guard createWithClz .bpo4 == some (true, word 256)

end Stele.ForkTests
