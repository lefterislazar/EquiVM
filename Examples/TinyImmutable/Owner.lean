import Examples.TinyImmutable.BlocksProof
import Reasoning.SteleBody
import Reasoning.ABI

/-! # TinyImmutable — `owner()` -/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Reasoning.Immutables
open TinyImmutable.Immutables

namespace TinyImmutable

set_option maxRecDepth 100000

variable {fork : Fork}

theorem tinyOwnerDecode_empty {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (ownerTransition.params.map Param.name)
      (transitionSignature ownerTransition).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- With zero call value, the body returns the immutable `owner`. -/
theorem tinyOwnerBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (v : TinyImmutables) (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) :
    ExecTransitionBody fork config contract evm locals ownerTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm
        (some [.address v.owner])) (immStore v) :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (evalImmutable_owner _ _ _ _ v)

/-- `owner`'s ABI encoding is its word, which the runtime returns. -/
theorem tinyOwnerReturnEncoding (v : TinyImmutables) :
    encodeReturnValue? addr (.address v.owner) = some (wordBytes v.owner.toU256) := by
  have h := solcAddressReturnEncoding v.owner.toU256
  rwa [tinyOwnerWord_clean, toAddressMasked_toU256] at h

/-- `owner()` with zero call value: the patched `PUSH32` word, masked, is returned from the free
    pointer. -/
theorem tinyOwnerX (hF : Fork.dencun ≤ fork) {w : String → U256} {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 67
      [solcSelectorWord msg] solcFreePtrMem .empty state C) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (bitwiseAnd (w "owner") solcAddrMask)) := by
  obtain ⟨_, h67⟩ := hreach
  have h106 := Examples.TinyImmutable.RuntimeBlocks.tinyImmutable_block_67 hF (by rd_ov) h67
  have h139 := Examples.TinyImmutable.RuntimeBlocks.tinyImmutable_block_106 hF (by rd_ov)
    solcFreePtrMem_holds64 h106
  exact RD.tinyBlocksReturnWord139 hF (x := bitwiseAnd (w "owner") solcAddrMask) (by rd_ov) h139

/-- `owner()` refines its transition. -/
theorem tinyOwnerBodyCore (hF : Fork.dencun ≤ fork) (v : TinyImmutables) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hcode : msg.code = deployedRuntime v) (hsize : msg.data.size < 2 ^ 256)
    (hwv : msg.value = 0) (hsel : (ownerSelBytes == msg.data.extract 0 4) = true) :
    runtimeRefinementFor fork config contract msg state substate g held (immStore v) := by
  have hsz := calldata_size_ge_of_selIs msg.data ownerSelBytes rfl hsel
  have hret := tinyOwnerX hF (tinyBlocksReachOwnerBody hF (state := state) (substate := substate)
    (hcode.trans (deployedRuntime_eq v)) held hwv hsz hsize hsel)
  rw [wordsOf_immStore_owner, tinyOwnerWord_clean] at hret
  exact hret.reEquivExecution (tinyDispatch_owner hsel) (tinyOwnerDecode_empty hsz)
    (tinyOwnerBodyReturns v _ ∅ hwv) (returnEquiv_of_encode (tinyOwnerReturnEncoding v))

end TinyImmutable
