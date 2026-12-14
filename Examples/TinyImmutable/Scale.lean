import Examples.TinyImmutable.BlocksProof
import Reasoning.SteleBody
import Reasoning.ABI

/-! # TinyImmutable — `scale()` -/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Reasoning.Immutables
open TinyImmutable.Immutables

namespace TinyImmutable

set_option maxRecDepth 100000

variable {fork : Fork}

theorem tinyScaleDecode_empty {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (scaleTransition.params.map Param.name)
      (transitionSignature scaleTransition).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- With zero call value, the body returns the immutable `scale`. -/
theorem tinyScaleBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (v : TinyImmutables) (evm : Evm fork Meter) (locals : Store)
    (h : evm.message.value = 0) :
    ExecTransitionBody fork config contract evm locals scaleTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm
        (some [.int (Int.ofNat v.scale.toNat)])) (immStore v) :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (evalImmutable_scale _ _ _ _ v)

/-- `scale()` with zero call value: the patched `PUSH32` word is returned from the free
    pointer. -/
theorem tinyScaleX (hF : Fork.dencun ≤ fork) {w : String → U256} {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 181
      [solcSelectorWord msg] solcFreePtrMem .empty state C) :
    RDret fork msg (startFrame msg state substate g) state (wordBytes (w "scale")) := by
  obtain ⟨_, h181⟩ := hreach
  have h167 := Examples.TinyImmutable.RuntimeBlocks.tinyImmutable_block_181 hF (by rd_ov) h181
  have h139 := Examples.TinyImmutable.RuntimeBlocks.tinyImmutable_block_167 hF (by rd_ov)
    solcFreePtrMem_holds64 h167
  exact RD.tinyBlocksReturnWord139 hF (x := w "scale") (by rd_ov) h139

/-- `scale()` refines its transition. -/
theorem tinyScaleBodyCore (hF : Fork.dencun ≤ fork) (v : TinyImmutables) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hcode : msg.code = deployedRuntime v) (hsize : msg.data.size < 2 ^ 256)
    (hwv : msg.value = 0)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false)
    (hquote : (quoteSelBytes == msg.data.extract 0 4) = false)
    (hsel : (scaleSelBytes == msg.data.extract 0 4) = true) :
    runtimeRefinementFor fork config contract msg state substate g held (immStore v) := by
  have hsz := calldata_size_ge_of_selIs msg.data scaleSelBytes rfl hsel
  have hret := tinyScaleX hF (tinyBlocksReachScaleBody hF (state := state) (substate := substate)
    (hcode.trans (deployedRuntime_eq v)) held hwv hsz hsize howner hquote hsel)
  rw [wordsOf_immStore_scale] at hret
  exact hret.reEquivExecution (tinyDispatch_scale howner hquote hsel) (tinyScaleDecode_empty hsz)
    (tinyScaleBodyReturns v _ ∅ hwv) (returnEquiv_of_encode (uint256ReturnEncoding v.scale))

end TinyImmutable
