import Examples.TinyImmutable.BlocksProof
import Reasoning.SteleBody
import Reasoning.ABI

/-! # TinyImmutable — `quote(uint256)`

`quote(amount)` requires `msg.sender == owner` (else `revert("owner")`) and returns
`amount * scale` from an `unchecked` block: EVM `MUL`, the spec's product reduced modulo `2^256`. -/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Reasoning.Immutables
open TinyImmutable.Immutables

namespace TinyImmutable

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Stele side -/

/-- The decoded argument store of `quote(uint256 amount)`. -/
abbrev quoteAmountStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "amount" (.int (Int.ofNat (calldataWord cd 4).toNat))

theorem tinyQuoteDecode_ok {cd : ByteArray} (hsz36 : 36 ≤ cd.size)
    (hbig : cd.size < 2 ^ 255 + 4) :
    decodeCalldata (quoteTransition.params.map Param.name)
      (transitionSignature quoteTransition).paramTypes cd = some (quoteAmountStore cd) :=
  decodeCalldata_uint256_ok (x := "amount") hsz36 hbig

theorem tinyQuoteDecode_none_short {cd : ByteArray} (hshort : cd.size < 36) :
    decodeCalldata (quoteTransition.params.map Param.name)
      (transitionSignature quoteTransition).paramTypes cd = none :=
  decodeCalldata_uint256_none_short (x := "amount") hshort

theorem tinyQuoteDecode_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (quoteTransition.params.map Param.name)
      (transitionSignature quoteTransition).paramTypes cd = none :=
  decodeCalldata_uint256_none_huge (x := "amount") hbig

theorem tinyQuoteBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (v : TinyImmutables) (evm : Evm fork Meter) (locals : Store) (amount : Int)
    (hcv : evm.message.value = 0) (hcaller : evm.message.caller = v.owner)
    (hamount : locals.get? "amount" = some (.int amount)) :
    ExecTransitionBody fork config contract evm locals quoteTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm
        (some [.int ((amount * Int.ofNat v.scale.toNat) % Int.ofNat EVM.wordModulus)]))
      (immStore v) :=
  ExecFuncBody.execBlockRet <|
    ((ABlock.start.requireStep (evalCallvalueEq_true hcv)).requireStep (by
      simp only [sender, evalExpr?, envValue, EvalResult.bind, bind, immStore_get_owner,
        EvalResult.ofOption, hcaller]
      simp [evalBinaryOp?])).returns (by
        simp only [wrap256, evalExpr?, EvalResult.bind, bind, pure, immStore_get_scale]
        rw [hamount]
        simp only [EvalResult.ofOption, evalBinaryOp?]
        rw [ite_eq_right]
        · norm_num [EVM.wordModulus, EVM.twoPow])

theorem tinyQuoteBodyRevertsUnauthorized {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (v : TinyImmutables) (evm : Evm fork Meter) (locals : Store)
    (hcv : evm.message.value = 0) (hcaller : evm.message.caller ≠ v.owner) :
    ExecTransitionBody fork config contract evm locals quoteTransition.body .reverted
      (immStore v) :=
  ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hcv)).requireRevert (by
      simp only [sender, evalExpr?, envValue, EvalResult.bind, bind, immStore_get_owner,
        EvalResult.ofOption]
      simp [evalBinaryOp?, hcaller])

/-- The EVM product `scale * amount` encodes the spec's reduced product. -/
theorem tinyQuoteReturnEncoding (v : TinyImmutables) (amount : U256) :
    encodeReturnValue? uint256
        (.int ((Int.ofNat amount.toNat * Int.ofNat v.scale.toNat) %
          Int.ofNat EVM.wordModulus)) =
      some (wordBytes (v.scale * amount)) := by
  have hmod : Int.ofNat (v.scale * amount).toNat =
      (Int.ofNat amount.toNat * Int.ofNat v.scale.toNat) % Int.ofNat EVM.wordModulus := by
    rw [BitVec.toNat_mul]
    simp only [Int.ofNat_eq_natCast, EVM.wordModulus, EVM.twoPow]
    push_cast
    rw [mul_comm]
  rw [← hmod]
  exact uint256ReturnEncoding (v.scale * amount)

/-- The caller check `owner & mask == caller` holds exactly when the caller is `owner`. -/
theorem tinyCallerCheck_eq {msg : Message fork} {v : TinyImmutables}
    (hcaller : msg.caller = v.owner) :
    equal (bitwiseAnd v.owner.toU256 (0xffffffffffffffffffffffffffffffffffffffff : U256))
      msg.caller.toU256 ≠ 0 := by
  rw [show (0xffffffffffffffffffffffffffffffffffffffff : U256) = solcAddrMask from rfl,
    tinyOwnerWord_clean, hcaller, uInt256_eq_self]
  decide

theorem tinyCallerCheck_ne {msg : Message fork} {v : TinyImmutables}
    (hcaller : msg.caller ≠ v.owner) :
    equal (bitwiseAnd v.owner.toU256 (0xffffffffffffffffffffffffffffffffffffffff : U256))
      msg.caller.toU256 = 0 := by
  rw [show (0xffffffffffffffffffffffffffffffffffffffff : U256) = solcAddrMask from rfl,
    tinyOwnerWord_clean]
  refine uInt256_eq_zero_of_ne fun h => hcaller ?_
  have h' := congrArg toAddressMasked (uInt256_eq_one_eq h)
  rw [toAddressMasked_toU256, toAddressMasked_toU256] at h'
  exact h'.symm

/-! ## The bytecode runs -/

section Runs

open Examples.TinyImmutable.RuntimeBlocks

variable (hF : Fork.dencun ≤ fork) {w : String → U256} {msg : Message fork}
  {state : TransactionState} {substate : Substate} {g : Nat}
include hF

/-- The wrapper calls the decoder (pc 396) with the continuation 162 and return address 167. -/
theorem tinyQuoteX_toDecoder
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 148
      [solcSelectorWord msg] solcFreePtrMem .empty state C) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 396
      [4, BitVec.ofNat 256 msg.data.size, 162, 167, solcSelectorWord msg] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, tinyImmutable_block_148 hF (by rd_ov) h⟩

/-- The decoder's signed length check fails (short or huge argument area) and reverts. -/
theorem tinyQuoteX_decodeRevert
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 148
      [solcSelectorWord msg] solcFreePtrMem .empty state C)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 1) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := tinyQuoteX_toDecoder hF hreach
  rw [sub_eq_sub] at hslt
  exact tinyImmutable_block_409 hF (by rd_ov)
    (tinyImmutable_block_396_fallthrough hF (by rd_ov) (by rw [hslt]; decide) h)

/-- The decoder passes: `amount` is on the stack at the owner check (pc 220). -/
theorem tinyQuoteX_decoded
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 148
      [solcSelectorWord msg] solcFreePtrMem .empty state C)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 0) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 220
      [calldataWord msg.data 4, 167, solcSelectorWord msg] solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := tinyQuoteX_toDecoder hF hreach
  rw [sub_eq_sub] at hslt
  have h412 := tinyImmutable_block_396_taken hF (by rd_ov) (by rw [hslt, isZero_zero]; decide) h
  have hj : isValidJumpDest (validJumpDestinations (tinyRuntime w)) (162 : U256).toNat = true := by
    rw [show (162 : U256).toNat = 162 from rfl]
    exact Examples.TinyImmutable.Bytecode.jumpdest_code w (t := 162) rfl rfl
  have h162 := tinyImmutable_block_412 hF hj h412
  rw [show (162 : U256).toNat = 162 from rfl] at h162
  exact ⟨_, tinyImmutable_block_162 hF (by rd_ov) h162⟩

/-- The caller is `owner`: `scale * amount` is returned. -/
theorem tinyQuoteX_success
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 148
      [solcSelectorWord msg] solcFreePtrMem .empty state C)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 0)
    (hcond : equal (bitwiseAnd (w "owner") (0xffffffffffffffffffffffffffffffffffffffff : U256))
      msg.caller.toU256 ≠ 0) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (w "scale" * calldataWord msg.data 4)) := by
  obtain ⟨_, h220⟩ := tinyQuoteX_decoded hF hreach hslt
  have h358 := tinyImmutable_block_220_taken hF (by rd_ov) hcond h220
  have hj : isValidJumpDest (validJumpDestinations (tinyRuntime w)) (167 : U256).toNat = true := by
    rw [show (167 : U256).toNat = 167 from rfl]
    exact Examples.TinyImmutable.Bytecode.jumpdest_code w (t := 167) rfl rfl
  have h167 := tinyImmutable_block_358 hF (by rd_ov) hj h358
  rw [show (167 : U256).toNat = 167 from rfl] at h167
  have h139 := tinyImmutable_block_167 hF (by rd_ov) solcFreePtrMem_holds64 h167
  exact RD.tinyBlocksReturnWord139 hF (x := w "scale" * calldataWord msg.data 4) (by rd_ov) h139

omit hF in
/-- The `revert("owner")` memory keeps the free pointer. -/
theorem tinyQuoteRevertMem_holds64 :
    Holds (writeWord (writeWord (writeWord (writeWord solcFreePtrMem 128
      (bitwiseShl (229 : U256) (4594637 : U256))) ((128 : U256) + (4 : U256)) (32 : U256))
      ((128 : U256) + (36 : U256)) (5 : U256)) ((128 : U256) + (68 : U256))
      (0x6f776e6572000000000000000000000000000000000000000000000000000000 : U256))
      64 (wordBytes 128) := by
  simp only [show (128 : U256) + (4 : U256) = 132 from rfl,
    show (128 : U256) + (36 : U256) = 164 from rfl, show (128 : U256) + (68 : U256) = 196 from rfl]
  exact solcErrorStringMem3_holds64 solcFreePtrMem_mod 5 _ solcFreePtrMem_holds64

/-- The caller is not `owner`: `revert("owner")`. -/
theorem tinyQuoteX_unauthorized
    (hreach : ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 148
      [solcSelectorWord msg] solcFreePtrMem .empty state C)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 0)
    (hcond : equal (bitwiseAnd (w "owner") (0xffffffffffffffffffffffffffffffffffffffff : U256))
      msg.caller.toU256 = 0) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h220⟩ := tinyQuoteX_decoded hF hreach hslt
  exact tinyImmutable_block_283 hF (by rd_ov) solcFreePtrMem_holds64 tinyQuoteRevertMem_holds64
    (tinyImmutable_block_220_fallthrough hF (by rd_ov) hcond h220)

end Runs

/-! ## Refinement -/

/-- `quote(uint256)` refines its transition. -/
theorem tinyQuoteBodyCore (hF : Fork.dencun ≤ fork) (v : TinyImmutables) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas}
    (hcode : msg.code = deployedRuntime v) (hsize : msg.data.size < 2 ^ 256)
    (hwv : msg.value = 0)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false)
    (hsel : (quoteSelBytes == msg.data.extract 0 4) = true) :
    runtimeRefinementFor fork config contract msg state substate g held (immStore v) := by
  have hsz := calldata_size_ge_of_selIs msg.data quoteSelBytes rfl hsel
  have hreach := tinyBlocksReachQuoteBody hF (state := state) (substate := substate)
    (hcode.trans (deployedRuntime_eq v)) held hwv hsz hsize howner hsel
  have hd := tinyDispatch_quote howner hsel
  have hwv' : (startFrame msg state substate g).message.value = 0 := hwv
  by_cases hsz36 : msg.data.size < 36
  · exact (tinyQuoteX_decodeRevert hF hreach
      (solcDecodeLenCheckShort_4_32 hsz hsz36 hsize)).reEquivDecodingFailed hd
      (tinyQuoteDecode_none_short hsz36)
  rw [Nat.not_lt] at hsz36
  by_cases hbig : 2 ^ 255 + 4 ≤ msg.data.size
  · exact (tinyQuoteX_decodeRevert hF hreach
      (solcDecodeLenCheckHuge_4_32 hbig hsize)).reEquivDecodingFailed hd
      (tinyQuoteDecode_none_huge hbig)
  rw [Nat.not_le] at hbig
  have hslt := solcDecodeLenCheckOk_4_32 hsz36 hbig hsize
  have hdec := tinyQuoteDecode_ok hsz36 hbig
  by_cases hcaller : msg.caller = v.owner
  · have hret := tinyQuoteX_success hF hreach hslt
      (by rw [wordsOf_immStore_owner]; exact tinyCallerCheck_eq hcaller)
    rw [wordsOf_immStore_scale] at hret
    exact hret.reEquivExecution hd hdec
      (tinyQuoteBodyReturns v _ _ _ hwv' hcaller (store_get_self _ _ _))
      (returnEquiv_of_encode (tinyQuoteReturnEncoding v _))
  · exact (tinyQuoteX_unauthorized hF hreach hslt
      (by rw [wordsOf_immStore_owner]; exact tinyCallerCheck_ne hcaller)).reEquivExecutionRevert
      hd hdec (tinyQuoteBodyRevertsUnauthorized v _ _ hwv' hcaller)

end TinyImmutable
