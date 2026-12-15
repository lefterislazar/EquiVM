import Reasoning.WordArithmetic
import Reasoning.ABIComposite
import Examples.Caller.Bytecode
import Examples.Caller.RuntimeBlocks_001
import Examples.Caller.RuntimeBlocks_002
import Examples.Caller.RuntimeBlocks_003
import Examples.Caller.CreationBlocks_001
import Examples.Caller.Selectors
import Examples.Caller.Initcode
import Examples.Caller.Spec
import Reasoning.ABI
import Reasoning.EVMWord
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Stepping
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Storage
import Reasoning.Reach
import Reasoning.Constructor
import Reasoning.ExternalCall

variable {fork : Ethereum.Fork}

/-!
# Caller — runtime-equivalence proof for `run(address t, uint256 n)`

`run` makes an **external call** `t.pow2(n)` and stores the result in `stored`.  The external call
is *opaque*: nothing is assumed about the code at `t`.  The EVM `CALL` and the Stele `externalCall`
invoke the identical `Θ`, so the opaque `(z, σ', o)` coincide on both sides by construction; the
success branch then stores `decode(o)` (EVM `SSTORE` ↔ Stele `.assign`).  Built on `RD.call`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 10000

namespace Caller


/-! ## Stele-side dispatch facts (mirror `Truth`) -/

/-- Single-selector dispatch bundle (via `callerSelectorBytes`): `.eq` is the 4-byte
    calldata-prefix comparison, `.none_short` / `.none_nomatch` the no-dispatch cases. -/
theorem callerDispatch :
    SingleSelectorDispatch callerContract runTransition ⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ :=
  singleSelectorDispatch rfl rfl callerSelectorBytes rfl


/-- **The Stele body stores the decoded result.**  With zero call value, the decoded `t ↦ address`,
    `n ↦ int`, a *successful* external call (`z = true`) whose return decodes to `[value]`, and the
    storage assign succeeding, `run`'s body runs to completion (`returned … none`), leaving the
    `stored` slot written. -/
theorem callerBodySuccess (evm : EVM.State) (locals : Stele.Store) {tval : EVM.Address} {nval : ℤ}
    {value : Value} {evm' evm'' : EVM.State} {out : ByteArray} {stele'' : Frame}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ht : locals.get? "t" = some (.address tval))
    (hn : locals.get? "n" = some (.int nval))
    (hcall : typedCallViaEVM fork callerConfig evm (EVM.address tval) "pow2" 0 [.int nval]
              (true, evm', out))
    (hdec : callerConfig.externalABI.decode? "pow2" out = some [value])
    (hassign : assignStorageRef? callerConfig
        { contract := callerContract, locals := locals.insert "tmp" value } evm'
        .storage { base := "stored", steps := [] } value = .ok (stele'', evm''))
    (hperm : evm'.executionEnv.perm = true) :
    ExecTransitionBody fork callerConfig callerContract evm locals runTransition.body
      (.returned stele'' evm'' none) := by
  refine ExecFuncBody.execBlockOK
    (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv))
      (ExecBlock.consNormal (ExecStmt.externalCallSuccess
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        ?_ ?_ ?_ hcall hdec)
        (ExecBlock.consNormal (ExecStmt.assign
          (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
          ?_ hassign) ExecBlock.nil)))
  · show evalExpr? callerConfig _ evm (.var "t") = .ok (.address tval)
    simp only [evalExpr?, EvalResult.ofOption, ht]
  · show evalExpr? callerConfig _ evm (.intLit 0) = .ok (.int 0)
    simp only [evalExpr?]; rfl
  · show evalExprs? callerConfig _ evm [.var "n"] = .ok [.int nval]
    simp only [evalExprs?, evalExpr?, EvalResult.ofOption, hn, EvalResult.bind, bind, pure]
  · show evalExpr? callerConfig { contract := callerContract, locals := locals.insert "tmp" value }
          evm' (.var "tmp") = .ok value
    simp only [evalExpr?, EvalResult.ofOption, store_get_self]

/-- Static mode: after a successful sub-call the body halts at its storage write. -/
theorem callerBodyStatic (evm : EVM.State) (locals : Stele.Store) {tval : EVM.Address} {nval : ℤ}
    {value : Value} {evm' evm'' : EVM.State} {out : ByteArray} {stele'' : Frame}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ht : locals.get? "t" = some (.address tval))
    (hn : locals.get? "n" = some (.int nval))
    (hcall : typedCallViaEVM fork callerConfig evm (EVM.address tval) "pow2" 0 [.int nval]
              (true, evm', out))
    (hdec : callerConfig.externalABI.decode? "pow2" out = some [value])
    (hassign : assignStorageRef? callerConfig
        { contract := callerContract, locals := locals.insert "tmp" value } evm'
        .storage { base := "stored", steps := [] } value = .ok (stele'', evm''))
    (hperm : evm'.executionEnv.perm = false) :
    ExecTransitionBody fork callerConfig callerContract evm locals runTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic
    (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv))
      (ExecBlock.consNormal (ExecStmt.externalCallSuccess
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        ?_ ?_ ?_ hcall hdec)
        (ExecBlock.consStatic (ExecStmt.assignStatic ?_ hassign hperm))))
  · show evalExpr? callerConfig _ evm (.var "t") = .ok (.address tval)
    simp only [evalExpr?, EvalResult.ofOption, ht]
  · show evalExpr? callerConfig _ evm (.intLit 0) = .ok (.int 0)
    simp only [evalExpr?]; rfl
  · show evalExprs? callerConfig _ evm [.var "n"] = .ok [.int nval]
    simp only [evalExprs?, evalExpr?, EvalResult.ofOption, hn, EvalResult.bind, bind, pure]
  · show evalExpr? callerConfig { contract := callerContract, locals := locals.insert "tmp" value }
          evm' (.var "tmp") = .ok value
    simp only [evalExpr?, EvalResult.ofOption, store_get_self]

/-- **The Stele body reverts on a failed sub-call** (`z = false`): `require` passes, the external call
    fails, so the body reverts (`externalCallFailure`). -/
theorem callerBodyExtFail (evm : EVM.State) (locals : Stele.Store) {tval : EVM.Address} {nval : ℤ}
    {evm' : EVM.State} {out : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ht : locals.get? "t" = some (.address tval))
    (hn : locals.get? "n" = some (.int nval))
    (hcall : typedCallViaEVM fork callerConfig evm (EVM.address tval) "pow2" 0 [.int nval]
              (false, evm', out)) :
    ExecTransitionBody fork callerConfig callerContract evm locals runTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert
    (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv))
      (ExecBlock.consRevert (ExecStmt.externalCallFailure
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        ?_ ?_ ?_ hcall)))
  · show evalExpr? callerConfig _ evm (.var "t") = .ok (.address tval)
    simp only [evalExpr?, EvalResult.ofOption, ht]
  · show evalExpr? callerConfig _ evm (.intLit 0) = .ok (.int 0)
    simp only [evalExpr?]; rfl
  · show evalExprs? callerConfig _ evm [.var "n"] = .ok [.int nval]
    simp only [evalExprs?, evalExpr?, EvalResult.ofOption, hn, EvalResult.bind, bind, pure]

/-- **The Stele body reverts on an under-length return** (`z = true`, `decode? = none`): `require`
    passes, the sub-call succeeds but its return data does not decode, so the body reverts
    (`externalCallReturnDecodeRevert`) — the spec analogue of the solc decoder's `< 32` revert. -/
theorem callerBodyDecodeRevert (evm : EVM.State) (locals : Stele.Store) {tval : EVM.Address} {nval : ℤ}
    {evm' : EVM.State} {out : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ht : locals.get? "t" = some (.address tval))
    (hn : locals.get? "n" = some (.int nval))
    (hcall : typedCallViaEVM fork callerConfig evm (EVM.address tval) "pow2" 0 [.int nval]
              (true, evm', out))
    (hdec : callerConfig.externalABI.decode? "pow2" out = none) :
    ExecTransitionBody fork callerConfig callerContract evm locals runTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert
    (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv))
      (ExecBlock.consRevert (ExecStmt.externalCallReturnDecodeRevert
        (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
        ?_ ?_ ?_ hcall hdec)))
  · show evalExpr? callerConfig _ evm (.var "t") = .ok (.address tval)
    simp only [evalExpr?, EvalResult.ofOption, ht]
  · show evalExpr? callerConfig _ evm (.intLit 0) = .ok (.int 0)
    simp only [evalExpr?]; rfl
  · show evalExprs? callerConfig _ evm [.var "n"] = .ok [.int nval]
    simp only [evalExprs?, evalExpr?, EvalResult.ofOption, hn, EvalResult.bind, bind, pure]

/-! ## Selector decode (generic instance) -/

/-- The EVM selector check `eq(0x381fd190, SHR(calldata,224))` agrees with the dispatcher's
    4-byte compare `0x381fd190 == calldata.extract 0 4`. -/
theorem callerEvmSelector {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    UInt256.eq ⟨941609360⟩
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 0 32)) ⟨224⟩)
      = if ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == cd.extract 0 4) then ⟨1⟩ else ⟨0⟩ :=
  evmSelectorDecode hsz 0x38 0x1f 0xd1 0x90 ⟨941609360⟩ (by decide)

/-- The 4-byte selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev callerSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- Address-mask literal (`PUSH20 0xff…ff`). -/
def addrMask : UInt256 := ⟨1461501637330902918203684832716283019655932542975⟩

/-- The decoded calldata address word at offset 4. -/
abbrev callerArg0 (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The decoded calldata uint256 word at offset 36. -/
abbrev callerArg1 (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

/-- **Calldata decode for `run(address t, uint256 n)`.**  With ≥ 68 bytes of calldata and a
    *canonical* address argument, decoding succeeds, binding `t`/`n` to the EVM's words at offsets
    4 / 36 — the Stele-side analogue of the bytecode's ABI decoder. -/
theorem callerDecode_n {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size)
    (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (callerArg0 I).toNat < EVM.addressModulus) :
    decodeCalldata (runTransition.params.map Param.name)
        (transitionSignature runTransition).paramTypes I.calldata
      = some (((∅ : Stele.Store).insert "t"
          (.address (Ethereum.AccountAddress.ofNat (callerArg0 I).toNat))).insert "n"
          (.int (Int.ofNat (callerArg1 I).toNat))) := by
  show decodeCalldata ["t", "n"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, calldataWord, callerArg0, callerArg1]
    using! decodeCalldata_addr_uint256_ok
      (cd := I.calldata) (x := "t") (y := "n") hsz68 hbig hcanon

theorem callerDecode_none_short {I : ExecutionEnv} (hsz4 : 4 ≤ I.calldata.size)
    (hshort : I.calldata.size < 68) :
    decodeCalldata (runTransition.params.map Param.name)
        (transitionSignature runTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["t", "n"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldata_addr_uint256_none_short
      (cd := I.calldata) (x := "t") (y := "n") hsz4 hshort

theorem callerDecode_none_noncanon {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size)
    (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (callerArg0 I).toNat < EVM.addressModulus) :
    decodeCalldata (runTransition.params.map Param.name)
        (transitionSignature runTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["t", "n"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, callerArg0]
    using decodeCalldata_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "t") (y := "n") hsz68 hbig hnc

theorem callerDecode_none_huge {I : ExecutionEnv} (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (runTransition.params.map Param.name)
        (transitionSignature runTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["t", "n"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldata_addr_uint256_none_huge
      (cd := I.calldata) (x := "t") (y := "n") hbig

/-- Memory after writing the (left-shifted) `pow2` selector to `mem[128]`. -/
def callerSelMem : ByteArray :=
  (UInt256.shiftLeft (UInt256.land ⟨4294967295⟩ ⟨1143701499⟩) ⟨224⟩).toByteArray.write 0
    solcFreePtrMem 128 32

/-- Memory after the encoder writes `n` at mem[132] (the full `pow2(n)` calldata at mem[128..164]). -/
def callerCalldataMem (I : ExecutionEnv) : ByteArray :=
  (callerArg1 I).toByteArray.write 0 callerSelMem 132 32

/-- The free-memory pointer the body MLOADs at offset 64 (carried symbolically; provably `⟨128⟩`). -/
def callerOutPtr (I : ExecutionEnv) : UInt256 :=
  if (⟨64⟩ : UInt256).toNat ≥ (callerCalldataMem I).size
  then ⟨0⟩
  else UInt256.ofNat (fromByteArrayBigEndian ((callerCalldataMem I).readWithPadding (⟨64⟩ : UInt256).toNat 32))

/-- `callerSelMem` is exactly the generic solc "store a word at `0x80`" memory (`solcReturnMem`)
    applied to the shifted selector, so its size / read-backs are the generic ones. -/
theorem callerSelMem_size : callerSelMem.size = 160 := solcReturnMem_size _

theorem callerSelMem_read64 : callerSelMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ :=
  solcReturnMem_read64 _

/-- The full `pow2(n)` calldata buffer is 164 bytes (`0x80 .. 0xa4`). -/
theorem callerCalldataMem_size (I : ExecutionEnv) : (callerCalldataMem I).size = 164 := by
  unfold callerCalldataMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [callerSelMem_size]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
      ByteArray.size_extract, callerSelMem_size, toByteArray_size]
  omega

/-- The free pointer (`mem[0x40]`) is untouched by the selector/arg writes: it still reads `0x80`. -/
theorem callerCalldataMem_read64 (I : ExecutionEnv) :
    (callerCalldataMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold callerCalldataMem
  rw [write32_read_below _ _ 132 64 (by rw [toByteArray_size]) (by rw [callerSelMem_size]; omega)
        (by omega), callerSelMem_read64]

/-- **The output pointer the `CALL` uses is `0x80`** — the byte-level coupling that ties the decoder's
    read region to the `CALL` out-region. -/
theorem callerOutPtr_eq (I : ExecutionEnv) : callerOutPtr I = ⟨128⟩ := by
  unfold callerOutPtr
  exact mloadFreePtrValue (by rw [callerCalldataMem_size]; decide)
    (callerCalldataMem_read64 I)

/-- `callerSelMem`'s bytes `[128:132]` are exactly the `pow2` selector — the high 4 bytes of the
    selector word `solc` `MSTORE`s at `0x80` (`selector << 224`). -/
theorem callerSelMem_selector : callerSelMem.extract 128 132 = pow2Selector := by
  rw [show callerSelMem
        = solcReturnMem (UInt256.shiftLeft (UInt256.land ⟨4294967295⟩ ⟨1143701499⟩) ⟨224⟩) from rfl,
      solcReturnMem_eq,
      extract_append_right_window _ _ _ _ (by rw [solcFreePtrMem_pad_size]),
      solcFreePtrMem_pad_size, show (128:ℕ) - 128 = 0 from rfl, show (132:ℕ) - 128 = 4 from rfl,
      toByteArray_eq_toBytesBE]
  decide +kernel

/-- **Encoding coupling (byte level).**  The 36 bytes the `CALL` sends (`mem[0x80 .. 0xa4]`) are
    exactly `selector ++ word(n)` — the selector in `[128:132]` and the argument word in `[132:164]`. -/
theorem callerCalldataMem_read128_36 (I : ExecutionEnv) :
    (callerCalldataMem I).readWithPadding 128 36 = pow2Selector ++ (callerArg1 I).toByteArray := by
  rw [readWithPadding_eq_extract' _ 128 36 (by norm_num) (by norm_num)
        (by rw [callerCalldataMem_size]), callerCalldataMem,
      write32_eq _ callerSelMem 132 (by rw [toByteArray_size]) (by rw [callerSelMem_size]; omega)]
  have hAsz : (callerSelMem.extract 0 132).size = 132 := by
    rw [ByteArray.size_extract, callerSelMem_size]; omega
  have hBsz : ((callerArg1 I).toByteArray.extract 0 32).size = 32 := by
    rw [ByteArray.size_extract, toByteArray_size]; omega
  have hPsz : (callerSelMem.extract 0 132 ++ (callerArg1 I).toByteArray.extract 0 32).size = 164 := by
    rw [ByteArray.size_append, hAsz, hBsz]
  have hBfull : (callerArg1 I).toByteArray.extract 0 32 = (callerArg1 I).toByteArray := by
    have h := @ByteArray.extract_zero_size (callerArg1 I).toByteArray
    rwa [toByteArray_size] at h
  rw [extract_append_left _ _ _ _ (by rw [hPsz]),
      extract_append_span _ _ 128 164 (by rw [hAsz]; omega) (by rw [hAsz]; omega), hAsz,
      extract_prefix _ 132 128 132 (by omega), callerSelMem_selector,
      extract_extract_BA, show (0:ℕ) + 0 = 0 from rfl,
      show min (0 + (164 - 132)) 32 = 32 from by omega, hBfull]

/-- **Encoding coupling (spec level).**  The Stele ABI's `encode? "pow2" [n]` produces exactly the
    36-byte buffer the bytecode sends to the `CALL`. -/
theorem callerEncode_eq (I : ExecutionEnv) :
    callerExternalABI.encode? "pow2" [.int (Int.ofNat (callerArg1 I).toNat)]
      = some ((callerCalldataMem I).readWithPadding 128 36) := by
  rw [callerCalldataMem_read128_36]
  show some (pow2Selector ++ UInt256.toByteArray (EVM.wordOfInt (Int.ofNat (callerArg1 I).toNat)))
      = some (pow2Selector ++ (callerArg1 I).toByteArray)
  rw [wordOfInt_ofNat_toNat]


/-- The clean-address mask is idempotent on a canonical argument: `addrMask & arg0 = arg0`. -/
theorem callerLand_target {I : ExecutionEnv}
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩) :
    UInt256.land addrMask (callerArg0 I) = callerArg0 I := by
  have heq : callerArg0 I = UInt256.land (callerArg0 I) addrMask := by
    by_contra hne
    simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, hne, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hclean
    exact absurd hclean (by decide)
  rw [u256_land_comm, ← heq]

/-- **Target coupling.**  The decoded address (`AccountAddress.ofNat arg0`) is exactly the
    `CALL` target the bytecode masks (`AccountAddress.ofUInt256 (addrMask & arg0)`). -/
theorem callerTarget_eq {I : ExecutionEnv}
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩) :
    EVM.address (AccountAddress.ofNat (callerArg0 I).toNat)
      = AccountAddress.ofUInt256 (UInt256.land addrMask (callerArg0 I)) := by
  rw [callerLand_target hclean]
  apply Fin.ext
  show (callerArg0 I).toNat % EVM.addressModulus % AccountAddress.size
      = (callerArg0 I).val % AccountAddress.size % AccountAddress.size
  rw [show EVM.addressModulus = AccountAddress.size from by decide]
  rfl

/-- The memory after the success decoder's free-pointer `MSTORE` at offset 64.  The result word at
    `[128, 160)` (where the CALL wrote `o`) is untouched, so `readWithPadding 128` is preserved. -/
def callerMem2 (o mem : ByteArray) : ByteArray :=
  (UInt256.add ⟨128⟩ (UInt256.land (UInt256.add (UInt256.ofNat o.size) ⟨31⟩)
    (UInt256.lnot ⟨31⟩))).toByteArray.write 0 mem 64 32

/-- **The clean-address check ⇒ canonical address.**  The bytecode's `eq(arg0, arg0 & 0xff…ff)`
    holding means `arg0`'s high bits are zero, i.e. `arg0 < 2¹⁶⁰` — exactly the Stele decoder's
    address-validity condition. -/
theorem callerArg0_canonical {I : ExecutionEnv}
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩) :
    (callerArg0 I).toNat < EVM.addressModulus := by
  have heq : callerArg0 I = UInt256.land (callerArg0 I) addrMask := by
    by_contra hne
    simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, hne, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hclean
    exact absurd hclean (by decide)
  have hlandle : ∀ a b : ℕ, Nat.land a b ≤ b := by
    intro a b
    refine Nat.le_of_testBit fun i hi => ?_
    change (a &&& b).testBit i = true at hi
    rw [Nat.testBit_and] at hi
    simp only [Bool.and_eq_true] at hi
    exact hi.2
  have hland : (callerArg0 I).toNat
      = Nat.land (callerArg0 I).toNat addrMask.toNat % EVM.twoPow 256 := by
    conv_lhs => rw [heq]
    rfl
  have hmod : Nat.land (callerArg0 I).toNat addrMask.toNat % EVM.twoPow 256
      = Nat.land (callerArg0 I).toNat addrMask.toNat :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (hlandle _ _) (by decide))
  have hmask : addrMask.toNat < EVM.addressModulus := by decide
  rw [hland, hmod]; exact lt_of_le_of_lt (hlandle _ _) hmask

/-! ## Storage coupling: the Stele `.assign stored := v` writes the same word the EVM `SSTORE` does -/


/-- **Whole-slot store.**  Storing `.int k` into the `stored` location (slot 0, offset 0, size 32)
    writes exactly the word `ofNat k` — i.e. the value the EVM `SSTORE`s. -/
theorem callerLocStore (evm' : EVM.State) (k : ℕ) :
    storageLocStore evm'
        { slot := ⟨0⟩, offset := 0, size := 32, hbound := by decide,
          bitOffset := .none,
          type := .int (.uint ⟨256, by decide⟩) } (.int (Int.ofNat k))
      = some (EVM.storageStore evm' evm'.executionEnv.codeOwner ⟨0⟩ (UInt256.ofNat k)) := by
  exact storageLocStore_uint256_ofNat evm' ⟨0⟩ k

/-- **The Stele `.assign stored := .int k` step.**  Dispatches to the storage write (the local
    `stored` is absent, `hbase`), producing the post-`SSTORE` EVM state. -/
theorem callerAssign (evm' : EVM.State) (L : Stele.Store) (k : ℕ) (hbase : L.get? "stored" = none) :
    assignStorageRef? callerConfig { contract := callerContract, locals := L } evm'
        .storage { base := "stored", steps := [] } (.int (Int.ofNat k))
      = .ok ({ contract := callerContract, locals := L },
             EVM.storageStore evm' evm'.executionEnv.codeOwner ⟨0⟩ (UInt256.ofNat k)) := by
  have her : evalStorageRef callerConfig { contract := callerContract, locals := L } evm'
      { base := "stored", steps := [] } = .ok { base := "stored", steps := [] } := by
    simp [evalStorageRef, bind, EvalResult.bind, pure]
  have hty : storageTypeAt? callerContract.storage { base := "stored", steps := [] } =
      some (.elem (.int (.uint ⟨256, by decide⟩))) := by
    simp [storageTypeAt?, callerContract]
  have hbackend : callerConfig.storageBackend =
      solidityStorageBackend Caller.callerStorageLayout := rfl
  have hloc : Caller.callerStorageLayout { base := "stored", steps := [] } =
      some (.leaf { slot := ⟨0⟩, offset := 0, size := 32, hbound := (by decide),
                    bitOffset := .none, type := .int (.uint ⟨256, (by decide)⟩) }) := rfl
  exact assignStorageRef_storage_scalar hbase her hty hbackend hloc
    (Or.inl ⟨_, rfl⟩) (callerLocStore evm' k)


theorem callerCanon_eq {I : ExecutionEnv} (hcanon : (callerArg0 I).toNat < EVM.addressModulus) :
    UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩ := by
  have hland : UInt256.land (callerArg0 I) addrMask = callerArg0 I := by
    apply u256_inj
    show Nat.land (callerArg0 I).toNat addrMask.toNat % EVM.twoPow 256 = (callerArg0 I).toNat
    rw [show addrMask.toNat = 2 ^ 160 - 1 from by decide,
        land_mask160 _ (by rw [show EVM.addressModulus = 2^160 from by decide] at hcanon; exact hcanon)]
    exact Nat.mod_eq_of_lt (by
      have hlt : (callerArg0 I).toNat < UInt256.size := (callerArg0 I).val.isLt
      simpa [UInt256.size, EVM.twoPow] using hlt)
  rw [hland]; exact u256_eq_refl (callerArg0 I)

/-! ## Decoded-store accessors and the canonical-execution coupling -/


abbrev callerDecStore (I : ExecutionEnv) : Stele.Store :=
  ((∅:Stele.Store).insert "t" (.address (AccountAddress.ofNat (callerArg0 I).toNat))).insert "n"
    (.int (Int.ofNat (callerArg1 I).toNat))
theorem callerStore_t (I : ExecutionEnv) :
    (callerDecStore I).get? "t" = some (.address (AccountAddress.ofNat (callerArg0 I).toNat)) := by
  rw [callerDecStore, store_get_ne _ _ (by decide), store_get_self]
theorem callerStore_n (I : ExecutionEnv) :
    (callerDecStore I).get? "n" = some (.int (Int.ofNat (callerArg1 I).toNat)) := by
  rw [callerDecStore, store_get_self]
theorem callerStore_stored (I : ExecutionEnv) (v : Value) :
    ((callerDecStore I).insert "tmp" v).get? "stored" = none := by
  rw [store_get_ne _ _ (by decide), callerDecStore, store_get_ne _ _ (by decide),
      store_get_ne _ _ (by decide), store_get_empty]


theorem callerWrite_size (I : ExecutionEnv) (o : ByteArray) (L : ℕ) (hL : L ≤ 32) (hLo : L ≤ o.size) :
    (o.write 0 (callerCalldataMem I) 128 L).size = 164 := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; rw [byteArray_write_len_zero]; exact callerCalldataMem_size I
  · rw [write_eq_gen o (callerCalldataMem I) 128 L (by omega) hLo (by rw [callerCalldataMem_size]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
      ByteArray.size_extract, callerCalldataMem_size]; omega
theorem callerWrite_read64 (I : ExecutionEnv) (o : ByteArray) (L : ℕ) (hL : L ≤ 32) (hLo : L ≤ o.size) :
    (o.write 0 (callerCalldataMem I) 128 L).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; rw [byteArray_write_len_zero]; exact callerCalldataMem_read64 I
  · rw [write_read_below_gen o (callerCalldataMem I) 128 L 64 (by omega) hLo
      (by rw [callerCalldataMem_size]; omega) (by omega), callerCalldataMem_read64]

/-! ## The Ξ traces

Each trace chains the block summaries generated from the runtime bytecode
(`RuntimeBlocks_00*.lean`, `scripts/scaffold.py blocks`); their instruction decodes come from the
kernel-checked disassembly in `Bytecode.lean`.  The `CALL` at pc 143 is a block boundary, stepped
over with `RD.call`. -/

open callerBlocks

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem callerX_callvalue_ne
    {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork callerBytecode g (initState σ g A I) := by
  have r0 : RD fork callerBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact caller_block_12 (by rd_stack)
    (caller_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

/-- `callvalue = 0 ∧ calldatasize < 4`: the size test jumps to the `0x29` (41) revert stub. -/
theorem callerX_cvz_short
    {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    RDrev fork callerBytecode g (initState σ g A I) := by
  have r0 : RD fork callerBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := caller_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact caller_block_41 (by rd_stack)
    (caller_block_15_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1)

/-- `calldatasize ≥ 4, wrong selector`: the selector compare (`EQ = 0`) falls through to the
    revert stub at `0x29` (41). -/
theorem callerX_cvz_revertB
    {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < Ethereum.UInt256.size)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = false) :
    RDrev fork callerBytecode g (initState σ g A I) := by
  have r0 : RD fork callerBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := caller_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := caller_block_15_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1
  have r3 := caller_block_25_fallthrough (by rd_stack)
    (by erw [callerEvmSelector hsz]; simp [hmatch]; rfl) r2
  exact caller_block_41 (by rd_stack) r3

/-- **Dispatcher → argument decoder (pc 45 → 348).**  `run`'s wrapper pushes the two return
    addresses (`66` after decode, `71` after the body) and `[headStart = 4, dataEnd]`, and jumps
    into solc's `abi_decode_tuple_(address,uint256)` at pc 348. -/
theorem callerX_toDecoder {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork callerBytecode I g (initState σ g A I) ⟨348⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨66⟩, ⟨71⟩, callerSelWord I]
        solcFreePtrMem aw ByteArray.empty σ k C := by
  have r0 : RD fork callerBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := caller_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := caller_block_15_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1
  have r3 := caller_block_25_taken (by rd_stack)
    (by erw [callerEvmSelector hsz, ite_eq_left hmatch]; decide) r2
  have r4 := caller_block_45 (by rd_stack) r3
  simp only [rd_block] at r4
  rw [uadd_lit_usub_ofNat_lit hsz hsize] at r4
  exact ⟨_, _, _, r4⟩

/-- The decoder's length check fails (`SLT(size − 4, 64) = 1`): the decoder reverts at pc 203.
    Shared by the short- and huge-argument traces. -/
theorem callerX_decodeLenFail {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩) :
    RDrev fork callerBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r⟩ := callerX_toDecoder (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize hmatch
  have r1 := caller_block_348_fallthrough (by rd_stack) (by erw [hslt]; decide) r
  exact caller_block_203 (by rd_stack) (caller_block_362 (by rd_stack) r1)

theorem callerX_shortarg {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    RDrev fork callerBytecode g (initState σ g A I) :=
  callerX_decodeLenFail hcode hwv hsz hsize hmatch (solcDecodeLenCheckShort_4_64 hsz hshort hsize)

theorem callerX_hugearg {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    RDrev fork callerBytecode g (initState σ g A I) :=
  callerX_decodeLenFail hcode hwv hsz hsize hmatch (solcDecodeLenCheckHuge_4_64 hbig hsize)

/-- A non-canonical address argument: the decoder's clean-address check
    `eq(arg0, arg0 & 0xff…ff)` fails and it reverts at pc 271. -/
theorem callerX_noncanon {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsz68 : 68 ≤ I.calldata.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hnc : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨0⟩) :
    RDrev fork callerBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  obtain ⟨_, _, _, r⟩ := callerX_toDecoder (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize hmatch
  -- bounds check, then load and clean `arg0`
  have r1 := caller_block_370 (by rd_stack)
    (caller_block_348_taken (by rd_stack) (by erw [hslt]; decide) r)
  have r2 := caller_block_238 (by rd_stack) <| caller_block_255 (by rd_stack) <|
    caller_block_277 (by rd_stack) r1
  have r3 := caller_block_248 (by rd_stack) (by jump_dest) <|
    caller_block_207 (by rd_stack) (by jump_dest) r2
  exact caller_block_271 (by rd_stack) (caller_block_264_fallthrough (by rd_stack) hnc r3)

/-- **The argument decoder (pc 348 → 66).**  The length check passes, `arg0` is loaded and passes
    the clean-address check, `arg1` is loaded and validated; the decoder returns to pc 66 with
    `[arg1, arg0, 71, sel]`. -/
theorem callerX_decoded {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsz68 : 68 ≤ I.calldata.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩) :
    ∃ aw k C, RD fork callerBytecode I g (initState σ g A I) ⟨66⟩
        [callerArg1 I, callerArg0 I, ⟨71⟩, callerSelWord I]
        solcFreePtrMem aw ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  obtain ⟨_, _, _, r⟩ := callerX_toDecoder (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize hmatch
  -- bounds check, then load and clean `arg0`
  have r1 := caller_block_370 (by rd_stack)
    (caller_block_348_taken (by rd_stack) (by erw [hslt]; decide) r)
  have r2 := caller_block_238 (by rd_stack) <| caller_block_255 (by rd_stack) <|
    caller_block_277 (by rd_stack) r1
  have r3 := caller_block_248 (by rd_stack) (by jump_dest) <|
    caller_block_207 (by rd_stack) (by jump_dest) r2
  -- the clean-address check passes; return `arg0`
  have r4 := caller_block_274 (by rd_stack) (by jump_dest) <|
    caller_block_264_taken (by rd_stack) (by erw [hclean]; decide) r3
  have r5 := caller_block_383 (by rd_stack) <| caller_block_291 (by rd_stack) (by jump_dest) r4
  -- load `arg1`, validate it (a no-op for `uint256`) and return both
  have r6 := caller_block_297 (by rd_stack) (by jump_dest) <| caller_block_306 (by rd_stack) <|
    caller_block_328 (by rd_stack) r5
  have r7 := caller_block_325 (by rd_stack) (by jump_dest) <|
    caller_block_315_taken (by rd_stack) (by rw [u256_eq_refl]; decide) r6
  have r8 := caller_block_400 (by rd_stack) (by jump_dest) <|
    caller_block_342 (by rd_stack) (by jump_dest) r7
  exact ⟨_, _, _, r8⟩

/-- **Body up to the `CALL` (pc 66 → 143).**  Encode `pow2(n)` into memory (`selector` at
    `0x80`, `n` at `0x84`), set up the `CALL` arguments (out region = the free pointer `0x80`,
    32 bytes) and push the remaining gas. -/
theorem callerX_toCall {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsz68 : 68 ≤ I.calldata.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩) :
    ∃ gv aw k C, RD fork callerBytecode I g (initState σ g A I) ⟨143⟩
        [gv, UInt256.land addrMask (callerArg0 I), ⟨0⟩, callerOutPtr I,
          UInt256.sub ⟨164⟩ (callerOutPtr I), callerOutPtr I, ⟨32⟩, ⟨164⟩, ⟨1143701499⟩,
          UInt256.land addrMask (callerArg0 I), callerArg1 I, callerArg0 I, ⟨71⟩,
          callerSelWord I]
        (callerCalldataMem I) aw ByteArray.empty σ k C := by
  obtain ⟨_, _, _, r⟩ := callerX_decoded (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize hsz68 hszhi hmatch hclean
  have hp : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ := by decide +kernel
  have r1 := caller_block_73 (by rd_stack) (caller_block_66 (by rd_stack) r)
  simp only [rd_block] at r1
  rw [hp] at r1
  have r2 := caller_block_297 (by rd_stack) (by jump_dest) <| caller_block_410 (by rd_stack) <|
    caller_block_425 (by rd_stack) r1
  have r3 := caller_block_444 (by rd_stack) (by jump_dest) <|
    caller_block_419 (by rd_stack) (by jump_dest) r2
  have r4 := caller_block_130 (by rd_stack) r3
  exact ⟨_, _, _, _, r4⟩

/-- **The opaque CALL, packaged for the assembly.**  `RD.call` (value 0) steps over the `CALL`:
    the post-`CALL` cursor at pc 144 **together with** the Stele-side `typedCallViaEVM` fact built
    from the *same* `Θ`-link — the coincidence that lets the EVM and Stele sub-calls share
    `(z, σ', o)`.  No assumption about the callee's code. -/
theorem callerX_postCall {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsz68 : 68 ≤ I.calldata.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩)
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap) (z : Bool) (o : ByteArray)
      (A' : Substate) (aw : UInt256) (k' C' : ℕ),
      RD fork callerBytecode I g (initState σ g A I) ⟨144⟩
        ((if z then ⟨1⟩ else ⟨0⟩) ::
          ⟨164⟩ :: ⟨1143701499⟩ :: UInt256.land addrMask (callerArg0 I) :: callerArg1 I ::
          callerArg0 I :: ⟨71⟩ :: callerSelWord I :: [])
        (o.write 0 (callerCalldataMem I) (callerOutPtr I).toNat
          (min (⟨32⟩ : UInt256) (UInt256.ofNat o.size)).toNat) aw o σ' k' C'
    ∧ typedCallViaEVM fork callerConfig (initState σ g A I)
        (EVM.address (AccountAddress.ofNat (callerArg0 I).toNat)) "pow2" 0
        [.int (Int.ofNat (callerArg1 I).toNat)]
        (z, { initState σ g A I with
                accountMap := σ', substate := A' }, o) true
    ∧ o.size < UInt256.size := by
  obtain ⟨_, _, _, _, r143⟩ := callerX_toCall (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize hsz68 hszhi hmatch hclean
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd144, hosz⟩ :=
    r143.call ((Examples.Caller.Bytecode.decodes_code (t := 130) rfl).drop 11 143 rfl).head
      hdepth (by evm_ov)
  obtain ⟨g'', A', hΘ⟩ := hΘ
  refine ⟨σ', z, o, A', _, k', C', rd144, ?_, hosz⟩
  -- the Stele-side coincidence, fed the same `Θ`-link
  refine callCoincides (A_in := A_in) (g'' := g'') (callGas := callGas) (callPerm := true)
    (targetWord := UInt256.land addrMask (callerArg0 I))
    (mem := callerCalldataMem I) (inOff := callerOutPtr I)
    (inSize := UInt256.sub ⟨164⟩ (callerOutPtr I))
    (hdepth := fun h => absurd hdepth (by rw [show I.depth = (1024 : Fin 1025) from h]; decide))
    (htgt := callerTarget_eq hclean) (hcd := ?_) (hΘ := ?_)
  · rw [show (callerOutPtr I).toNat = 128 from by rw [callerOutPtr_eq]; decide,
        show (UInt256.sub ⟨164⟩ (callerOutPtr I)).toNat = 36 from by rw [callerOutPtr_eq]; decide]
    exact callerEncode_eq I
  · simpa [initState] using hΘ

/-- Call-depth limit: the `CALL` pushes `0` without running the callee, and the run reverts. -/
theorem callerX_callDepthLimit {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsz68 : 68 ≤ I.calldata.size) (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩)
    (hdepth : I.depth = 1024) :
    RDrev fork callerBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, _, r143⟩ := callerX_toCall (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz hsize hsz68 hszhi hmatch hclean
  obtain ⟨_, _, r144⟩ := r143.callDepthLimit
    ((Examples.Caller.Bytecode.decodes_code (t := 130) rfl).drop 11 143 rfl).head hdepth
    (by evm_ov)
  exact caller_block_151 (by rd_stack) (caller_block_144_fallthrough (by rd_stack) (by decide) r144)

/-- **Post-call failure tail** (`z = false`): `iszero(success)` falls into the
    `RETURNDATACOPY … REVERT` bail-out at pc 151, independent of the (opaque) return data. -/
theorem callerX_postRevert {σ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ} {rest : List UInt256}
    (rd : RD fork callerBytecode I g (initState σ g A I) ⟨144⟩
            (⟨0⟩ :: rest) mem aw rdata acc k C)
    (hov : rest.length + 4 ≤ 1024) :
    RDrev fork callerBytecode g (initState σ g A I) :=
  caller_block_151 (by rd_stack) (caller_block_144_fallthrough (by rd_stack) (by decide) rd)

/-- **Post-call success prefix** (`z = true`): `iszero(success)` is false, so control jumps to
    pc 158, which drops the dead stack words, reads the free pointer (`hfp`), bumps it past the
    return data (`RETURNDATASIZE`) and calls the return-data decoder at pc 470. -/
theorem callerX_succ_to470 {σ A I} {g : Sat256}
    {σx : AccountMap}
    {mem : ByteArray} {o : ByteArray} {aw : UInt256} {k C : ℕ}
    {d0 d1 d2 arg1 arg0 sel : UInt256}
    (rd144 : RD fork callerBytecode I g (initState σ g A I) ⟨144⟩
            (⟨1⟩ :: d0 :: d1 :: d2 :: arg1 :: arg0 :: ⟨71⟩ :: sel :: []) mem aw o σx k C)
    (hfp : memLoad (UInt256.ofNat 64) mem = ⟨128⟩) :
    ∃ aw' k' C', RD fork callerBytecode I g (initState σ g A I) ⟨470⟩
      [⟨128⟩, UInt256.add ⟨128⟩ (UInt256.ofNat o.size), ⟨194⟩, arg1, arg0, ⟨71⟩, sel]
      (callerMem2 o mem) aw' o σx k' C' := by
  have r := caller_block_158 (by rd_stack) <|
    caller_block_144_taken (by rd_stack) (by decide) rd144
  simp only [rd_block] at r
  rw [hfp] at r
  exact ⟨_, _, _, r⟩

/-- **Success-path under-length / huge return data**: the decoder's signed length check
    `slt(|o|, 32) = 1` falls into the bail-out at pc 203 ⇒ `RDrev` — matching Stele's
    `externalCallReturnDecodeRevert`. -/
theorem callerX_succ_revert {σ A I} {g : Sat256}
    {acc : AccountMap}
    {mem2 : ByteArray} {o : ByteArray} {aw : UInt256} {k C : ℕ} {arg1 arg0 sel : UInt256}
    (rd : RD fork callerBytecode I g (initState σ g A I) ⟨470⟩
            [⟨128⟩, UInt256.add ⟨128⟩ (UInt256.ofNat o.size), ⟨194⟩, arg1, arg0, ⟨71⟩, sel]
            mem2 aw o acc k C)
    (hslt : UInt256.slt (UInt256.sub (UInt256.add ⟨128⟩ (UInt256.ofNat o.size)) ⟨128⟩) ⟨32⟩
      = ⟨1⟩) :
    RDrev fork callerBytecode g (initState σ g A I) :=
  caller_block_203 (by rd_stack) <| caller_block_483 (by rd_stack) <|
    caller_block_470_fallthrough (by rd_stack) (by erw [hslt]; decide) rd

/-- **The success decoder, chained (144 → STOP).**  Given the post-call cursor (`z = true`), the
    free-pointer read `hfp`, the result-region read `hword`, and the size bound, the return-data
    decoder loads the result word from memory (`MLOAD` at pc 453), validates it, and the body
    `SSTORE`s it to slot 0 and `STOP`s ⇒ `RDret (σ[slot0 := decode o])`; in static mode the run
    halts at the `SSTORE`. -/
theorem callerX_successChain {σ A I} {g : Sat256}
    {σx : AccountMap}
    {mem : ByteArray} {o : ByteArray} {aw : UInt256} {k C : ℕ} {arg1 arg0 sel d0 d1 d2 : UInt256}
    (rd144 : RD fork callerBytecode I g (initState σ g A I) ⟨144⟩
            (⟨1⟩ :: d0 :: d1 :: d2 :: arg1 :: arg0 :: ⟨71⟩ :: sel :: []) mem aw o σx k C)
    (ho32 : 32 ≤ o.size) (ho : o.size < 2 ^ 255)
    (hfp : memLoad (UInt256.ofNat 64) mem = ⟨128⟩)
    (hword : mem.readWithPadding 128 32 = o.extract 0 32) (hmsz : 160 ≤ mem.size) :
    (I.perm = true ∧ RDret fork callerBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σx ⟨0⟩
              (UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32))))
      ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork callerBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, _, r470⟩ := callerX_succ_to470 rd144 hfp
  have hword2 : (callerMem2 o mem).readWithPadding 128 32 = o.extract 0 32 := by
    rw [callerMem2, write32_read_above _ _ 64 128 (by rw [toByteArray_size]) (by omega)
      (by omega) (by omega), hword]
  have hmsz2 : 128 < (callerMem2 o mem).size := by
    rw [callerMem2, write32_eq _ _ _ (by rw [toByteArray_size]) (by omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
      ByteArray.size_extract, toByteArray_size]
    omega
  have hw : memLoad ⟨128⟩ (callerMem2 o mem)
      = UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32)) := by
    have h128 : (⟨128⟩ : UInt256).toNat = 128 := rfl
    unfold memLoad
    split_ifs with h
    · exfalso; rw [h128] at h; omega
    · rw [h128, hword2]
  -- length check passes; load the word, validate it (a no-op for `uint256`) and return it
  have r1 := caller_block_450 (by rd_stack) <| caller_block_491 (by rd_stack) <|
    caller_block_470_taken (by rd_stack)
      (by erw [solcDecodeEndLenCheckOk_128_32 ho32 ho]; decide) r470
  simp only [rd_block] at r1
  erw [hw] at r1
  have r2 := caller_block_297 (by rd_stack) (by jump_dest) <| caller_block_306 (by rd_stack) r1
  have r3 := caller_block_325 (by rd_stack) (by jump_dest) <|
    caller_block_315_taken (by rd_stack) (by rw [u256_eq_refl]; decide) r2
  have r4 := caller_block_504 (by rd_stack) (by jump_dest) <|
    caller_block_464 (by rd_stack) (by jump_dest) r3
  -- `stored = result`, then return to pc 71 and `STOP`
  by_cases hp : I.perm = true
  · obtain ⟨_, _, r5⟩ := caller_block_194 (by rd_stack) hp (by jump_dest) r4
    exact Or.inl ⟨hp, caller_block_71 (by rd_stack) r5⟩
  · -- static mode: `JUMPDEST; PUSH0; DUP2; SWAP1` and the `SSTORE` halts
    have hpf : I.perm = false := by simpa using hp
    simp only [rd_block] at r4
    have d0 := Examples.Caller.Bytecode.decodes_code (t := 194) rfl
    have r5 := r4.jumpdest d0.head (by evm_ov)
    have d1 := d0.next 1 rfl
    have r6 := r5.push0 d1.head (by evm_ov)
    have d2 := d1.next 1 rfl
    have r7 := r6.dup2 d2.head (by evm_ov)
    have d3 := d2.next 1 rfl
    have r8 := r7.swap1 d3.head (by evm_ov)
    exact Or.inr ⟨hpf, RD.sstoreStatic r8 hpf (d3.next 1 rfl).head (by evm_ov)⟩

-- The direct post-state account-map bridge lives next to `RDret.reEquivExecution` in
-- `Reasoning/Dispatch.lean`.

set_option maxHeartbeats 1000000 in
theorem callerExec_canonical {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size) (hdepth : I.depth.val < 1024)
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hclean : UInt256.eq (callerArg0 I) (UInt256.land (callerArg0 I) addrMask) = ⟨1⟩) :
    runtimeRefinementFor fork callerConfig callerContract
      σ g.toUInt256 A I := by
  have hcanon := callerArg0_canonical hclean
  have hd : dispatchMsg callerContract I.calldata = some runTransition := by
    rw [callerDispatch.eq, if_pos hmatch]
  have hdec := callerDecode_n hsz68 hbig hcanon
  obtain ⟨σ', z, o, A', aw', k', C', rd144, hcoin, hosize⟩ :=
    callerX_postCall (σ := σ)       (A := A) (I := I) (g := g) hcode hwv (by omega) hsize hsz68 hbig hmatch hclean
      hdepth
  cases z
  · -- z = false: external call failed ⇒ revert
    simp only [Bool.false_eq_true, if_false] at rd144 hcoin
    refine (callerX_postRevert rd144 (by simp)).reEquivExecutionRevert hcode hd hdec ?_
    exact callerBodyExtFail _ (callerDecStore I) (by exact hwv) (callerStore_t I)
      (callerStore_n I) hcoin
  · -- z = true
    simp only [if_true] at rd144 hcoin
    by_cases ho255 : o.size < 2 ^ 255
    · by_cases ho32 : 32 ≤ o.size
      · -- success: `32 ≤ |o| < 2^255`
        rw [callerOutPtr_eq, show (⟨128⟩:UInt256).toNat = 128 from by decide,
            u256_min32_ofNat_toNat_of_ge32 o.size ho32 hosize] at rd144
        have hmsz : 160 ≤ (o.write 0 (callerCalldataMem I) 128 32).size := by
          have := callerWrite_size I o 32 (by omega) ho32; omega
        have hfp : memLoad (UInt256.ofNat 64) (o.write 0 (callerCalldataMem I) 128 32) = ⟨128⟩ := by
          exact mloadFreePtrValue (by rw [callerWrite_size I o 32 (by omega) ho32]; decide) (callerWrite_read64 I o 32 (by omega) ho32)
        have hword : (o.write 0 (callerCalldataMem I) 128 32).readWithPadding 128 32 = o.extract 0 32 :=
          write32_read_back o (callerCalldataMem I) 128 ho32 (by rw [callerCalldataMem_size]; omega)
        have hrd := callerX_successChain rd144 ho32 ho255 hfp hword hmsz
        -- Stele body
        set evmP : EVM.State := { initState σ g A I with
          accountMap := σ', substate := A' } with hevmP
        set kw := fromByteArrayBigEndian (o.extract 0 32) with hkw
        have hassign := callerAssign evmP ((callerDecStore I).insert "tmp" (.int (Int.ofNat kw))) kw
          (callerStore_stored I _)
        have hdecv : callerConfig.externalABI.decode? "pow2" o = some [(.int (Int.ofNat kw))] := by
          show defaultDecodeReturn? "pow2" o = _
          simpa [defaultDecodeReturn?, ← hkw, Int.ofNat_eq_natCast] using
            decodeReturnValues_uint256_ok (returndata := o) ho32 ho255
        by_cases hperm : I.perm = true
        · have hbody := callerBodySuccess (initState σ g A I)
            (callerDecStore I) (by exact hwv) (callerStore_t I) (callerStore_n I)
            hcoin hdecv hassign (by simp only [hevmP, initState]; exact hperm)
          exact RDret.reEquivExecutionGen hcode (permSplit_true hperm hrd) hd hdec hbody
            (by rw [storageStore_accountMap]; simp [evmP, initState])
            (returnEquiv.fallthrough rfl rfl (by
              simp [runTransition, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
                abiTupleHeadSize?]; rfl))
        · -- static mode: both sides halt at the store of the decoded result
          have hpf : I.perm = false := by simpa using hperm
          have hbody := callerBodyStatic (initState σ g A I)
            (callerDecStore I) (by exact hwv) (callerStore_t I) (callerStore_n I)
            hcoin hdecv hassign (by simp only [hevmP, initState]; exact hpf)
          exact (permSplit_false hpf hrd).reEquivStaticHalt hcode hd hdec hbody
      · -- `|o| < 32`: decode reverts
        rw [not_le] at ho32
        rw [callerOutPtr_eq, show (⟨128⟩:UInt256).toNat = 128 from by decide,
            u256_min32_ofNat_toNat_of_lt32 o.size ho32] at rd144
        have hfp2 : memLoad (UInt256.ofNat 64) (o.write 0 (callerCalldataMem I) 128 o.size) = ⟨128⟩ := by
          exact mloadFreePtrValue
            (by rw [callerWrite_size I o o.size (by omega) (by omega)]; decide) (callerWrite_read64 I o o.size (by omega) (by omega))
        obtain ⟨_, _, _, rd470⟩ := callerX_succ_to470 rd144 hfp2
        refine (callerX_succ_revert rd470 (solcDecodeEndLenCheckShort_128_32 ho32)).reEquivExecutionRevert
          hcode hd hdec ?_
        have hdecn : callerConfig.externalABI.decode? "pow2" o = none := by
          show defaultDecodeReturn? "pow2" o = none
          simpa [defaultDecodeReturn?] using
            decodeReturnValues_uint256_none_short (returndata := o) ho32
        exact callerBodyDecodeRevert _ (callerDecStore I) (by exact hwv) (callerStore_t I)
          (callerStore_n I) hcoin hdecn
    · -- `2^255 ≤ |o| < 2^256`: the ABI decoder and solc signed check both revert.
      have hhi : 2 ^ 255 ≤ o.size := by omega
      have ho32 : 32 ≤ o.size := by omega
      rw [callerOutPtr_eq, show (⟨128⟩:UInt256).toNat = 128 from by decide,
          u256_min32_ofNat_toNat_of_ge32 o.size ho32 hosize] at rd144
      have hfp : memLoad (UInt256.ofNat 64) (o.write 0 (callerCalldataMem I) 128 32) = ⟨128⟩ := by
        exact mloadFreePtrValue (by rw [callerWrite_size I o 32 (by omega) ho32]; decide) (callerWrite_read64 I o 32 (by omega) ho32)
      obtain ⟨_, _, _, rd470⟩ := callerX_succ_to470 rd144 hfp
      refine (callerX_succ_revert rd470
        (solcDecodeEndLenCheckHuge_128_32 hhi hosize)).reEquivExecutionRevert hcode hd hdec ?_
      have hdecn : callerConfig.externalABI.decode? "pow2" o = none := by
        show defaultDecodeReturn? "pow2" o = none
        simpa [defaultDecodeReturn?] using
          decodeReturnValues_uint256_none_huge (returndata := o) hhi
      exact callerBodyDecodeRevert _ (callerDecStore I) (by exact hwv) (callerStore_t I)
        (callerStore_n I) hcoin hdecn

/-! ## The `callvalue = 0` Stele coupling -/

theorem callerReEquiv_callvalueZero
    {σ A I} {g : Sat256}
    (hcode : I.code = callerBytecode) (hsize : I.calldata.size < Ethereum.UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) :
    runtimeRefinementFor fork callerConfig callerContract
      σ g.toUInt256 A I := by
  by_cases hsz : I.calldata.size < 4
  · exact (callerX_cvz_short hcode hwv hsz).reEquivNoDispatch hcode (callerDispatch.none_short hsz)
  · rw [not_lt] at hsz
    by_cases hmatch : ((⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ : ByteArray) == I.calldata.extract 0 4) = true
    · -- matching selector → dispatch succeeds
      have hd : dispatchMsg callerContract I.calldata = some runTransition := by
        rw [callerDispatch.eq, if_pos hmatch]
      by_cases hsz68 : 68 ≤ I.calldata.size
      · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
        · by_cases hcanon : (callerArg0 I).toNat < EVM.addressModulus
          · -- valid decode: the external call executes; its outcome depends only on the depth limit
            by_cases hdepth : I.depth.val < 1024
            · exact callerExec_canonical hcode hwv hsize hdepth hsz68 hbig hmatch
                (callerCanon_eq hcanon)
            · -- call-depth limit reached ⇒ the `CALL` returns 0 immediately (both sides revert)
              rw [not_lt] at hdepth
              have hdepth1024 : I.depth = 1024 := Fin.ext (by have := I.depth.isLt; omega)
              refine (callerX_callDepthLimit hcode hwv (by omega) hsize hsz68 hbig hmatch
                  (callerCanon_eq hcanon) hdepth1024).reEquivExecutionRevert hcode hd
                (callerDecode_n hsz68 hbig hcanon) ?_
              have hdepthInit :
                  (initState σ g A I).executionEnv.depth = 1024 := by
                simpa [initState] using hdepth1024
              exact callerBodyExtFail _ (callerDecStore I) (by exact hwv) (callerStore_t I)
                (callerStore_n I)
                (callNotMade_depthLimit
                  (cfg := callerConfig)
                  (evm := initState σ g A I)
                  (tgt := EVM.address (AccountAddress.ofNat (callerArg0 I).toNat))
                  (name := "pow2")
                  (args := [.int (Int.ofNat (callerArg1 I).toNat)])
                  (callPerm := true)
                  (callerEncode_eq I) hdepthInit)
          · exact (callerX_noncanon hcode hwv (by omega) hsize hsz68 hbig hmatch
                (uInt256_eq_zero_of_ne
                  (fun he => hcanon (callerArg0_canonical he)))).reEquivDecodingFailed
              hcode hd (callerDecode_none_noncanon hsz68 hbig hcanon)
        · rw [not_lt] at hbig
          exact (callerX_hugearg hcode hwv (by omega) hsize hbig hmatch).reEquivDecodingFailed
            hcode hd (callerDecode_none_huge hbig)
      · rw [not_le] at hsz68
        exact (callerX_shortarg hcode hwv hsz hsize hsz68 hmatch).reEquivDecodingFailed
          hcode hd (callerDecode_none_short hsz hsz68)
    · rw [Bool.not_eq_true] at hmatch
      exact (callerX_cvz_revertB hcode hwv hsz hsize hmatch).reEquivNoDispatch hcode
        (callerDispatch.none_nomatch hmatch)

/-! ## The correctness statement -/

/-- The runtime bytecode refines the Stele specification, for every initial state. -/
theorem callerCorrect :
    runtimeRefinement callerConfig callerBytecode callerContract := by
  refine ⟨fun fork _hfork σ g A I
      hcode hsize => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · exact callerReEquiv_callvalueZero (g := Sat256.ofUInt256 g) hcode hsize hwv
  · exact (callerX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivNonPayable hcode rfl rfl
      fun _ca => bodyReverts_nonPayable (by simp only [initState]; exact hwv)

/-! ## Constructor and full-contract equivalence -/

def callerInitReturnMem : ByteArray :=
  (callerInitcode).write 12 ByteArray.empty 0 567

theorem callerBytecode_size : callerBytecode.size = 567 := by
  decide +kernel

theorem callerInitcode_runtime_window :
    (callerInitcode).extract 12 (12 + 567) = callerBytecode :=
  ByteArray.extract_append_eq_right (by decide +kernel)
    (by rw [callerBytecode_size]; decide +kernel)

theorem callerFinal_read :
    callerInitReturnMem.readWithPadding 0 567 = callerBytecode := by
  unfold callerInitReturnMem
  rw [write0_read_back_from_gen callerInitcode ByteArray.empty 12 567
    (by decide)
    (by rw [callerInitcode, ByteArray.size_append, callerBytecode_size]; decide +kernel)
    (by decide)]
  exact callerInitcode_runtime_window

open callerCreationBlocks in
/-- The initcode is one block over `callerCreationBytecode ++ callerBytecode`: `CODECOPY` the
    runtime (the tail) to memory 0 and `RETURN` it. -/
theorem callerInitcodeRun {σ A I} {g : Sat256}
    (hcode : I.code = callerInitcode) :
    RDret fork callerInitcode g
      (initState σ g A I) σ
      callerBytecode := by
  have r0 : RD fork callerInitcode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r := callerCreation_block_0 (by rd_stack) r0
  change RDret fork callerInitcode g _ σ (callerInitReturnMem.readWithPadding 0 567) at r
  rwa [callerFinal_read] at r

/-- The creation/initcode bytecode refines the Stele constructor specification. -/
theorem callerConstructorCorrect :
    typedConstructorRefinement callerConfig callerInitcode callerContract (fun _ => callerBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl (fun hcode => callerInitcodeRun hcode)

/-- The full contract equivalence combines constructor/initcode and runtime equivalence. -/
theorem callerContractCorrect :
    contractRefinement callerConfig callerInitcode callerContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl (fun hcode => callerInitcodeRun hcode)
    callerCorrect

end Caller

