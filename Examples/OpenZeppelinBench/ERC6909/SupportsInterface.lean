import Reasoning.ABIViews
import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Examples.OpenZeppelinBench.AccessControl.SupportsInterface
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## `supportsInterface(bytes4)` -/

def supportsInterfaceArgBytes (I : ExecutionEnv) : List UInt8 :=
  ((I.calldata.toList.drop 4).take 32).take 4

def supportsInterfaceArgWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes 4 32)

abbrev supportsInterfaceWord (I : ExecutionEnv) : UInt256 :=
  OpenZeppelinBench.AccessControl.supportsInterfaceWord I

abbrev supportsInterfaceBytes (I : ExecutionEnv) : List UInt8 :=
  supportsInterfaceArgBytes I

abbrev supportsInterfaceMask : UInt256 :=
  OpenZeppelinBench.AccessControl.supportsInterfaceMask

abbrev ierc6909IdWord : UInt256 :=
  UInt256.shiftLeft (⟨0x0f632fb3⟩ : UInt256) ⟨224⟩

abbrev ierc165IdWord : UInt256 :=
  OpenZeppelinBench.AccessControl.ierc165IdWord

def supportsInterfaceStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "interfaceId" (.fixedBytes bytes4Width (supportsInterfaceArgBytes I))

def supportsInterfaceResult (I : ExecutionEnv) : Bool :=
  (supportsInterfaceArgBytes I == [0x0f, 0x63, 0x2f, 0xb3]) ||
    (supportsInterfaceArgBytes I == [0x01, 0xff, 0xc9, 0xa7])

def supportsInterfaceResultWord (I : ExecutionEnv) : UInt256 :=
  if supportsInterfaceResult I then ⟨1⟩ else ⟨0⟩

theorem erc6909SupportsInterfaceSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_supportsInterface {cd : ByteArray}
    (hsel : ((⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some supportsInterfaceTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [allowanceTransition, approveTransition, balanceOfTransition, isOperatorTransition,
      setOperatorTransition])
    (post := [transferTransition, transferFromTransition]) rfl rfl ?_
    (by rw [selectorOf, erc6909SupportsInterfaceSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909BalanceOfSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909IsOperatorSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909SetOperatorSelectorBytes, hcd]; decide

theorem erc6909Decode_supportsInterface_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ()) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata =
        some (supportsInterfaceStore I) := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = some (supportsInterfaceStore I)
  simpa [supportsInterfaceStore, supportsInterfaceArgBytes, calldataBytes4Arg, bytes4, bytes4Width,
    abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_ok (cd := I.calldata) (x := "interfaceId") hsz36 hbig hpad

theorem erc6909Decode_supportsInterface_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = none
  simpa [bytes4, bytes4Width, abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_none_short (cd := I.calldata) (x := "interfaceId") hsz4 hshort

theorem erc6909Decode_supportsInterface_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = none
  simpa [bytes4, bytes4Width, abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_none_huge (cd := I.calldata) (x := "interfaceId") hbig

theorem erc6909Decode_supportsInterface_none_pad {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = none
  simpa [bytes4, bytes4Width, abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_none_pad (cd := I.calldata) (x := "interfaceId") hsz36 hbig hpad


theorem supportsInterfaceEqOne_of_padding {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ()) :
    UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨1⟩ := by
  have hclean :
      UInt256.land (supportsInterfaceWord I) supportsInterfaceMask = supportsInterfaceWord I :=
    OpenZeppelinBench.AccessControl.supportsInterfaceClean_of_mod_zero _
      (OpenZeppelinBench.AccessControl.supportsInterfaceModZero_of_padding hsz36 hpad)
  rw [hclean]
  exact uInt256_eq_self _

theorem supportsInterfaceEqZero_of_padding_none {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none) :
    UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩ := by
  apply uInt256_eq_zero_of_ne
  intro heq
  have hword :
      supportsInterfaceWord I =
        UInt256.land (supportsInterfaceWord I) supportsInterfaceMask :=
    Reasoning.Theory.uInt256_eq_one_eq heq
  exact (OpenZeppelinBench.AccessControl.supportsInterfaceModNeZero_of_padding_none hsz36 hpad)
    (OpenZeppelinBench.AccessControl.supportsInterfaceModZero_of_land_eq _ hword.symm)

theorem supportsInterfaceMaskedWord_toNat {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask).toNat =
      fromBytesBigEndian (supportsInterfaceBytes I) * 2 ^ 224 := by
  change (UInt256.land (OpenZeppelinBench.AccessControl.supportsInterfaceWord I)
      OpenZeppelinBench.AccessControl.supportsInterfaceMask).toNat =
    fromBytesBigEndian (OpenZeppelinBench.AccessControl.supportsInterfaceBytes I) * 2 ^ 224
  exact OpenZeppelinBench.AccessControl.supportsInterfaceMaskedWord_toNat (I := I) hsz36

theorem supportsInterfaceBytes_length {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    (supportsInterfaceBytes I).length = 4 := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  simp [supportsInterfaceBytes, supportsInterfaceArgBytes, List.length_take, List.length_drop,
    htlen]
  omega

theorem ierc6909IdWord_toNat :
    ierc6909IdWord.toNat = fromBytesBigEndian [0x0f, 0x63, 0x2f, 0xb3] * 2 ^ 224 := by
  decide

theorem ierc165IdWord_toNat :
    ierc165IdWord.toNat = fromBytesBigEndian [0x01, 0xff, 0xc9, 0xa7] * 2 ^ 224 := by
  decide

theorem supportsInterfaceEq_erc6909 {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    UInt256.eq ierc6909IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) =
      if (supportsInterfaceBytes I == [0x0f, 0x63, 0x2f, 0xb3]) then ⟨1⟩ else ⟨0⟩ := by
  by_cases h : supportsInterfaceBytes I = [0x0f, 0x63, 0x2f, 0xb3]
  · have hbeq : (supportsInterfaceBytes I == [0x0f, 0x63, 0x2f, 0xb3]) = true := by
      rw [h]
      decide
    rw [hbeq]
    have heq :
        ierc6909IdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      apply u256_inj
      rw [ierc6909IdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36, h]
    rw [heq]
    exact uInt256_eq_self _
  · have hbeq : (supportsInterfaceBytes I == [0x0f, 0x63, 0x2f, 0xb3]) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      exact h (eq_of_beq hb)
    rw [hbeq]
    apply uInt256_eq_zero_of_ne
    intro heq1
    have heq :
        ierc6909IdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      by_contra hne
      simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, hne, decide_false,
        Bool.false_eq_true, ↓reduceIte] at heq1
      exact absurd heq1 (by decide)
    have hn :
        fromBytesBigEndian (supportsInterfaceBytes I) =
          fromBytesBigEndian [0x0f, 0x63, 0x2f, 0xb3] := by
      have ht := congrArg UInt256.toNat heq
      rw [ierc6909IdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36] at ht
      omega
    exact h (fromBytesBigEndian_inj4 (supportsInterfaceBytes_length hsz36) rfl hn)

theorem supportsInterfaceEq_erc165 {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    UInt256.eq ierc165IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) =
      if (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) then ⟨1⟩ else ⟨0⟩ := by
  by_cases h : supportsInterfaceBytes I = [0x01, 0xff, 0xc9, 0xa7]
  · have hbeq : (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = true := by
      rw [h]
      decide
    rw [hbeq]
    have heq :
        ierc165IdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      apply u256_inj
      rw [ierc165IdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36, h]
    rw [heq]
    exact uInt256_eq_self _
  · have hbeq : (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      exact h (eq_of_beq hb)
    rw [hbeq]
    apply uInt256_eq_zero_of_ne
    intro heq1
    have heq :
        ierc165IdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      by_contra hne
      simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, hne, decide_false,
        Bool.false_eq_true, ↓reduceIte] at heq1
      exact absurd heq1 (by decide)
    have hn :
        fromBytesBigEndian (supportsInterfaceBytes I) =
          fromBytesBigEndian [0x01, 0xff, 0xc9, 0xa7] := by
      have ht := congrArg UInt256.toNat heq
      rw [ierc165IdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36] at ht
      omega
    exact h (fromBytesBigEndian_inj4 (supportsInterfaceBytes_length hsz36) rfl hn)

theorem supportsInterfaceResultWord_norm (I : ExecutionEnv) :
    UInt256.isZero (UInt256.isZero (supportsInterfaceResultWord I)) =
      supportsInterfaceResultWord I := by
  by_cases h : supportsInterfaceResult I <;> simp [supportsInterfaceResultWord, h] <;> decide

theorem erc6909SupportsInterfaceBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (supportsInterfaceStore I) supportsInterfaceTransition.body
      (.returned { contract := contract, locals := supportsInterfaceStore I } evm
        (some [(.bool (supportsInterfaceResult I))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      by_cases h6909 : (supportsInterfaceArgBytes I).beq [0x0f, 0x63, 0x2f, 0xb3] = true
      · simp [supportsInterfaceStore, supportsInterfaceResult, ierc6909Id, ierc165Id,
          evalExpr?, evalBinaryOp?, EvalResult.bind, EvalResult.ofOption, bind, pure, BEq.beq,
          listUInt8_decide_eq_beq, h6909]
      · simp [supportsInterfaceStore, supportsInterfaceResult, ierc6909Id, ierc165Id,
          evalExpr?, evalBinaryOp?, EvalResult.bind, EvalResult.ofOption, bind, pure, BEq.beq,
          listUInt8_decide_eq_beq, h6909])

/-! ## EVM traces over the block summaries -/

open erc6909BenchBlocks in
/-- The internal ERC165 check (blocks 447, 474, 441) returns the result word to `ret`. -/
theorem erc6909SupportsInterfaceX_body {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {I : ExecutionEnv} {ret : UInt256} {R : List UInt256}
    (hsz36 : 36 ≤ I.calldata.size)
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 447)
      (supportsInterfaceWord I :: ret :: R) mem aw rdata σ k C)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 7 ≤ 1024) :
    ∃ k' C', RD fork erc6909BenchBytecode ee g s0 ret (supportsInterfaceResultWord I :: R)
      mem aw rdata σ k' C' := by
  have h6909 := supportsInterfaceEq_erc6909 (I := I) hsz36
  have h165 := supportsInterfaceEq_erc165 (I := I) hsz36
  by_cases hERC : (supportsInterfaceBytes I == [0x0f, 0x63, 0x2f, 0xb3]) = true
  · have hERCeq : UInt256.eq ierc6909IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨1⟩ := by
      simpa [hERC] using h6909
    have hresult : supportsInterfaceResultWord I = ⟨1⟩ := by
      simp [supportsInterfaceResultWord, supportsInterfaceResult, hERC]
    have r441 := erc6909Bench_block_447_taken (by rd_stack) (by
      show UInt256.eq ierc6909IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) ≠ ⟨0⟩
      rw [hERCeq]
      decide) h
    exact ⟨_, _, (erc6909Bench_block_441 (by rd_stack) hret r441).e69Cast
      (by
        change UInt256.eq ierc6909IdWord
          (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) :: R = _
        rw [hERCeq, hresult]) rfl rfl⟩
  · have hERCfalse : (supportsInterfaceBytes I == [0x0f, 0x63, 0x2f, 0xb3]) = false :=
      Bool.eq_false_iff.mpr hERC
    have hERCeq : UInt256.eq ierc6909IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩ := by
      simpa [hERCfalse] using h6909
    have hresult :
        UInt256.eq ierc165IdWord
            (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) =
          supportsInterfaceResultWord I := by
      by_cases h165beq : (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = true
      · simp [supportsInterfaceResultWord, supportsInterfaceResult, hERCfalse, h165beq] at *
        simpa [h165beq] using h165
      · have h165false :
            (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = false :=
          Bool.eq_false_iff.mpr h165beq
        simp [supportsInterfaceResultWord, supportsInterfaceResult, hERCfalse, h165false] at *
        simpa [h165false] using h165
    have r474 := erc6909Bench_block_447_fallthrough (by rd_stack) (by
      show UInt256.eq ierc6909IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩
      exact hERCeq) h
    have r441 := erc6909Bench_block_474 (by rd_stack) r474
    exact ⟨_, _, (erc6909Bench_block_441 (by rd_stack) hret r441).e69Cast
      (by
        change UInt256.eq (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask)
          ierc165IdWord :: R = _
        rw [uInt256_eq_comm, hresult]) rfl rfl⟩

open erc6909BenchBlocks in
theorem erc6909X_supportsInterface {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ())
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨174⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (supportsInterfaceResultWord I)) := by
  have hclean : UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨1⟩ :=
    supportsInterfaceEqOne_of_padding hsz36 hpad
  obtain ⟨_, _, r174⟩ := hreach
  obtain ⟨_, _, r188⟩ := erc6909Decode1696 (erc6909Bench_block_174 (by rd_stack) r174)
    (solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize) (by
      show UInt256.eq (supportsInterfaceWord I)
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) ≠ ⟨0⟩
      rw [hclean]
      decide) (by jump_dest) (by rd_stack)
  obtain ⟨_, _, r193⟩ := erc6909SupportsInterfaceX_body hsz36
    (erc6909Bench_block_188 (by rd_stack) r188) (by jump_dest) (by rd_stack)
  have r := erc6909ReturnBool193 r193 erc6909Mem_free (by rd_stack)
  rwa [supportsInterfaceResultWord_norm] at r

open erc6909BenchBlocks in
theorem erc6909SupportsInterfaceX_shortarg {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨174⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r174⟩ := hreach
  exact erc6909Decode1696Len (erc6909Bench_block_174 (by rd_stack) r174)
    (solcDecodeLenCheckShort_4_32 hsz4 hshort hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909SupportsInterfaceX_hugearg {σ A I} {g : Sat256}
    {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨174⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r174⟩ := hreach
  exact erc6909Decode1696Len (erc6909Bench_block_174 (by rd_stack) r174)
    (solcDecodeLenCheckHuge_4_32 hbig hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909SupportsInterfaceX_badpad {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨174⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  have hclean : UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩ :=
    supportsInterfaceEqZero_of_padding_none hsz36 hpad
  obtain ⟨_, _, r174⟩ := hreach
  exact erc6909Decode1696Dirty (erc6909Bench_block_174 (by rd_stack) r174)
    (solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize) hclean (by rd_stack)

theorem erc6909SupportsInterfaceBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (erc6909SelBytes 1))
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨174⟩
      [erc6909SelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hselSupports : selIs I ⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ := by
    simpa [erc6909SelBytes] using hsel
  have hsz4 := erc6909SupportsInterfaceSelector_size (by simpa [selIs] using hselSupports)
  have hd := erc6909Dispatch_supportsInterface (cd := I.calldata) (by
    simpa [selIs] using hselSupports)
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · cases hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 with
      | none =>
          have hdec := erc6909Decode_supportsInterface_none_pad
            (I := I) hsz36 hbig hpad
          exact (erc6909SupportsInterfaceX_badpad (g := Sat256.ofUInt256 g)
              hsz36 hsize hbig hpad hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      | some _ =>
          have hpadSome :
              zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some () := by
            simpa using hpad
          have hdec := erc6909Decode_supportsInterface_ok
            (I := I) hsz36 hbig hpadSome
          have hbody :
              ExecTransitionBody fork config contract
                (initState σ (Sat256.ofUInt256 g) A I)
                (supportsInterfaceStore I)
                supportsInterfaceTransition.body
                (.returned { contract := contract, locals := supportsInterfaceStore I }
                  (initState σ (Sat256.ofUInt256 g) A I)
                  (some [(.bool (supportsInterfaceResult I))])) := by
            exact erc6909SupportsInterfaceBodyReturns
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
          exact (erc6909X_supportsInterface (g := Sat256.ofUInt256 g)
              hsz36 hsize hbig hpadSome hreach)
            |>.reEquivExecutionTransport hcode hd hdec hbody rfl
              (returnEquiv_of_encode (by
                by_cases hr : supportsInterfaceResult I
                · simpa [supportsInterfaceResultWord, hr] using!
                    OpenZeppelinBench.AccessControl.boolTrueReturnEncodingAC
                · simpa [boolTy, supportsInterfaceResultWord, hr] using
                    Reasoning.Theory.boolFalseReturnEncoding))
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_supportsInterface_none_huge (I := I) hbigge
      exact (erc6909SupportsInterfaceX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec := erc6909Decode_supportsInterface_none_short (I := I) hsz4 hshort
    exact (erc6909SupportsInterfaceX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
