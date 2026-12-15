import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ABI decode and source-level body for `balanceOf(address,uint256)` -/

/-- The raw ABI word for `balanceOf`'s `owner` argument. -/
abbrev balanceOfOwnerWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

/-- The raw ABI word for `balanceOf`'s `id` argument. -/
abbrev balanceOfIdWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev balanceOfOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)

abbrev balanceOfIdValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (balanceOfIdWord I).toNat)

abbrev balanceOfStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "owner" (balanceOfOwnerValue I)).insert "id" (balanceOfIdValue I)

def balanceOfSlot (I : ExecutionEnv) : UInt256 :=
  balanceSlot
    (.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat))
    (.int (Int.ofNat (balanceOfIdWord I).toNat))

def balanceOfWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (balanceOfSlot I) ⟨0⟩)

theorem erc6909BalanceOfSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x00, 0xfd, 0xd5, 0x8e]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x00, 0xfd, 0xd5, 0x8e]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_balanceOf {cd : ByteArray}
    (hsel : ((⟨#[0x00, 0xfd, 0xd5, 0x8e]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some balanceOfTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x00, 0xfd, 0xd5, 0x8e]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [allowanceTransition, approveTransition])
    (post := [isOperatorTransition, setOperatorTransition, supportsInterfaceTransition,
      transferTransition, transferFromTransition])
    rfl rfl ?_ (by rw [selectorOf, erc6909BalanceOfSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909ApproveSelectorBytes, hcd]; decide

theorem erc6909Decode_balanceOf_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = some (balanceOfStore I) := by
  show decodeCalldata ["owner", "id"] [addr, uint256] I.calldata = some (balanceOfStore I)
  simpa [addr, uint256, abiUInt256, balanceOfStore, balanceOfOwnerValue, balanceOfIdValue,
    balanceOfOwnerWord, balanceOfIdWord]
    using! decodeCalldata_addr_uint256_ok (cd := I.calldata) (x := "owner") (y := "id")
      hsz68 hbig hcanon

theorem erc6909Decode_balanceOf_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "id"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256] using!
    decodeCalldata_addr_uint256_none_short (cd := I.calldata) (x := "owner") (y := "id")
      hsz4 hshort

theorem erc6909Decode_balanceOf_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "id"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, balanceOfOwnerWord] using!
    decodeCalldata_addr_uint256_none_noncanon (cd := I.calldata) (x := "owner") (y := "id")
      hsz68 hbig hnc

theorem erc6909Decode_balanceOf_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (balanceOfTransition.params.map Param.name)
      (transitionSignature balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "id"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256] using!
    decodeCalldata_addr_uint256_none_huge (cd := I.calldata) (x := "owner") (y := "id") hbig

theorem balanceOfStore_owner (I : ExecutionEnv) :
    (balanceOfStore I).get? "owner" = some (balanceOfOwnerValue I) := by
  rw [balanceOfStore, store_get_ne _ _ (by decide), store_get_self]

theorem balanceOfStore_id (I : ExecutionEnv) :
    (balanceOfStore I).get? "id" = some (balanceOfIdValue I) := by
  rw [balanceOfStore, store_get_self]

theorem balanceOfStore_owner_getElem? (I : ExecutionEnv) :
    (balanceOfStore I)["owner"]? = some (balanceOfOwnerValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, balanceOfStore_owner]

theorem balanceOfStore_id_getElem? (I : ExecutionEnv) :
    (balanceOfStore I)["id"]? = some (balanceOfIdValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, balanceOfStore_id]

theorem evalExpr_balanceOf_owner (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := balanceOfStore I } evm
      (.var "owner") = .ok (balanceOfOwnerValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [balanceOfStore_owner]

theorem evalExpr_balanceOf_id (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := balanceOfStore I } evm
      (.var "id") = .ok (balanceOfIdValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [balanceOfStore_id]

def balanceOfEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "_balances",
    steps := [.mindex (.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)),
      .mindex (.int (Int.ofNat (balanceOfIdWord I).toNat))] }

theorem evalStorageRef_balanceOf_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := balanceOfStore I } evm
      (balanceRef (.var "owner") (.var "id")) = .ok (balanceOfEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, evalStorageRefSteps, balanceRef, balanceOfEvaledRef,
    evalExpr_balanceOf_owner, evalExpr_balanceOf_id, balanceOfOwnerValue, balanceOfIdValue,
    valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]

theorem erc6909BalanceOfBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (balanceOfStore I) balanceOfTransition.body
      (.returned { contract := contract, locals := balanceOfStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (balanceOfSlot I)).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
        (loc := wordLoc (balanceOfSlot I))
        (hbase := by simp [balanceOfStore, balanceRef])
        (her := evalStorageRef_balanceOf_balance evm I)
        (hty := by
          simp [storageTypeAt?, balanceOfEvaledRef, contract, storageDecls, uint256St,
            storageTypeStep?])
        (hloc := by rfl)]
      rw [show wordLoc = uint256Loc from rfl, storageLocLoad_uint256])

/-! ## EVM traces over the block summaries -/

open erc6909BenchBlocks in
/-- `_balances[owner][id]` (blocks 407, 441): returns the balance word to `ret`. -/
theorem erc6909BalanceRead407 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {id owner ret : UInt256}
    {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 407) (id :: owner :: ret :: R)
      mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcanon : owner.toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0 ret
      (erc6909Store σ ee.codeOwner (mapSlot id (mapSlot owner ⟨0⟩)) :: R)
      mem' aw' rdata σ k' C' := by
  obtain ⟨_, _, r441⟩ := erc6909Bench_block_407 (by rd_stack) h
  refine ⟨_, _, _, _, erc6909Mem_two (erc6909Mem_two hm _ _) _ _,
    (erc6909Bench_block_441 (by rd_stack) hret r441).e69Cast ?_ rfl rfl⟩
  simp only [rd_block]
  rw [erc6909AddrMask_right hcanon, erc6909Keccak2, erc6909Keccak2]
  rfl

theorem balanceOfWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    balanceOfWord σ I = erc6909Store σ I.codeOwner
      (mapSlot (balanceOfIdWord I) (mapSlot (balanceOfOwnerWord I) ⟨0⟩)) := by
  rw [balanceOfWord, balanceOfSlot, balanceSlot, keyValueToWord_address_of_canonical _ hcanon,
    keyValueToWord_uint256]
  rfl

open erc6909BenchBlocks in
theorem erc6909X_balanceOf {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨136⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (balanceOfWord σ I)) := by
  obtain ⟨_, _, r136⟩ := hreach
  obtain ⟨_, _, r150⟩ := erc6909Decode1656 (erc6909Bench_block_136 (by rd_stack) r136)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hcanon (by jump_dest) (by rd_stack)
  obtain ⟨_, _, _, _, hm, r155⟩ := erc6909BalanceRead407
    (erc6909Bench_block_150 (by rd_stack) r150) erc6909Mem_free hcanon (by jump_dest)
    (by rd_stack)
  rw [balanceOfWord_eq hcanon]
  exact erc6909ReturnWord155 r155 hm (by rd_stack)

/-! ## Decode-failure traces and top-level body theorem -/

open erc6909BenchBlocks in
theorem erc6909BalanceOfX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨136⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r136⟩ := hreach
  exact erc6909Decode1656Len (erc6909Bench_block_136 (by rd_stack) r136)
    (solcDecodeLenCheckShort_4_64 hsz4 hshort hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909BalanceOfX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨136⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r136⟩ := hreach
  exact erc6909Decode1656Len (erc6909Bench_block_136 (by rd_stack) r136)
    (solcDecodeLenCheckHuge_4_64 hbig hsize) (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909BalanceOfX_noncanon {σ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (balanceOfOwnerWord I)
      (UInt256.land (balanceOfOwnerWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨136⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r136⟩ := hreach
  exact erc6909Decode1656Noncanon (erc6909Bench_block_136 (by rd_stack) r136)
    (solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize) hnc (by rd_stack)

theorem erc6909BalanceOfBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x00, 0xfd, 0xd5, 0x8e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨136⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := erc6909BalanceOfSelector_size hsel
  have hd := erc6909Dispatch_balanceOf (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus
      · have hdec := erc6909Decode_balanceOf_ok (I := I) hsz68 hbig hcanon
        have hword : balanceOfWord σ I = balanceOfWord σ I := rfl
        have hbody :
            ExecTransitionBody fork config contract
              (initState σ (Sat256.ofUInt256 g) A I)
              (balanceOfStore I)
              balanceOfTransition.body
              (.returned { contract := contract, locals := balanceOfStore I }
                (initState σ (Sat256.ofUInt256 g) A I)
                (some [(.int (Int.ofNat (balanceOfWord σ I).toNat))])) := by
          simpa [balanceOfWord, balanceOfSlot, initState, Stele.EVM.storageLoad,
            State.lookupAccount] using! erc6909BalanceOfBodyReturns
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
        exact (erc6909X_balanceOf (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hcanon hreach)
          |>.reEquivExecutionTransport hcode hd hdec hbody rfl
            (returnEquiv_of_encode (by
              simpa [uint256] using! uint256ReturnEncoding (balanceOfWord σ I)))
      · have hdec := erc6909Decode_balanceOf_none_noncanon (I := I) hsz68 hbig hcanon
        have hnc : UInt256.eq (balanceOfOwnerWord I)
            (UInt256.land (balanceOfOwnerWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
        exact (erc6909BalanceOfX_noncanon (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_balanceOf_none_huge (I := I) hbigge
      exact (erc6909BalanceOfX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc6909Decode_balanceOf_none_short (I := I) hsz4 hshort
    exact (erc6909BalanceOfX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
