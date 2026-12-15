import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Routines
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.ERC6909

/-! ## ABI decode and source-level body for `allowance(address,address,uint256)` -/

/-- The raw ABI word for `allowance`'s `owner` argument. -/
abbrev allowanceOwnerWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `allowance`'s `spender` argument. -/
abbrev allowanceSpenderWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

/-- The raw ABI word for `allowance`'s `id` argument. -/
abbrev allowanceIdWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨64⟩ + ⟨4⟩ : UInt256).toNat 32)

abbrev allowanceOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)

abbrev allowanceSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)

abbrev allowanceIdValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (allowanceIdWord I).toNat)

abbrev allowanceStore (I : ExecutionEnv) : Store :=
  (((∅ : Store).insert "owner" (allowanceOwnerValue I)).insert "spender"
    (allowanceSpenderValue I)).insert "id" (allowanceIdValue I)

def allowanceSlotOf (I : ExecutionEnv) : UInt256 :=
  allowanceSlot (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat))
    (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))
    (.int (Int.ofNat (allowanceIdWord I).toNat))

def allowanceWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (allowanceSlotOf I) ⟨0⟩)

theorem erc6909Decode_allowance_ok {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = some (allowanceStore I) := by
  exact Reasoning.Theory.decodeCalldata_address_address_uint256_ok
    (cd := I.calldata) (x := "owner") (y := "spender") (z := "id")
    hsz100 hbig hcanonOwner hcanonSpender

theorem erc6909Decode_allowance_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 100) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender", "id"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, uint256Int, abiUInt256]
    using Reasoning.Theory.decodeCalldata_address_address_uint256_none_short
      (cd := I.calldata) (x := "owner") (y := "spender") (z := "id") hsz4 hshort

theorem erc6909Decode_allowance_none_noncanon_owner {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hncOwner : ¬ (allowanceOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender", "id"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, uint256Int, allowanceOwnerWord, calldataWord, abiUInt256]
    using Reasoning.Theory.decodeCalldata_address_address_uint256_none_noncanon0
      (cd := I.calldata) (x := "owner") (y := "spender") (z := "id")
      hsz100 hbig hncOwner

theorem erc6909Decode_allowance_none_noncanon_spender {I : ExecutionEnv}
    (hsz100 : 100 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hncSpender : ¬ (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender", "id"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, uint256Int, allowanceOwnerWord, allowanceSpenderWord, calldataWord,
    abiUInt256]
    using Reasoning.Theory.decodeCalldata_address_address_uint256_none_noncanon1
      (cd := I.calldata) (x := "owner") (y := "spender") (z := "id")
      hsz100 hbig hcanonOwner hncSpender

theorem erc6909Decode_allowance_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["owner", "spender", "id"] [addr, addr, uint256] I.calldata = none
  simpa [addr, uint256, uint256Int, abiUInt256]
    using Reasoning.Theory.decodeCalldata_address_address_uint256_none_huge
      (cd := I.calldata) (x := "owner") (y := "spender") (z := "id") hbig

theorem allowanceStore_owner (I : ExecutionEnv) :
    (allowanceStore I).get? "owner" = some (allowanceOwnerValue I) := by
  rw [allowanceStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

theorem allowanceStore_spender (I : ExecutionEnv) :
    (allowanceStore I).get? "spender" = some (allowanceSpenderValue I) := by
  rw [allowanceStore, store_get_ne _ _ (by decide), store_get_self]

theorem allowanceStore_id (I : ExecutionEnv) :
    (allowanceStore I).get? "id" = some (allowanceIdValue I) := by
  rw [allowanceStore, store_get_self]

theorem allowanceStore_owner_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["owner"]? = some (allowanceOwnerValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_owner]

theorem allowanceStore_spender_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["spender"]? = some (allowanceSpenderValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_spender]

theorem allowanceStore_id_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["id"]? = some (allowanceIdValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_id]

theorem evalExpr_allowance_storage (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := allowanceStore I } evm
      (.storage (allowanceRef (.var "owner") (.var "spender") (.var "id"))) =
        .ok (.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (allowanceSlotOf I)).toNat)) := by
  have hgowner := allowanceStore_owner_getElem? I
  have hgspender := allowanceStore_spender_getElem? I
  have hgid := allowanceStore_id_getElem? I
  have her : evalStorageRef config { contract := contract, locals := allowanceStore I } evm
      (allowanceRef (.var "owner") (.var "spender") (.var "id")) =
      .ok { base := "_allowances",
            steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                      .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)),
                      .mindex (.int (Int.ofNat (allowanceIdWord I).toNat))] } := by
    simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef, evalExpr?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, valueToKey?,
      Std.HashMap.get?_eq_getElem?, hgowner, hgspender, hgid,
      allowanceOwnerValue, allowanceSpenderValue, allowanceIdValue]
  have hty : storageTypeAt? contract.storage
      { base := "_allowances",
        steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)),
                  .mindex (.int (Int.ofNat (allowanceIdWord I).toNat))] } =
      some (.elem (.int uint256Int)) := by
    simp [storageTypeAt?, contract, storageDecls, uint256St, storageTypeStep?]
  have hloc : config.storageBackend.locate?
      { base := "_allowances",
        steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)),
                  .mindex (.int (Int.ofNat (allowanceIdWord I).toNat))] } =
      some (.leaf (wordLoc (allowanceSlotOf I))) := by
    rfl
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (hbase := by
      rw [allowanceStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
        store_get_ne _ _ (by decide)]
      simp)
    (her := her) (hty := hty) (hloc := hloc)]
  congr 1
  exact storageLocLoad_uint256 evm (allowanceSlotOf I)

theorem erc6909AllowanceBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (allowanceStore I) allowanceTransition.body
      (.returned { contract := contract, locals := allowanceStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (allowanceSlotOf I)).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      simpa [allowanceRef] using evalExpr_allowance_storage evm I)

/-! ## EVM traces over the block summaries -/

theorem allowanceOwnerWord_eq (I : ExecutionEnv) :
    allowanceOwnerWord I = calldataWord I.calldata 4 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32) = _
  rw [show (⟨4⟩ + ⟨0⟩ : UInt256).toNat = 4 by decide]

theorem allowanceSpenderWord_eq (I : ExecutionEnv) :
    allowanceSpenderWord I = calldataWord I.calldata 36 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32) = _
  rw [show (⟨4⟩ + ⟨32⟩ : UInt256).toNat = 36 by decide]

theorem allowanceIdWord_eq (I : ExecutionEnv) :
    allowanceIdWord I = calldataWord I.calldata 68 := by
  show uInt256OfByteArray (I.calldata.readBytes (⟨64⟩ + ⟨4⟩ : UInt256).toNat 32) = _
  rw [show (⟨64⟩ + ⟨4⟩ : UInt256).toNat = 68 by decide]

theorem allowanceWord_eq {σ : AccountMap} {I : ExecutionEnv}
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    allowanceWord σ I = erc6909Store σ I.codeOwner
      (mapSlot (calldataWord I.calldata 68) (mapSlot (calldataWord I.calldata 36)
        (mapSlot (calldataWord I.calldata 4) ⟨2⟩))) := by
  rw [allowanceWord, allowanceSlotOf, allowanceSlot,
    keyValueToWord_address_of_canonical _ hcanonOwner,
    keyValueToWord_address_of_canonical _ hcanonSpender, keyValueToWord_uint256,
    allowanceOwnerWord_eq, allowanceSpenderWord_eq, allowanceIdWord_eq]
  rfl

theorem allowanceLenOk {I : ExecutionEnv} (hsz100 : 100 ≤ I.calldata.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hsize : I.calldata.size < UInt256.size) :
    UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨96⟩ = ⟨0⟩ := by
  simpa using! solcCalldataStaticLenCheckOk (sz := I.calldata.size) (words := 3)
    hsz100 hszhi hsize

open erc6909BenchBlocks in
/-- `_allowances[owner][spender][id]` (block 280): returns the allowance word to `ret`. -/
theorem erc6909AllowanceRead280 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {id spender owner ret : UInt256} {R : List UInt256}
    (h : RD fork erc6909BenchBytecode ee g s0 (UInt256.ofNat 280)
      (id :: spender :: owner :: ret :: R) mem aw rdata σ k C)
    (hm : erc6909Mem mem) (hcanonOwner : owner.toNat < EVM.addressModulus)
    (hcanonSpender : spender.toNat < EVM.addressModulus)
    (hret : (D_J erc6909BenchBytecode 0).contains ret = true)
    (hov : R.length + 9 ≤ 1024) :
    ∃ mem' aw' k' C', erc6909Mem mem' ∧ RD fork erc6909BenchBytecode ee g s0 ret
      (erc6909Store σ ee.codeOwner (mapSlot id (mapSlot spender (mapSlot owner ⟨2⟩))) :: R)
      mem' aw' rdata σ k' C' := by
  obtain ⟨_, _, r⟩ := erc6909Bench_block_280 (by rd_stack) hret h
  refine ⟨_, _, _, _, erc6909Mem_two (erc6909Mem_two (erc6909Mem_two hm _ _) _ _) _ _,
    r.e69Cast ?_ rfl rfl⟩
  simp only [rd_block]
  rw [erc6909AddrMask_left hcanonOwner, erc6909AddrMask_left hcanonSpender, erc6909Keccak2,
    erc6909Keccak2, erc6909Keccak2]
  rfl

open erc6909BenchBlocks in
theorem erc6909X_allowance {σ A I} {g : Sat256} {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨266⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork erc6909BenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (allowanceWord σ I)) := by
  rw [allowanceWord_eq hcanonOwner hcanonSpender]
  rw [allowanceOwnerWord_eq] at hcanonOwner
  rw [allowanceSpenderWord_eq] at hcanonSpender
  obtain ⟨_, _, r266⟩ := hreach
  obtain ⟨_, _, r280⟩ := erc6909Decode1847 (erc6909Bench_block_266 (by rd_stack) r266)
    (allowanceLenOk hsz100 hszhi hsize) hcanonOwner hcanonSpender (by jump_dest) (by rd_stack)
  obtain ⟨_, _, _, _, hm, r155⟩ := erc6909AllowanceRead280 r280 erc6909Mem_free hcanonOwner
    hcanonSpender (by jump_dest) (by rd_stack)
  exact erc6909ReturnWord155 r155 hm (by rd_stack)

/-! ## Decode-failure traces -/

open erc6909BenchBlocks in
theorem erc6909AllowanceX_shortarg {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 100)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨266⟩ [sel] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
      ⟨96⟩ = ⟨1⟩ := by
    simpa using! solcCalldataStaticLenCheckShort (sz := I.calldata.size) (words := 3)
      hsz4 hshort hsize (by norm_num)
  obtain ⟨_, _, r266⟩ := hreach
  exact erc6909Decode1847Len (erc6909Bench_block_266 (by rd_stack) r266) hslt (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909AllowanceX_hugearg {σ A I} {g : Sat256} {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨266⟩ [sel] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
      ⟨96⟩ = ⟨1⟩ := by
    simpa using! solcCalldataStaticLenCheckHuge (sz := I.calldata.size) (words := 3)
      hbig hsize (by norm_num)
  obtain ⟨_, _, r266⟩ := hreach
  exact erc6909Decode1847Len (erc6909Bench_block_266 (by rd_stack) r266) hslt (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909AllowanceX_noncanon_owner {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (allowanceOwnerWord I)
      (UInt256.land (allowanceOwnerWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨266⟩ [sel] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [allowanceOwnerWord_eq] at hnc
  obtain ⟨_, _, r266⟩ := hreach
  exact erc6909Decode1847Noncanon0 (erc6909Bench_block_266 (by rd_stack) r266)
    (allowanceLenOk hsz100 hszhi hsize) hnc (by rd_stack)

open erc6909BenchBlocks in
theorem erc6909AllowanceX_noncanon_spender {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz100 : 100 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hnc : UInt256.eq (allowanceSpenderWord I)
      (UInt256.land (allowanceSpenderWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I g
      (initState σ g A I) ⟨266⟩ [sel] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork erc6909BenchBytecode g (initState σ g A I) := by
  rw [allowanceOwnerWord_eq] at hcanonOwner
  rw [allowanceSpenderWord_eq] at hnc
  obtain ⟨_, _, r266⟩ := hreach
  exact erc6909Decode1847Noncanon1 (erc6909Bench_block_266 (by rd_stack) r266)
    (allowanceLenOk hsz100 hszhi hsize) hcanonOwner hnc (by rd_stack)

theorem erc6909AllowanceSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x59, 0x8a, 0xf9, 0xe7]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x59, 0x8a, 0xf9, 0xe7]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_allowance {cd : ByteArray}
    (hsel : ((⟨#[0x59, 0x8a, 0xf9, 0xe7]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some allowanceTransition := by
  refine dispatchMsg_eq_some_of_split (pre := [])
    (post := [approveTransition, balanceOfTransition, isOperatorTransition, setOperatorTransition,
      supportsInterfaceTransition, transferTransition, transferFromTransition])
    rfl rfl ?_ (by rw [selectorOf, erc6909AllowanceSelectorBytes]; exact hsel)
  intro t ht
  simp at ht

theorem erc6909AllowanceBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc6909BenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x59, 0x8a, 0xf9, 0xe7]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true)
    (hreach : ∃ k C, RD fork erc6909BenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨266⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := erc6909AllowanceSelector_size hsel
  have hd := erc6909Dispatch_allowance (cd := I.calldata) hsel
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus
      · by_cases hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus
        · have hdec := erc6909Decode_allowance_ok (I := I) hsz100 hbig
            hcanonOwner hcanonSpender
          have hword : allowanceWord σ I = allowanceWord σ I := rfl
          have hbody :
              ExecTransitionBody fork config contract
                (initState σ (Sat256.ofUInt256 g) A I)
                (allowanceStore I)
                allowanceTransition.body
                (.returned { contract := contract, locals := allowanceStore I }
                  (initState σ (Sat256.ofUInt256 g) A I)
                  (some [(.int (Int.ofNat (allowanceWord σ I).toNat))])) := by
            simpa [allowanceWord, initState, Stele.EVM.storageLoad,
              State.lookupAccount] using! erc6909AllowanceBodyReturns
                (initState σ (Sat256.ofUInt256 g) A I) I
                (by simp only [initState]; exact hwv)
          exact (erc6909X_allowance (g := Sat256.ofUInt256 g)
              hsz100 hsize hbig hcanonOwner hcanonSpender hreach)
            |>.reEquivExecutionTransport hcode hd hdec hbody rfl
              (returnEquiv_of_encode (by
                simpa [uint256] using! uint256ReturnEncoding (allowanceWord σ I)))
        · have hdec := erc6909Decode_allowance_none_noncanon_spender
            (I := I) hsz100 hbig hcanonOwner hcanonSpender
          have hnc : UInt256.eq (allowanceSpenderWord I)
              (UInt256.land (allowanceSpenderWord I) solcAddrMask) = ⟨0⟩ :=
            uInt256_eq_zero_of_ne (fun he => hcanonSpender (solcAddrCanonical_of_clean he))
          exact (erc6909AllowanceX_noncanon_spender (g := Sat256.ofUInt256 g)
              hsz100 hsize hbig hcanonOwner hnc hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      · have hdec := erc6909Decode_allowance_none_noncanon_owner
          (I := I) hsz100 hbig hcanonOwner
        have hnc : UInt256.eq (allowanceOwnerWord I)
            (UInt256.land (allowanceOwnerWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonOwner (solcAddrCanonical_of_clean he))
        exact (erc6909AllowanceX_noncanon_owner (g := Sat256.ofUInt256 g)
            hsz100 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc6909Decode_allowance_none_huge (I := I) hbigge
      exact (erc6909AllowanceX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 100 := by omega
    have hdec := erc6909Decode_allowance_none_short (I := I) hsz4 hshort
    exact (erc6909AllowanceX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.ERC6909
