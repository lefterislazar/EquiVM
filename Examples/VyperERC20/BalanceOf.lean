import Reasoning.WordArithmetic
import Reasoning.Vyper
import Examples.VyperERC20.TotalSupply

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

abbrev balanceOfOwnerWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev balanceOfOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)

abbrev balanceOfStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "owner" (balanceOfOwnerValue I)

def balanceOfSlot (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat))

def balanceOfWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (balanceOfSlot I) ⟨0⟩)

def balanceOfSelectorWord : UInt256 :=
  ⟨0x70a08231⟩

theorem erc20Decode_balanceOf_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.balanceOfTransition.params.map Param.name)
      (transitionSignature ERC20.balanceOfTransition).paramTypes I.calldata =
        some (balanceOfStore I) := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner"] [addr] I.calldata = _
  simpa [balanceOfStore, balanceOfOwnerValue, balanceOfOwnerWord, addr]
    using! decodeCalldataWithMode_vyper_address_ok (cd := I.calldata) (x := "owner")
      hsz36 hcanon

theorem erc20Decode_balanceOf_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.balanceOfTransition.params.map Param.name)
      (transitionSignature ERC20.balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner"] [addr] I.calldata = none
  simpa [addr]
    using! decodeCalldataWithMode_vyper_address_none_short
      (cd := I.calldata) (x := "owner") hsz4 hshort

theorem erc20Decode_balanceOf_none_noncanon {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hnc : ¬ (balanceOfOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.balanceOfTransition.params.map Param.name)
      (transitionSignature ERC20.balanceOfTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner"] [addr] I.calldata = none
  simpa [addr, balanceOfOwnerWord, calldataWord]
    using! decodeCalldataWithMode_vyper_address_none_noncanon
      (cd := I.calldata) (x := "owner") hsz36 hnc

theorem erc20BalanceOfBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (balanceOfStore I)
      ERC20.balanceOfTransition.body
      (.returned { contract := erc20Contract, locals := balanceOfStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (balanceOfSlot I)).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
        (hbase := by simp [balanceOfStore, balanceOfRef, ERC20.balanceOfRef])
        (her := by
          simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef,
            balanceOfStore, balanceOfOwnerValue, valueToKey?, EvalResult.seqList,
            EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?])
        (hty := by simp [storageTypeAt?, erc20Contract,
          ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
        (hloc := vyperERC20Config_storage_balanceOf
          (.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)))]
      rw [show erc20BalanceOfSlot
            (KeyValue.address (AccountAddress.ofNat (balanceOfOwnerWord I).toNat)) =
          balanceOfSlot I from rfl]
      erw [storageLocLoad_uint256])

/-- Memory after the dispatcher's lookup of bucket 0 (`balanceOf(address)`). -/
def balanceOfDispatchMem : ByteArray :=
  vyperERC20DispatchMem 0

theorem balanceOfDispatchMem_size : balanceOfDispatchMem.size = 32 := by
  decide +kernel

open vyperERC20Blocks in
theorem erc20X_balanceOfFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨623⟩
      [balanceOfSelectorWord] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDret fork vyperERC20Bytecode g (initState σ g A I) σ
      (UInt256.toByteArray (balanceOfWord σ I)) := by
  obtain ⟨k, C, r0⟩ := hreach
  have hcanon' : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanon
  have r1 := vyperERC20_block_623_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_635_fallthrough (by rd_stack) (guard_ok hwv hsz36 hsize) r1
  have r3 := vyperERC20_block_645_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hcanon') r2
  have r4 := vyperERC20_block_656 (by rd_stack) r3
  mem_simp [balanceOfDispatchMem_size] at r4
  exact r4

theorem erc20BalanceOfSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size :=
  calldata_size_ge_of_selIs I _ rfl hsel

theorem erc20X_balanceOfReach {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨623⟩
      [balanceOfSelectorWord] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hword : solcSelectorWord I = balanceOfSelectorWord := selectorWord_of_sel (by decide) hsel
  rw [← hword]
  exact vyperERC20Bucket 0 _ hcode (by rw [hword]; decide) (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

open vyperERC20Blocks in
theorem erc20BalanceOfX_shortarg {σ A I} {g : Sat256}
    (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨623⟩
      [balanceOfSelectorWord] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20_block_623_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_635_taken (by rd_stack) (guard_short hsize (by decide) hshort) r1
  exact vyperERC20_block_801 (by rd_stack) r2

open vyperERC20Blocks in
theorem erc20BalanceOfX_noncanon_owner {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hnc : ¬ (balanceOfOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨623⟩
      [balanceOfSelectorWord] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20_block_623_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_635_fallthrough (by rd_stack) (guard_ok hwv hsz36 hsize) r1
  have r3 := vyperERC20_block_645_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r2
  exact vyperERC20_block_801 (by rd_stack) r3

theorem erc20Dispatch_balanceOf {cd : ByteArray}
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.balanceOfTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (contract := erc20Contract)
    (pre := [ERC20.approveTransition, ERC20.totalSupplyTransition, transferFromTransition])
    (post := [transferTransition, ERC20.allowanceTransition])
    (hfallback := rfl) (htr := rfl) ?_
    (by rw [selectorOf, vyperERC20BalanceOfSelectorBytes]; exact hsel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide
    · rw [selectorOf, vyperERC20TotalSupplySelectorBytes, hcd]; decide
    · rw [selectorOf, vyperERC20TransferFromSelectorBytes, hcd]; decide

theorem erc20BalanceOfBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨623⟩
      [balanceOfSelectorWord] balanceOfDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  have hd := erc20Dispatch_balanceOf (cd := I.calldata) hsel
  have hbody :
      ExecTransitionBody fork vyperERC20Config erc20Contract
        (initState σ (Sat256.ofUInt256 g) A I)
        (balanceOfStore I)
        ERC20.balanceOfTransition.body
        (.returned { contract := erc20Contract, locals := balanceOfStore I }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (balanceOfWord σ I).toNat))])) := by
    simpa [balanceOfWord, balanceOfSlot, initState, Stele.EVM.storageLoad,
      State.lookupAccount] using! erc20BalanceOfBodyReturns
        (initState σ (Sat256.ofUInt256 g) A I) I
        (by simp only [initState]; exact hwv)
  have hsz4 := erc20BalanceOfSelector_size hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hcanon : (balanceOfOwnerWord I).toNat < EVM.addressModulus
    · have hdec0 := erc20Decode_balanceOf_ok (I := I) hsz36 hcanon
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (ERC20.balanceOfTransition.params.map Param.name)
            (transitionSignature ERC20.balanceOfTransition).paramTypes I.calldata =
              some (balanceOfStore I) := by
        simpa [vyperERC20Config] using! hdec0
      exact (erc20X_balanceOfFromEntry (g := Sat256.ofUInt256 g) hwv hsz36 hsize hcanon hreach)
        |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
          (returnEquiv_of_encode (Reasoning.Theory.uint256ReturnEncoding (balanceOfWord σ I)))
    · have hdec0 := erc20Decode_balanceOf_none_noncanon (I := I) hsz36 hcanon
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (ERC20.balanceOfTransition.params.map Param.name)
            (transitionSignature ERC20.balanceOfTransition).paramTypes I.calldata = none := by
        simpa [vyperERC20Config] using! hdec0
      exact (erc20BalanceOfX_noncanon_owner (g := Sat256.ofUInt256 g)
          hwv hsz36 hsize hcanon hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec0 := erc20Decode_balanceOf_none_short (I := I) hsz4 hshort
    have hdec :
        vyperERC20Config.externalABI.decodeCalldata?
          (ERC20.balanceOfTransition.params.map Param.name)
          (transitionSignature ERC20.balanceOfTransition).paramTypes I.calldata = none := by
      simpa [vyperERC20Config] using! hdec0
    exact (erc20BalanceOfX_shortarg (g := Sat256.ofUInt256 g) hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

theorem erc20BalanceOfRuntimeSuccess
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  exact erc20BalanceOfBodyCore hcode hwv hsize hsel
    (erc20X_balanceOfReach (fork := fork) (σ := σ)
      (A := A) (g := Sat256.ofUInt256 g) hcode hsel)

end VyperERC20
