import Reasoning.WordArithmetic
import Examples.VyperERC20.BalanceOf

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

abbrev allowanceOwnerWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev allowanceSpenderWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev allowanceOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)

abbrev allowanceSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)

abbrev allowanceStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "owner" (allowanceOwnerValue I)).insert "spender" (allowanceSpenderValue I)

theorem allowanceStore_owner (I : ExecutionEnv) :
    (allowanceStore I).get? "owner" = some (allowanceOwnerValue I) := by
  rw [allowanceStore, store_get_ne _ _ (by decide), store_get_self]

theorem allowanceStore_spender (I : ExecutionEnv) :
    (allowanceStore I).get? "spender" = some (allowanceSpenderValue I) := by
  rw [allowanceStore, store_get_self]

theorem allowanceStore_owner_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["owner"]? = some (allowanceOwnerValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_owner]

theorem allowanceStore_spender_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["spender"]? = some (allowanceSpenderValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_spender]

theorem allowanceStore_allowance (I : ExecutionEnv) :
    (allowanceStore I).get? "allowance" = none := by
  rw [allowanceStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

def allowanceSlot (I : ExecutionEnv) : UInt256 :=
  erc20AllowanceSlot
    (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat))
    (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))

def allowanceWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (allowanceSlot I) ⟨0⟩)

def allowanceSelectorWord : UInt256 :=
  ⟨0xdd62ed3e⟩

theorem erc20Decode_allowance_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata =
        some (allowanceStore I) := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner", "spender"] [addr, addr] I.calldata = _
  simpa [allowanceStore, allowanceOwnerValue, allowanceSpenderValue,
    allowanceOwnerWord, allowanceSpenderWord, calldataWord]
    using! decodeCalldataWithMode_vyper_address_address_ok
      (cd := I.calldata) (x := "owner") (y := "spender")
      hsz68 hcanonOwner hcanonSpender

theorem erc20Decode_allowance_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr]
    using! decodeCalldataWithMode_vyper_address_address_none_short
      (cd := I.calldata) (x := "owner") (y := "spender") hsz4 hshort

theorem erc20Decode_allowance_none_noncanon_owner {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hnc : ¬ (allowanceOwnerWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr, allowanceOwnerWord, calldataWord]
    using! decodeCalldataWithMode_vyper_address_address_none_noncanon0
      (cd := I.calldata) (x := "owner") (y := "spender") hsz68 hnc

theorem erc20Decode_allowance_none_noncanon_spender {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hnc : ¬ (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (ERC20.allowanceTransition.params.map Param.name)
      (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["owner", "spender"] [addr, addr] I.calldata = none
  simpa [addr, allowanceOwnerWord, allowanceSpenderWord, calldataWord]
    using! decodeCalldataWithMode_vyper_address_address_none_noncanon1
      (cd := I.calldata) (x := "owner") (y := "spender") hsz68 hcanonOwner hnc

theorem erc20AllowanceBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm (allowanceStore I)
      ERC20.allowanceTransition.body
      (.returned { contract := erc20Contract, locals := allowanceStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (allowanceSlot I)).toNat))])) := by
  have hgowner := allowanceStore_owner_getElem? I
  have hgspender := allowanceStore_spender_getElem? I
  have her : evalStorageRef vyperERC20Config { contract := erc20Contract, locals := allowanceStore I }
      evm (allowanceRef (.var "owner") (.var "spender")) =
      .ok { base := "allowance",
            steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                      .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))] } := by
    simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef,
      ERC20.allowanceRef, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
      valueToKey?, Std.HashMap.get?_eq_getElem?, hgowner, hgspender,
      allowanceOwnerValue, allowanceSpenderValue]
  have hty : storageTypeAt? erc20Contract.storage
      { base := "allowance",
        steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))] } =
      some (.elem (.int uint256Int)) := by
    simp [storageTypeAt?, erc20Contract, ERC20.erc20StorageDecls,
      uint256Storage, ERC20.uint256Storage, List.find?, List.foldlM, storageTypeStep?]
  have hloc : vyperERC20Config.storageBackend.locate?
      { base := "allowance",
        steps := [.mindex (.address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)),
                  .mindex (.address (AccountAddress.ofNat (allowanceSpenderWord I).toNat))] } =
      some (.leaf (vyperUint256Loc (allowanceSlot I))) := by
    simp [allowanceSlot, vyperERC20Config_storage_allowance, allowanceOwnerValue,
      allowanceSpenderValue, erc20AllowanceSlot]
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
        (hbase := allowanceStore_allowance I)
        (her := her)
        (hty := hty)
        (hloc := hloc)]
      erw [storageLocLoad_uint256])

/-- Memory after the dispatcher's lookup of bucket 6 (`allowance(address,address)`). -/
def allowanceDispatchMem : ByteArray :=
  vyperERC20DispatchMem 6

theorem allowanceDispatchMem_size : allowanceDispatchMem.size = 32 := by
  decide +kernel

open vyperERC20Blocks in
theorem erc20X_allowanceFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [allowanceSelectorWord] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDret fork vyperERC20Bytecode g (initState σ g A I) σ
      (UInt256.toByteArray (allowanceWord σ I)) := by
  obtain ⟨k, C, r0⟩ := hreach
  have hO : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toNat <
      EVM.addressModulus := hcanonOwner
  have hS : (uInt256OfByteArray (I.calldata.readBytes (UInt256.ofNat 36).toNat 32)).toNat <
      EVM.addressModulus := hcanonSpender
  have r1 := vyperERC20_block_681_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_693_fallthrough (by rd_stack) (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20_block_703_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hO) r2
  have r4 := vyperERC20_block_714_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hS) r3
  have r5 := vyperERC20_block_728 (by rd_stack) r4
  simp only [rd_block] at r5
  mem_simp [allowanceDispatchMem_size] at r5
  exact r5

theorem erc20AllowanceX_shortarg {σ A I} {g : Sat256}
    (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [allowanceSelectorWord] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_681_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_693_taken (by rd_stack)
    (guard_short hsize (by decide) hshort) r1
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r2

theorem erc20AllowanceX_noncanon_owner {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hnc : ¬ (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [allowanceSelectorWord] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_681_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_693_fallthrough (by rd_stack)
    (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_703_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r2
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r3

theorem erc20AllowanceX_noncanon_spender {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hnc : ¬ (allowanceSpenderWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [allowanceSelectorWord] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  have r1 := vyperERC20Blocks.vyperERC20_block_681_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20Blocks.vyperERC20_block_693_fallthrough (by rd_stack)
    (guard_ok hwv hsz68 hsize) r1
  have r3 := vyperERC20Blocks.vyperERC20_block_703_fallthrough (by rd_stack)
    (by exact u256_shiftRight160_zero_of_lt _ hcanonOwner) r2
  have r4 := vyperERC20Blocks.vyperERC20_block_714_taken (by rd_stack)
    (fun h => hnc (u256_lt_addressModulus_of_shiftRight160_zero _ h)) r3
  exact vyperERC20Blocks.vyperERC20_block_801 (by rd_stack) r4

theorem erc20AllowanceSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size :=
  calldata_size_ge_of_selIs I _ rfl hsel

theorem erc20X_allowanceReach {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨681⟩
      [allowanceSelectorWord] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hword : solcSelectorWord I = allowanceSelectorWord := selectorWord_of_sel (by decide) hsel
  rw [← hword]
  exact vyperERC20Bucket 6 _ hcode (by rw [hword]; decide) (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

theorem erc20Dispatch_allowance {cd : ByteArray}
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.allowanceTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (contract := erc20Contract)
    (pre := [ERC20.approveTransition, ERC20.totalSupplyTransition, transferFromTransition,
      ERC20.balanceOfTransition, transferTransition])
    (post := [])
    (hfallback := rfl) (htr := rfl) ?_
    (by rw [selectorOf, vyperERC20AllowanceSelectorBytes]; exact hsel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide
    · rw [selectorOf, vyperERC20TotalSupplySelectorBytes, hcd]; decide
    · rw [selectorOf, vyperERC20TransferFromSelectorBytes, hcd]; decide
    · rw [selectorOf, vyperERC20BalanceOfSelectorBytes, hcd]; decide
    · rw [selectorOf, vyperERC20TransferSelectorBytes, hcd]; decide

theorem erc20AllowanceBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨681⟩
      [allowanceSelectorWord] allowanceDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  have hd := erc20Dispatch_allowance (cd := I.calldata) hsel
  have hbody :
      ExecTransitionBody fork vyperERC20Config erc20Contract
        (initState σ (Sat256.ofUInt256 g) A I)
        (allowanceStore I)
        ERC20.allowanceTransition.body
        (.returned { contract := erc20Contract, locals := allowanceStore I }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (allowanceWord σ I).toNat))])) := by
    simpa [allowanceWord, allowanceSlot, initState, Stele.EVM.storageLoad,
      State.lookupAccount] using! erc20AllowanceBodyReturns
        (initState σ (Sat256.ofUInt256 g) A I) I
        (by simp only [initState]; exact hwv)
  have hsz4 := erc20AllowanceSelector_size hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus
    · by_cases hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus
      · have hdec0 := erc20Decode_allowance_ok (I := I) hsz68 hcanonOwner hcanonSpender
        have hdec :
            vyperERC20Config.externalABI.decodeCalldata?
              (ERC20.allowanceTransition.params.map Param.name)
              (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata =
                some (allowanceStore I) := by
          simpa [vyperERC20Config] using! hdec0
        exact (erc20X_allowanceFromEntry (g := Sat256.ofUInt256 g) hwv hsz68 hsize hcanonOwner
            hcanonSpender hreach)
          |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
            (returnEquiv_of_encode (Reasoning.Theory.uint256ReturnEncoding (allowanceWord σ I)))
      · have hdec0 := erc20Decode_allowance_none_noncanon_spender
            (I := I) hsz68 hcanonOwner hcanonSpender
        have hdec :
            vyperERC20Config.externalABI.decodeCalldata?
              (ERC20.allowanceTransition.params.map Param.name)
              (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata = none := by
          simpa [vyperERC20Config] using! hdec0
        exact (erc20AllowanceX_noncanon_spender (g := Sat256.ofUInt256 g)
            hwv hsz68 hsize hcanonOwner hcanonSpender hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hdec0 := erc20Decode_allowance_none_noncanon_owner (I := I) hsz68 hcanonOwner
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (ERC20.allowanceTransition.params.map Param.name)
            (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata = none := by
        simpa [vyperERC20Config] using! hdec0
      exact (erc20AllowanceX_noncanon_owner (g := Sat256.ofUInt256 g)
          hwv hsz68 hsize hcanonOwner hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec0 := erc20Decode_allowance_none_short (I := I) hsz4 hshort
    have hdec :
        vyperERC20Config.externalABI.decodeCalldata?
          (ERC20.allowanceTransition.params.map Param.name)
          (transitionSignature ERC20.allowanceTransition).paramTypes I.calldata = none := by
      simpa [vyperERC20Config] using! hdec0
    exact (erc20AllowanceX_shortarg (g := Sat256.ofUInt256 g) hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

theorem erc20AllowanceRuntimeSuccess
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  exact erc20AllowanceBodyCore hcode hwv hsize hsel
    (erc20X_allowanceReach (fork := fork) (σ := σ)
      (A := A) (g := Sat256.ofUInt256 g) hcode hsel)

end VyperERC20
