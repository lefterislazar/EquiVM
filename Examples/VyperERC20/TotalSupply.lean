import Reasoning.WordArithmetic
import Reasoning.Vyper
import Examples.VyperERC20.Common

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace VyperERC20

def totalSupplyWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def totalSupplySelectorWord : UInt256 :=
  ⟨0x18160ddd⟩

/-- Memory after the dispatcher's lookup of bucket 5 (`totalSupply()`). -/
def runtimeDispatchMem : ByteArray :=
  vyperERC20DispatchMem 5

theorem erc20TotalSupplyBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "totalSupply" = none) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm locals ERC20.totalSupplyTransition.body
      (.returned { contract := erc20Contract, locals := locals } evm
        (some [(.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      have her : evalStorageRef vyperERC20Config { contract := erc20Contract, locals := locals } evm
          totalSupplyRef = .ok { base := "totalSupply", steps := [] } := by
        simp [evalStorageRef, evalStorageRefSteps, totalSupplyRef, ERC20.totalSupplyRef,
          EvalResult.bind, pure, bind]
      have hty : storageTypeAt? erc20Contract.storage ({ base := "totalSupply", steps := [] } : EvaledStorageRef)
          = some (.elem (.int uint256Int)) := by
        decide
      exact evalExpr_storage_vyper_uint256_backend (hbackend := rfl) (hcheck := by rfl) (hbase := hlocals)
        (her := her) (hty := hty) (hloc := vyperERC20Config_storage_totalSupply))

theorem erc20X_totalSupplyReach {σ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨769⟩
      [totalSupplySelectorWord] runtimeDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hword : solcSelectorWord I = totalSupplySelectorWord := selectorWord_of_sel (by decide) hsel
  rw [← hword]
  exact vyperERC20Bucket 5 _ hcode (by rw [hword]; decide) (by decide +kernel)
    (Examples.VyperERC20.Bytecode.jumpdest_code rfl rfl)

open vyperERC20Blocks in
theorem erc20X_totalSupplyFromEntry {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨769⟩
      [totalSupplySelectorWord] runtimeDispatchMem (UInt256.ofNat 1) ByteArray.empty σ k C) :
    RDret fork vyperERC20Bytecode g (initState σ g A I) σ
      (UInt256.toByteArray (totalSupplyWord σ I)) := by
  obtain ⟨k, C, r0⟩ := hreach
  have r1 := vyperERC20_block_769_fallthrough (by rd_stack) (by decide) r0
  have r2 := vyperERC20_block_781_fallthrough (by rd_stack) hwv r1
  have r3 := vyperERC20_block_786 (by rd_stack) r2
  rwa [read_write32 _ _ 64 (show runtimeDispatchMem.size = 32 by decide +kernel)] at r3

theorem erc20TotalSupplySelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_totalSupply {cd : ByteArray}
    (hsel : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.totalSupplyTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split (contract := erc20Contract)
    (pre := [ERC20.approveTransition])
    (post := [transferFromTransition, ERC20.balanceOfTransition,
      transferTransition, ERC20.allowanceTransition])
    (hfallback := rfl) (htr := rfl) ?_
    (by rw [selectorOf, vyperERC20TotalSupplySelectorBytes]; exact hsel)
  · intro t ht
    simp only [List.mem_singleton] at ht; subst ht
    rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide

theorem erc20Decode_totalSupply {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (ERC20.totalSupplyTransition.params.map Param.name)
      (transitionSignature ERC20.totalSupplyTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem erc20TotalSupplyBodyCore
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨769⟩
      [totalSupplySelectorWord] runtimeDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  have hsz := erc20TotalSupplySelector_size hsel
  have hd := erc20Dispatch_totalSupply (cd := I.calldata) hsel
  have hdec :
      vyperERC20Config.externalABI.decodeCalldata?
        (ERC20.totalSupplyTransition.params.map Param.name)
        (transitionSignature ERC20.totalSupplyTransition).paramTypes I.calldata =
          some ∅ := by
    simpa [vyperERC20Config, erc20Contract, ERC20.totalSupplyTransition]
      using!
      (decodeCalldataWithMode_empty_ok (mode := DecodeMode.vyper) (cd := I.calldata) hsz)
  have hbody :
      ExecTransitionBody fork vyperERC20Config erc20Contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ ERC20.totalSupplyTransition.body
        (.returned { contract := erc20Contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (totalSupplyWord σ I).toNat))])) := by
    simpa [totalSupplyWord, initState, Stele.EVM.storageLoad, State.lookupAccount] using!
      erc20TotalSupplyBodyReturns
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact (erc20X_totalSupplyFromEntry (g := Sat256.ofUInt256 g) hwv hreach)
    |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
      (returnEquiv_of_encode (Reasoning.Theory.uint256ReturnEncoding (totalSupplyWord σ I)))

theorem erc20TotalSupplyRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ g A I := by
  exact erc20TotalSupplyBodyCore hcode hwv hsel
    (erc20X_totalSupplyReach (fork := fork) (σ := σ)
      (A := A) (g := Sat256.ofUInt256 g) hcode hsel)

end VyperERC20
