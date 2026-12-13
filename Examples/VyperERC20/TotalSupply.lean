import Examples.VyperERC20.Common

/-! # Vyper ERC20 — `totalSupply()`

The bytecode run is bucket 5 (769) → 781 (the call value check; there is no call data size check)
→ 786 (`SLOAD` of slot 2, `RETURN`), all generated block summaries.  A non-zero call value reverts
at 801. -/

namespace VyperERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.VyperERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The Stele `totalSupply()` body returns the word stored in slot 2. -/
theorem vyperERC20TotalSupplyBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (locals : Store) (h : evm.message.value = 0)
    (hlocals : locals.get? "totalSupply" = none) :
    ExecTransitionBody fork vyperERC20Config erc20Contract evm locals
      ERC20.totalSupplyTransition.body
      (.returned { contract := erc20Contract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 2).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_vyper_uint256_backend (layout := erc20StorageLayout)
        (er := { base := "totalSupply", steps := [] }) hlocals
        (by simp [evalStorageRef, evalStorageRefSteps, ERC20.totalSupplyRef,
          EvalResult.bind, pure, bind])
        rfl rfl rfl erc20StorageLayout_totalSupply)

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The EVM `totalSupply()` run returns the slot-2 word, the state untouched. -/
theorem vyperERC20X_totalSupply (hwv : msg.value = 0)
    (hreach : AtEntry fork msg state substate g 781 5) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (state.getStorage msg.currentTarget (U256.toBeBytes (2 : U256)))) := by
  obtain ⟨_, h⟩ := hreach
  exact vyperERC20_block_786 hF (by rd_ov) (holds_writeWord (dispMem_mod 5 (by decide)) 64 _)
    (size_wordBytes _) (vyperERC20_block_781_fallthrough hF (by rd_ov) hwv h)

theorem vyperERC20X_totalSupply_nonPayable (hwv : msg.value ≠ 0)
    (hreach : AtEntry fork msg state substate g 781 5) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := hreach
  vyperERC20_block_801 hF (by rd_ov) (vyperERC20_block_781_taken hF (by rd_ov) hwv h)

end Runs

theorem vyperERC20Dispatch_totalSupply {cd : ByteArray}
    (hsel : (totalSupplySel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some ERC20.totalSupplyTransition := by
  have hcd : cd.extract 0 4 = totalSupplySel := (byteArray_eq_of_beq hsel).symm
  rw [vyperERC20Dispatch_eq, hcd]; decide +kernel

/-- `totalSupply()` refines its transition. -/
theorem vyperERC20TotalSupplyBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = vyperERC20Bytecode)
    (hsel : selIs msg totalSupplySel) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract msg state substate g held := by
  have hreach := vyperERC20ReachTotalSupply hF (state := state) (substate := substate) hcode held
    hsel
  have hd := vyperERC20Dispatch_totalSupply hsel
  by_cases hwv : msg.value = 0
  · have hbody := vyperERC20TotalSupplyBodyReturns (imms := ∅) (startFrame msg state substate g)
      ∅ hwv (by simp)
    rw [storage_initState_load] at hbody
    exact (vyperERC20X_totalSupply hF hwv hreach).reEquivExecution hd
      (decodeCalldataWithMode_empty_ok (mode := .vyper) (selIs_size rfl hsel)) hbody
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · exact Reasoning.VyperDispatch.RDrev.reEquivOfDispatch hd
      (fun _ => vyperERC20BodyReverts_nonPayable _ (by simp [erc20Contract]) _ _ hwv)
      (vyperERC20X_totalSupply_nonPayable hF hwv hreach)

end VyperERC20
