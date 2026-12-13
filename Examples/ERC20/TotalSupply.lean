import Examples.ERC20.Common

/-! # ERC20 — `totalSupply()`

The bytecode run is 148 → 607 (`SLOAD` of slot 2) → 156 → the `uint256` encoder → 169 `RETURN`
(`erc20ReturnUint156`), all generated block summaries. -/

namespace ERC20

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open Examples.ERC20.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The `totalSupply` word of the executing account. -/
abbrev totalSupplyWord (state : TransactionState) (msg : Message fork) : U256 :=
  solcSlotWord state msg 2

/-- The Stele `totalSupply()` body returns the word stored in slot 2. -/
theorem erc20TotalSupplyBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (locals : Store) (h : evm.message.value = 0)
    (hlocals : locals.get? "totalSupply" = none) :
    ExecTransitionBody fork erc20Config erc20Contract evm locals totalSupplyTransition.body
      (.returned { contract := erc20Contract, locals := locals, immutables := imms } evm
        (some [(.int (Int.ofNat ((ownStorage evm).load 2).toNat))]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns
      (evalExpr_storage_scalar_value (layout := erc20StorageLayout)
        (er := { base := "totalSupply", steps := [] }) (hbase := hlocals)
        (t := .int uint256Int)
        (her := by simp [evalStorageRef, evalStorageRefSteps, totalSupplyRef, EvalResult.bind,
          pure, bind])
        (hty := rfl) (hbackend := rfl) (hloc := erc20Config_storage_totalSupply)
        (storageLocLoad_uint256 (ownStorage evm) 2))

/-- The EVM `totalSupply()` run returns the slot-2 word, the state untouched. -/
theorem erc20X_totalSupply (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hreach : AtEntry fork msg state substate g 148) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (totalSupplyWord state msg)) := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, -, h156⟩ := erc20_block_607 hF (by rd_ov) (by jump_dest)
    (erc20_block_148 hF (by rd_ov) h)
  exact erc20ReturnUint156 hF memOk_solcFreePtrMem h156 (by simp)

theorem erc20TotalSupplySelector_size {msg : Message fork} (hsel : selIs msg totalSupplySel) :
    4 ≤ msg.data.size :=
  selIs_size rfl hsel

theorem erc20Dispatch_totalSupply {cd : ByteArray} (hsel : (totalSupplySel == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some totalSupplyTransition := by
  have hcd : cd.extract 0 4 = totalSupplySel := (byteArray_eq_of_beq hsel).symm
  rw [erc20Dispatch_eq, hcd]; decide +kernel

theorem erc20Decode_totalSupply {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    decodeCalldata (totalSupplyTransition.params.map Param.name)
      (transitionSignature totalSupplyTransition).paramTypes cd = some ∅ :=
  decodeCalldata_empty_ok hsz

/-- `totalSupply()` refines its transition. -/
theorem erc20TotalSupplyBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = erc20Bytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg totalSupplySel) :
    runtimeRefinementFor fork erc20Config erc20Contract msg state substate g held := by
  have hreach := erc20ReachTotalSupply hF (state := state) (substate := substate) hcode held hwv
    hsize hsel
  have hbody := erc20TotalSupplyBodyReturns (imms := ∅) (startFrame msg state substate g) ∅ hwv
    (by simp)
  rw [storage_initState_load] at hbody
  exact (erc20X_totalSupply hF hreach).reEquivExecution (erc20Dispatch_totalSupply hsel)
    (erc20Decode_totalSupply (selIs_size rfl hsel)) hbody
    (returnEquiv_of_encode (uint256ReturnEncoding _))

end ERC20
