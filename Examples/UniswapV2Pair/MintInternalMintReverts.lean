import Reasoning.SolcRoutines
import Examples.UniswapV2Pair.RuntimeBlocks_030
import Examples.UniswapV2Pair.MintInternalMintRuntime

variable {fork : Ethereum.Fork}


open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000


namespace UniswapV2Pair

theorem evalExpr_mintFunction_totalSupply_add_revert
    (evm : EVM.State) (recipient : AccountAddress) (value : UInt256)
    (hover : UInt256.size ≤ mintFunctionTotalSupplyNewNat evm value) :
    evalExpr? config { contract := contract, locals := mintFunctionCallStore recipient value } evm
      (u256 (.binary .add (.storage totalSupplyRef) (.var "value"))) = .revert := by
  have hge : Int.ofNat (mintFunctionTotalSupplyNewNat evm value) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp only [u256, evalExpr?, evalExpr_mintFunction_totalSupply evm recipient value,
    evalExpr_mintFunction_value evm recipient value, EvalResult.bind, bind, pure]
  simp [evalBinaryOp?, uint256Int]
  intro _
  simpa [mintFunctionTotalSupplyNewNat] using hge

theorem evalExpr_mintFunction_to_balance_add_revert
    (evm : EVM.State) (recipient : AccountAddress) (value : UInt256)
    (hover : UInt256.size ≤ mintFunctionToBalanceNewNat evm recipient value) :
    evalExpr? config { contract := contract, locals := mintFunctionCallStore recipient value }
      (mintFunctionAfterTotalSupplyState evm value)
      (u256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .revert := by
  have hge : Int.ofNat (mintFunctionToBalanceNewNat evm recipient value) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp only [u256, evalExpr?, evalExpr_mintFunction_to_balance evm recipient value,
    evalExpr_mintFunction_value (mintFunctionAfterTotalSupplyState evm value) recipient value,
    EvalResult.bind, bind, pure]
  simp [evalBinaryOp?, uint256Int]
  intro _
  simpa [mintFunctionToBalanceNewNat] using hge

theorem uniswapMintFunctionBodyReverts_totalSupplyOverflow
    (evm : EVM.State) (recipient : AccountAddress) (value : UInt256)
    (hover : UInt256.size ≤ mintFunctionTotalSupplyNewNat evm value) :
    ExecFuncBody fork config { contract := contract, locals := mintFunctionCallStore recipient value }
      evm mintFunction.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  change ExecBlock fork config { contract := contract, locals := mintFunctionCallStore recipient value }
    evm
    [ .assign .storage totalSupplyRef
        (u256 (.binary .add (.storage totalSupplyRef) (.var "value"))),
      .assign .storage (balanceOfRef (.var "to"))
        (u256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) ]
    .reverted
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert
      (evalExpr_mintFunction_totalSupply_add_revert evm recipient value hover))

theorem uniswapMintFunctionBodyReverts_balanceOverflow
    (evm : EVM.State) (recipient : AccountAddress) (value : UInt256)
    (hfitSupply : mintFunctionTotalSupplyNewNat evm value < UInt256.size)
    (hover : UInt256.size ≤ mintFunctionToBalanceNewNat evm recipient value)
    (hperm : evm.executionEnv.perm = true) :
    ExecFuncBody fork config { contract := contract, locals := mintFunctionCallStore recipient value }
      evm mintFunction.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  change ExecBlock fork config { contract := contract, locals := mintFunctionCallStore recipient value }
    evm
    [ .assign .storage totalSupplyRef
        (u256 (.binary .add (.storage totalSupplyRef) (.var "value"))),
      .assign .storage (balanceOfRef (.var "to"))
        (u256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) ]
    .reverted
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_mintFunction_totalSupply_add evm recipient value hfitSupply)
      (mintFunctionAssignTotalSupply evm recipient value)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert
      (evalExpr_mintFunction_to_balance_add_revert evm recipient value hover))

theorem uniswapMintFunctionCallRevert_totalSupplyOverflow
    {caller : Frame} {evm : EVM.State}
    {recipient : AccountAddress} {value : UInt256} {args : List Expr} {retVar : Ident}
    (hcontract : caller.contract = contract)
    (hargs : evalExprs? config caller evm args =
      .ok [mintFunctionToValue recipient, mintFunctionValueValue value])
    (hover : UInt256.size ≤ mintFunctionTotalSupplyNewNat evm value)
    (himm : caller.immutables = ∅ := by first | rfl | assumption) :
    ExecStmt fork config caller evm (.internalCall "_mint" args retVar) .reverted := by
  exact internalCallFunctionRevert
    (cfg := config) (caller := caller) (evm := evm)
    (name := "_mint") (retVar := retVar) (args := args)
    (argVals := [mintFunctionToValue recipient, mintFunctionValueValue value])
    (callee := mintFunction) (locals := mintFunctionCallStore recipient value)
    hargs (by simpa [hcontract, himm] using uniswapLookupMintFunction)
    (bindParams_mintFunction_call recipient value)
    (by
      simpa [hcontract, himm] using
        (uniswapMintFunctionBodyReverts_totalSupplyOverflow evm recipient value hover))

theorem uniswapMintFunctionCallRevert_balanceOverflow
    {caller : Frame} {evm : EVM.State}
    {recipient : AccountAddress} {value : UInt256} {args : List Expr} {retVar : Ident}
    (hcontract : caller.contract = contract)
    (hargs : evalExprs? config caller evm args =
      .ok [mintFunctionToValue recipient, mintFunctionValueValue value])
    (hfitSupply : mintFunctionTotalSupplyNewNat evm value < UInt256.size)
    (hover : UInt256.size ≤ mintFunctionToBalanceNewNat evm recipient value)
    (himm : caller.immutables = ∅ := by first | rfl | assumption)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt fork config caller evm (.internalCall "_mint" args retVar) .reverted := by
  exact internalCallFunctionRevert
    (cfg := config) (caller := caller) (evm := evm)
    (name := "_mint") (retVar := retVar) (args := args)
    (argVals := [mintFunctionToValue recipient, mintFunctionValueValue value])
    (callee := mintFunction) (locals := mintFunctionCallStore recipient value)
    hargs (by simpa [hcontract, himm] using uniswapLookupMintFunction)
    (bindParams_mintFunction_call recipient value)
    (by
      simpa [hcontract, himm] using
        (uniswapMintFunctionBodyReverts_balanceOverflow (fork := fork) (hperm := by assumption) evm recipient value hfitSupply hover))

set_option maxHeartbeats 1000000 in
theorem RD.uniswapSafeMathAddOverflow_feeToStaticcall_size164
    {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {a b ret : UInt256} {R : List UInt256} {mem : ByteArray}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD fork uniswapV2PairBytecode ee g s0 ⟨8515⟩ (b :: a :: ret :: R)
      mem feeToStaticcallActiveWords rdata acc k C)
    (hover : UInt256.size ≤ a.toNat + b.toNat)
    (_hmem : mem.size = 164)
    (_hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hov : R.length + 9 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g s0 := by
  have hsum_lt2 : a.toNat + b.toNat < 2 * UInt256.size := by
    have ha : a.toNat < UInt256.size := a.val.isLt
    have hb : b.toNat < UInt256.size := b.val.isLt
    omega
  have hmod : (a.toNat + b.toNat) % UInt256.size =
      a.toNat + b.toNat - UInt256.size := by
    rw [Nat.mod_eq_sub_mod hover]
    exact Nat.mod_eq_of_lt (by omega)
  have haddNat : (a + b).toNat = a.toNat + b.toNat - UInt256.size := by
    rw [uadd_toNat, hmod]
  have hlt : UInt256.lt (a + b) a = ⟨1⟩ := by
    apply ult_one
    rw [haddNat]
    have hb : b.toNat < UInt256.size := b.val.isLt
    omega
  have r := uniswapV2PairBlocks.uniswapV2Pair_block_8515_fallthrough (by rd_stack)
    (by rw [hlt]; decide) h
  exact uniswapV2PairBlocks.uniswapV2Pair_block_8527 (by rd_stack) r

set_option maxHeartbeats 1000000 in
theorem uniswapInternalMintRuntimeTotalSupplyOverflowReverts
    {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {value recipient ret : UInt256} {R : List UInt256}
    (rd8128 : RD fork uniswapV2PairBytecode ee g s0 ⟨8128⟩
      (value :: recipient :: ret :: R) mem feeToStaticcallActiveWords rdata σ k C)
    (hover : UInt256.size ≤ (solcSlotWordAt ⟨0⟩ σ ee).toNat + value.toNat)
    (hmem : mem.size = 164)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g s0 := by
  obtain ⟨_, _, rd8515⟩ :=
    uniswapInternalMintRuntimeTotalSupplyAddEntry rd8128 (by omega)
  exact RD.uniswapSafeMathAddOverflow_feeToStaticcall_size164
    (a := solcSlotWordAt ⟨0⟩ σ ee) (b := value) (ret := ⟨8147⟩)
    (R := value :: recipient :: ret :: R) rd8515 hover hmem hread64
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1000000 in
theorem uniswapInternalMintRuntimeBalanceOverflowReverts
    {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {value recipient ret : UInt256} {R : List UInt256}
    (rd8128 : RD fork uniswapV2PairBytecode ee g s0 ⟨8128⟩
      (value :: recipient :: ret :: R) mem feeToStaticcallActiveWords rdata σ k C)
    (hperm : ee.perm = true)
    (htotalFit : (solcSlotWordAt ⟨0⟩ σ ee).toNat + value.toNat < UInt256.size)
    (hover :
      UInt256.size ≤
        (uniswapCodeOwnerStorageWord ee
          (sstoreAccountMap ee.codeOwner σ ⟨0⟩ (solcSlotWordAt ⟨0⟩ σ ee + value))
          (uniswapInternalMintBalanceHashSlot recipient mem)).toNat + value.toNat)
    (hmem : mem.size = 164)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hov : R.length + 16 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode g s0 := by
  obtain ⟨_, _, rd8515Total⟩ :=
    uniswapInternalMintRuntimeTotalSupplyAddEntry rd8128 (by omega)
  obtain ⟨_, _, rd8147⟩ :=
    uniswapInternalMintRuntimeTotalSupplyAddedEntry rd8515Total htotalFit (by omega)
  obtain ⟨_, _, rd8515Balance⟩ :=
    uniswapInternalMintRuntimeStoreSupplyBalanceAddEntry rd8147 hperm (by omega)
  have hmemHash : (uniswapInternalMintBalanceHashMem recipient mem).size = 164 := by
    rw [uniswapInternalMintBalanceHashMem_size_of_ge64 recipient (by rw [hmem]; omega),
      hmem]
  have hread64Hash :
      (uniswapInternalMintBalanceHashMem recipient mem).readWithPadding 64 32 =
        UInt256.toByteArray ⟨128⟩ :=
    uniswapInternalMintBalanceHashMem_read64_of_ge96 recipient (by rw [hmem]; omega) hread64
  exact RD.uniswapSafeMathAddOverflow_feeToStaticcall_size164
    (a :=
      uniswapCodeOwnerStorageWord ee
        (sstoreAccountMap ee.codeOwner σ ⟨0⟩ (solcSlotWordAt ⟨0⟩ σ ee + value))
        (uniswapInternalMintBalanceHashSlot recipient mem))
    (b := value) (ret := ⟨8190⟩) (R := value :: recipient :: ret :: R)
    rd8515Balance hover hmemHash hread64Hash
    (by simp only [List.length_cons]; omega)

end UniswapV2Pair
