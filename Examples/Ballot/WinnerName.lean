import Examples.Ballot.WinningProposal
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Ballot

/-! ## `winnerName()` -/

def winnerNameNameSlot (w : UInt256) : UInt256 :=
  UInt256.mul w ⟨2⟩ + proposalsDataBase

def winnerNameNameLoc (w : UInt256) : StorageLoc :=
  { slot := winnerNameNameSlot w, offset := 0, size := 32, hbound := by decide,
    type := .bytes ⟨31, by decide⟩ }

def winnerNameNameEvaledRef (w : UInt256) : EvaledStorageRef :=
  { base := "proposals",
    steps := [.aindex (.int (Int.ofNat w.toNat)), .field "name"] }

def winnerNameStoreAfterWinningProposal (w : UInt256) : Store :=
  (∅ : Store).insert "w" (.int (Int.ofNat w.toNat))

def winnerNameNameCurrent (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
    (winnerNameNameSlot (winningProposalResultCurrent evm))

def winnerNameNameWord (sigma : AccountMap) (I : ExecutionEnv) : UInt256 :=
  sigma.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD (winnerNameNameSlot (winningProposalResultWord sigma I)) ⟨0⟩)

theorem winnerNameNameCurrent_init {σ A I} {g : Sat256} :
    winnerNameNameCurrent (initState σ g A I) =
      winnerNameNameWord σ I := by
  rw [winnerNameNameCurrent, winnerNameNameWord]
  rw [winningProposalResultCurrent_init]
  rfl

theorem winnerNameNameSlot_spec (w : UInt256) :
    winnerNameNameSlot w = proposalElemSlot (.int (Int.ofNat w.toNat)) := by
  unfold winnerNameNameSlot proposalElemSlot
  rw [keyValueToWord_uint256]
  rw [u256_mul_two_ofNat]
  exact u256_add_comm _ _

theorem winnerNameArrayIndexInBounds_ok (evm : EVM.State) (w : UInt256)
    (hbound : w.toNat < (winningProposalLengthCurrent evm).toNat) :
    arrayIndexInBounds? ballotConfig evm ballotContract.storage "proposals" []
      (.int (Int.ofNat w.toNat)) = .ok () :=
  winningProposalArrayIndexInBounds_ok evm w hbound

theorem winnerNameArrayIndexInBounds_revert (evm : EVM.State) (w : UInt256)
    (hbound : ¬ w.toNat < (winningProposalLengthCurrent evm).toNat) :
    arrayIndexInBounds? ballotConfig evm ballotContract.storage "proposals" []
      (.int (Int.ofNat w.toNat)) = .revert := by
  have hboundStorage :
      ¬ w.toNat <
        UInt256.toNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩) := by
    simpa [winningProposalLengthCurrent] using hbound
  have hleStorage :
      UInt256.toNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩) ≤ w.toNat :=
    Nat.le_of_not_gt hboundStorage
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp [hleStorage]

theorem winnerNameEvalName (evm : EVM.State) (locals : Store) (w : UInt256)
    (hbaseProposals : locals.get? "proposals" = none)
    (hw : locals.get? "w" = some (.int (Int.ofNat w.toNat)))
    (hbound : w.toNat < (winningProposalLengthCurrent evm).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := locals } evm
      (.storage (proposalF (.var "w") "name")) =
        .ok (.fixedBytes ⟨31, by decide⟩
          (EVM.Word.toBytesBE
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (winnerNameNameSlot w)))) := by
  have hbase : locals.get? (proposalF (.var "w") "name").base = none := by
    simpa [proposalF] using hbaseProposals
  have hwEval :
      evalExpr? ballotConfig { contract := ballotContract, locals := locals } evm
        (.var "w") = .ok (.int (Int.ofNat w.toNat)) :=
    winningProposalEvalVar evm locals "w" w hw
  have hboundsOk :
      arrayIndexInBounds? ballotConfig evm ballotContract.storage "proposals" []
        (.int (Int.ofNat w.toNat)) = .ok () :=
    winnerNameArrayIndexInBounds_ok evm w hbound
  have her :
      evalStorageRef ballotConfig { contract := ballotContract, locals := locals } evm
        (proposalF (.var "w") "name") = .ok (winnerNameNameEvaledRef w) := by
    simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def,
      evalStorageRefStep.eq_def, hwEval, valueToKey?, EvalResult.ofOption, EvalResult.bind,
      bind, pure, List.nil_append]
    rw [hboundsOk]
    simp [winnerNameNameEvaledRef]
  have hty :
      storageTypeAt? ballotContract.storage (winnerNameNameEvaledRef w) =
        some (.elem (.bytes ⟨31, by decide⟩)) := by
    simp [winnerNameNameEvaledRef, storageTypeAt?, storageTypeStep?, ballotContract,
      ballotStorageDecls, proposalStructTy, bytes32St]
  have hloc :
      ballotConfig.storageBackend.locate? (winnerNameNameEvaledRef w) =
        some (.leaf (winnerNameNameLoc w)) := by
    simp [winnerNameNameEvaledRef, winnerNameNameLoc, ballotConfig,
      winnerNameNameSlot_spec]
  have hload :
      storageLocLoad evm (winnerNameNameLoc w) =
        .fixedBytes ⟨31, by decide⟩
          (EVM.Word.toBytesBE
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (winnerNameNameSlot w))) := by
    simpa [winnerNameNameLoc] using! (storageLocLoad_bytes32 evm (winnerNameNameSlot w))
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bytes ⟨31, by decide⟩) (hbase := hbase)
    (her := her) (hty := hty) (hloc := hloc)]
  rw [hload]

theorem winnerNameEvalName_revert (evm : EVM.State) (locals : Store) (w : UInt256)
    (hbaseProposals : locals.get? "proposals" = none)
    (hw : locals.get? "w" = some (.int (Int.ofNat w.toNat)))
    (hbound : ¬ w.toNat < (winningProposalLengthCurrent evm).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := locals } evm
      (.storage (proposalF (.var "w") "name")) = .revert := by
  have hbaseNameGet :
      locals[(proposalF (.var "w") "name").base]? = none := by
    rw [← Std.HashMap.get?_eq_getElem?]
    simpa [proposalF] using hbaseProposals
  have hwEval :
      evalExpr? ballotConfig { contract := ballotContract, locals := locals } evm
        (.var "w") = .ok (.int (Int.ofNat w.toNat)) :=
    winningProposalEvalVar evm locals "w" w hw
  have hboundsRevert :
      arrayIndexInBounds? ballotConfig evm ballotContract.storage "proposals" []
        (.int (Int.ofNat w.toNat)) = .revert :=
    winnerNameArrayIndexInBounds_revert evm w hbound
  have herNameRevert :
      evalStorageRef ballotConfig { contract := ballotContract, locals := locals } evm
        (proposalF (.var "w") "name") = .revert := by
    simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def,
      evalStorageRefStep.eq_def, hwEval, valueToKey?, EvalResult.ofOption, EvalResult.bind,
      bind, pure, List.nil_append]
    rw [hboundsRevert]
  simp [evalExpr?, resolveStorageRef?, hbaseNameGet, herNameRevert, EvalResult.bind, bind]

theorem ballotWinningProposal_lookup :
    lookupCallable? ballotContract "winningProposal" = some winningProposalTransition.toCallable := by
  rfl

theorem ballotWinningProposal_bind :
    bindParams? winningProposalTransition.toCallable.params [] = some ∅ := rfl

theorem ballotWinnerNameBodyReturns (evm : EVM.State)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound :
      (winningProposalResultCurrent evm).toNat < (winningProposalLengthCurrent evm).toNat) :
    ∃ locals', ExecTransitionBody fork ballotConfig ballotContract evm ∅ winnerNameTransition.body
      (.returned { contract := ballotContract, locals := locals' } evm
        (some [(.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE (winnerNameNameCurrent evm)))])) := by
  let w := winningProposalResultCurrent evm
  let Lw := winnerNameStoreAfterWinningProposal w
  obtain ⟨calleeLocals, hcallee⟩ := ballotWinningProposalBodyReturns evm ∅ h (by simp)
  have hcall : ExecStmt fork ballotConfig { contract := ballotContract, locals := ∅ } evm
      (.internalCall "winningProposal" [] "w")
      (.ok { contract := ballotContract, locals := Lw } evm) := by
    simpa [Lw, winnerNameStoreAfterWinningProposal, w] using
      internalCallTransitionReturn (cfg := ballotConfig)
        (caller := { contract := ballotContract, locals := ∅ }) (evm := evm)
        (calleeEvm := evm) (name := "winningProposal") (args := []) (retVar := "w")
        (argVals := []) (callee := winningProposalTransition) (locals := ∅)
        (calleeStele := { contract := ballotContract, locals := calleeLocals })
        (value := .int (Int.ofNat (winningProposalResultCurrent evm).toNat))
        (by rfl) ballotWinningProposal_lookup ballotWinningProposal_bind hcallee
  have hbase : Lw.get? "proposals" = none := by
    simp [Lw, winnerNameStoreAfterWinningProposal]
  have hw : Lw.get? "w" = some (.int (Int.ofNat w.toNat)) := by
    simp [Lw, winnerNameStoreAfterWinningProposal]
  have hret :
      evalExpr? ballotConfig { contract := ballotContract, locals := Lw } evm
        (.storage (proposalF (.var "w") "name")) =
          .ok (.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE (winnerNameNameCurrent evm))) := by
    simpa [winnerNameNameCurrent, w] using winnerNameEvalName evm Lw w hbase hw hbound
  refine ⟨Lw, ExecFuncBody.execBlockRet ?_⟩
  rw [winnerNameTransition]
  exact ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
    ExecBlock.consNormal hcall <|
      ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton hret))

theorem ballotWinnerNameBodyReverts_oob (evm : EVM.State)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hbound :
      ¬ (winningProposalResultCurrent evm).toNat < (winningProposalLengthCurrent evm).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm ∅ winnerNameTransition.body .reverted := by
  let w := winningProposalResultCurrent evm
  let Lw := winnerNameStoreAfterWinningProposal w
  obtain ⟨calleeLocals, hcallee⟩ := ballotWinningProposalBodyReturns evm ∅ h (by simp)
  have hcall : ExecStmt fork ballotConfig { contract := ballotContract, locals := ∅ } evm
      (.internalCall "winningProposal" [] "w")
      (.ok { contract := ballotContract, locals := Lw } evm) := by
    simpa [Lw, winnerNameStoreAfterWinningProposal, w] using
      internalCallTransitionReturn (cfg := ballotConfig)
        (caller := { contract := ballotContract, locals := ∅ }) (evm := evm)
        (calleeEvm := evm) (name := "winningProposal") (args := []) (retVar := "w")
        (argVals := []) (callee := winningProposalTransition) (locals := ∅)
        (calleeStele := { contract := ballotContract, locals := calleeLocals })
        (value := .int (Int.ofNat (winningProposalResultCurrent evm).toNat))
        (by rfl) ballotWinningProposal_lookup ballotWinningProposal_bind hcallee
  have hbase : Lw.get? "proposals" = none := by
    simp [Lw, winnerNameStoreAfterWinningProposal]
  have hw : Lw.get? "w" = some (.int (Int.ofNat w.toNat)) := by
    simp [Lw, winnerNameStoreAfterWinningProposal]
  have hret :
      evalExpr? ballotConfig { contract := ballotContract, locals := Lw } evm
        (.storage (proposalF (.var "w") "name")) = .revert := by
    simpa [w] using winnerNameEvalName_revert evm Lw w hbase hw hbound
  exact ExecFuncBody.execBlockRevert <| by
    rw [winnerNameTransition]
    exact ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true h)) <|
      ExecBlock.consNormal hcall <|
        ExecBlock.consRevert (ExecStmt.returnRevert (by simp [evalExprs?, hret, EvalResult.bind, bind, pure]))

/-! ## EVM body for `winnerName` -/

theorem winnerNameNameSlot_evm (w : UInt256) :
    (⟨0⟩ : UInt256) + (UInt256.mul ⟨2⟩ w + proposalsDataBase) =
      winnerNameNameSlot w := by
  unfold winnerNameNameSlot
  rw [u256_zero_add]
  rw [u256_mul_comm ⟨2⟩ w]

open ballotBlocks in
theorem ballotX_winnerName_ok {σ A I} {g : Sat256} {sel : UInt256}
    (hbound : (winningProposalResultWord σ I).toNat < (winningProposalLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I g
      (initState σ g A I) ⟨417⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork ballotBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (winnerNameNameWord σ I)) := by
  obtain ⟨_, _, rd417⟩ := hreach
  have rd1315 := ballot_block_1700 (by rd_stack) (ballot_block_417 (by rd_stack) rd417)
  obtain ⟨mem', _, _, hmem', hread64', rd1711⟩ :=
    ballotWinningProposalRoutine (σ := σ) (I := I) (g := g)
      (s0 := initState σ g A I) (ret := ⟨1711⟩)
      (R := [⟨2⟩, ⟨0⟩, ⟨272⟩, sel]) (mem := solcFreePtrMem)
      (rdata := ByteArray.empty) solcFreePtrMem_size solcFreePtrMem_read64 (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega) rd1315
  have hlt : UInt256.lt (winningProposalResultWord σ I) (winningProposalLengthWord σ I) = ⟨1⟩ :=
    ult_one hbound
  obtain ⟨_, _, r1⟩ := ballot_block_1711_taken (by rd_stack) (by erw [hlt]; decide) rd1711
  obtain ⟨_, _, r2⟩ := ballot_block_1727 (by rd_stack) (by jump_dest) r1
  let nameBaseMem := winningProposalStoreBaseMem mem'
  have hnameBaseMemSize : nameBaseMem.size = 96 := by
    simpa [nameBaseMem] using winningProposalStoreBaseMem_size mem' hmem'
  have hnameBaseMemRead64 : nameBaseMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
    simpa [nameBaseMem] using winningProposalStoreBaseMem_read64 mem' hmem' hread64'
  have hm : (⟨2⟩ : UInt256).toByteArray.write 0 mem' (⟨0⟩ : UInt256).toNat 32 = nameBaseMem :=
    rfl
  have hkeccak : keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) nameBaseMem = proposalsDataBase :=
    winningProposalStoreBaseMem_keccak mem' hmem'
  have hslot : (⟨0⟩ : UInt256) + (UInt256.mul (UInt256.ofNat 2) (winningProposalResultWord σ I) +
      proposalsDataBase) = winnerNameNameSlot (winningProposalResultWord σ I) :=
    winnerNameNameSlot_evm _
  simp only [rd_block, hm, hkeccak, hslot] at r2
  have r3 := ballot_block_272 (by rd_stack) r2
  have hfp : memLoad (UInt256.ofNat 64) nameBaseMem = ⟨128⟩ :=
    mloadFreePtrValue (by rw [hnameBaseMemSize]; decide) hnameBaseMemRead64
  simp only [rd_block, hfp] at r3
  let retMem := winningProposalReturnFromMem nameBaseMem (winnerNameNameWord σ I)
  have hmload64 :
      (if (⟨64⟩ : UInt256).toNat ≥ retMem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (retMem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩ := by
    simpa [retMem] using
      winningProposalReturnFromMem_mload64 nameBaseMem (winnerNameNameWord σ I)
        hnameBaseMemSize hnameBaseMemRead64
  have hread128 :
      retMem.readWithPadding 128 32 = UInt256.toByteArray (winnerNameNameWord σ I) := by
    simpa [retMem] using
      winningProposalReturnFromMem_read128 nameBaseMem (winnerNameNameWord σ I)
        hnameBaseMemSize
  exact RD.ballotReturnOneWord194OfMem (r3.ballotCast (mem' := retMem) rfl rfl (by decide) rfl)
    hmload64 hread128 (by simp only [List.length_cons, List.length_nil]; omega)

open ballotBlocks in
theorem ballotX_winnerName_oob {σ A I} {g : Sat256} {sel : UInt256}
    (hbound : ¬ (winningProposalResultWord σ I).toNat < (winningProposalLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I g
      (initState σ g A I) ⟨417⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd417⟩ := hreach
  have rd1315 := ballot_block_1700 (by rd_stack) (ballot_block_417 (by rd_stack) rd417)
  obtain ⟨_, _, _, _, _, rd1711⟩ :=
    ballotWinningProposalRoutine (σ := σ) (I := I) (g := g)
      (s0 := initState σ g A I) (ret := ⟨1711⟩)
      (R := [⟨2⟩, ⟨0⟩, ⟨272⟩, sel]) (mem := solcFreePtrMem)
      (rdata := ByteArray.empty) solcFreePtrMem_size solcFreePtrMem_read64 (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega) rd1315
  have hlt : UInt256.lt (winningProposalResultWord σ I) (winningProposalLengthWord σ I) = ⟨0⟩ :=
    ult_zero (Nat.le_of_not_gt hbound)
  obtain ⟨_, _, r1⟩ := ballot_block_1711_fallthrough (by rd_stack) hlt rd1711
  exact ballot_block_1815 (by rd_stack) (ballot_block_1720 (by rd_stack) r1)

/-! ## Dispatch/decode bridge -/

theorem ballotWinnerNameSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xe2, 0xba, 0x53, 0xf0]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xe2, 0xba, 0x53, 0xf0]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ballotDispatch_winnerName {cd : ByteArray}
    (hsel : ((⟨#[0xe2, 0xba, 0x53, 0xf0]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some winnerNameTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xe2, 0xba, 0x53, 0xf0]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [voteTransition, proposalsGetter, chairpersonGetter, delegateTransition,
      winningProposalTransition, giveRightToVoteTransition, votersGetter])
    (post := [])
    rfl rfl ?_ (by rw [selectorOf, ballotWinnerNameSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, ballotVoteSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotProposalsSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotChairpersonSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotDelegateSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotWinningProposalSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotGiveRightToVoteSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotVotersSelectorBytes, hcd]; decide

theorem ballotDecode_winnerName {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (winnerNameTransition.params.map Param.name)
      (transitionSignature winnerNameTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem ballotWinnerNameBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0xe2, 0xba, 0x53, 0xf0]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨417⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hsz4 := ballotWinnerNameSelector_size hsel
  have hd := ballotDispatch_winnerName (cd := I.calldata) hsel
  have hdec := ballotDecode_winnerName (I := I) hsz4
  by_cases hbound :
      (winningProposalResultWord σ I).toNat < (winningProposalLengthWord σ I).toNat
  · have hboundCurrent :
        (winningProposalResultCurrent
          (initState σ (Sat256.ofUInt256 g) A I)).toNat <
          (winningProposalLengthCurrent
            (initState σ (Sat256.ofUInt256 g) A I)).toNat := by
      simpa [winningProposalResultCurrent_init,
        winningProposalLengthWord_eq_current_init] using! hbound
    obtain ⟨locals', hbody⟩ := ballotWinnerNameBodyReturns
      (initState σ (Sat256.ofUInt256 g) A I)
      (by simp only [initState]; exact hwv) hboundCurrent
    have hname :
        winnerNameNameCurrent
            (initState σ (Sat256.ofUInt256 g) A I) =
          winnerNameNameWord σ I := by
      exact winnerNameNameCurrent_init
    exact (ballotX_winnerName_ok (g := Sat256.ofUInt256 g) hbound hreach)
      |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
        (by simpa [hname] using! (returnEquiv_of_encode (abit := bytes32)
          (rv := .fixedBytes ⟨31, by decide⟩
            (EVM.Word.toBytesBE (winnerNameNameWord σ I)))
          (o := UInt256.toByteArray (winnerNameNameWord σ I))
          (by simpa [bytes32] using bytes32ReturnEncoding (winnerNameNameWord σ I))))
  · have hboundCurrent :
        ¬ (winningProposalResultCurrent
          (initState σ (Sat256.ofUInt256 g) A I)).toNat <
          (winningProposalLengthCurrent
            (initState σ (Sat256.ofUInt256 g) A I)).toNat := by
      simpa [winningProposalResultCurrent_init,
        winningProposalLengthWord_eq_current_init] using! hbound
    have hbody := ballotWinnerNameBodyReverts_oob (fork := fork)
      (initState σ (Sat256.ofUInt256 g) A I)
      (by simp only [initState]; exact hwv) hboundCurrent
    exact (ballotX_winnerName_oob (g := Sat256.ofUInt256 g) hbound hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end Ballot
