import Examples.Ballot.Delegate

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Ballot

/-! ## Parameterized helpers for the `delegate(address)` loop current word -/

abbrev delegateCurrentToValue (w : UInt256) : Value :=
  .address (AccountAddress.ofNat w.toNat)

abbrev delegateCurrentStore (w : UInt256) : Store :=
  (∅ : Store).insert "to" (delegateCurrentToValue w)

abbrev delegateCurrentWithSenderStore (I : ExecutionEnv) (w : UInt256) : Store :=
  (delegateCurrentStore w).insert "sender" (.storageRef (delegateSenderRef I) voterStructTy)

def delegateCurrentVoterRef (w : UInt256) : EvaledStorageRef :=
  { base := "voters", steps := [.mindex (.address (AccountAddress.ofNat w.toNat))] }

def delegateCurrentVoterFieldRef (w : UInt256) (field : Ident) : EvaledStorageRef :=
  { base := "voters",
    steps := [.mindex (.address (AccountAddress.ofNat w.toNat)), .field field] }

abbrev delegateCurrentWithDelegateStore (I : ExecutionEnv) (w : UInt256) : Store :=
  (delegateCurrentWithSenderStore I w).insert "delegate_"
    (.storageRef (delegateCurrentVoterRef w) voterStructTy)

def delegateCurrentLoopMem (I : ExecutionEnv) (w : UInt256) : ByteArray :=
  delegateLoopHashMem w (delegateSourceWord I)

theorem delegateCurrentStore_to (w : UInt256) :
    (delegateCurrentStore w).get? "to" = some (delegateCurrentToValue w) := by
  simp [delegateCurrentStore]

theorem delegateCurrentWithSenderStore_to (I : ExecutionEnv) (w : UInt256) :
    (delegateCurrentWithSenderStore I w).get? "to" =
      some (delegateCurrentToValue w) := by
  unfold delegateCurrentWithSenderStore
  rw [store_get_ne (delegateCurrentStore w) (.storageRef (delegateSenderRef I) voterStructTy)
    (by decide), delegateCurrentStore_to]

theorem delegateCurrentWithDelegateStore_to (I : ExecutionEnv) (w : UInt256) :
    (delegateCurrentWithDelegateStore I w).get? "to" =
      some (delegateCurrentToValue w) := by
  unfold delegateCurrentWithDelegateStore
  rw [store_get_ne (delegateCurrentWithSenderStore I w)
    (.storageRef (delegateCurrentVoterRef w) voterStructTy) (by decide),
    delegateCurrentWithSenderStore_to]

def delegateCurrentVoterPackedCurrent (evm : EVM.State) (w : UInt256) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateVoterPackedSlot w)

abbrev delegateCurrentVoterDelegateWordCurrent (evm : EVM.State) (w : UInt256) : UInt256 :=
  UInt256.land (UInt256.div (delegateCurrentVoterPackedCurrent evm w) ⟨256⟩) solcAddrMask

theorem delegateCurrentVoterDelegateWordCurrent_init {σ A I} {g : Sat256}
    {w : UInt256} :
    delegateCurrentVoterDelegateWordCurrent (initState σ g A I) w =
      delegateVoterDelegateWord σ I w := by
  rfl

abbrev delegateCurrentNextValue (evm : EVM.State) (w : UInt256) : Value :=
  .address (AccountAddress.ofNat (delegateCurrentVoterDelegateWordCurrent evm w).toNat)

abbrev delegateCurrentNextStore (evm : EVM.State) (I : ExecutionEnv) (w : UInt256) : Store :=
  (delegateCurrentWithSenderStore I w).insert "to" (delegateCurrentNextValue evm w)

theorem delegateCurrentNextStore_to (evm : EVM.State) (I : ExecutionEnv) (w : UInt256) :
    (delegateCurrentNextStore evm I w).get? "to" = some (delegateCurrentNextValue evm w) := by
  simp [delegateCurrentNextStore]

theorem delegateCurrentDelegateAddress_ne_zero (evm : EVM.State) (w : UInt256)
    (hdelegate : delegateCurrentVoterDelegateWordCurrent evm w ≠ ⟨0⟩) :
    AccountAddress.ofNat (delegateCurrentVoterDelegateWordCurrent evm w).toNat ≠
      AccountAddress.ofNat 0 := by
  intro haddr
  apply hdelegate
  apply u256_inj
  have hval := congrArg Fin.val haddr
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat, Fin.val_ofNat] at hval
  rw [Nat.mod_eq_of_lt (by
    exact solcAddrMask_result_canonical
      (UInt256.div (delegateCurrentVoterPackedCurrent evm w) ⟨256⟩))] at hval
  exact hval

theorem delegateWord_eq_source_of_address_eq_source {I : ExecutionEnv} {x : UInt256}
    (hcanon : x.toNat < EVM.addressModulus)
    (haddr : AccountAddress.ofNat x.toNat = I.source) :
    x = delegateSourceWord I := by
  apply u256_inj
  have hval := congrArg Fin.val haddr
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat] at hval
  rw [Nat.mod_eq_of_lt (by
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  rw [delegateSourceWord_toNat]
  exact hval

theorem evalExpr_delegate_current_to (evm : EVM.State) (I : ExecutionEnv) (w : UInt256) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (.var "to") = .ok (delegateCurrentToValue w) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable
      ((delegateCurrentWithSenderStore I w).get? "to") = .ok (delegateCurrentToValue w)
  rw [delegateCurrentWithSenderStore_to]
  rfl

theorem evalStorageRef_delegate_current_voterField (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (field : Ident) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (voterF (.var "to") field) = .ok (delegateCurrentVoterFieldRef w field) := by
  simp only [evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def, voterF,
    evalExpr_delegate_current_to evm I w, delegateCurrentToValue, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  simp [delegateCurrentVoterFieldRef]

theorem resolveStorageRef_delegate_current_voterDelegate (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (voterF (.var "to") "delegate") =
        .ok (delegateCurrentVoterFieldRef w "delegate", .elem .address) := by
  exact resolveStorageRef?_ok
    (hbase := by simp [delegateCurrentWithSenderStore, delegateCurrentStore, voterF])
    (her := evalStorageRef_delegate_current_voterField evm I w "delegate")
    (hty := by
      simp [delegateCurrentVoterFieldRef, storageTypeAt?, storageTypeStep?, ballotContract,
        ballotStorageDecls, voterStructTy, addrSt])

theorem evalExpr_delegate_current_voter_delegate (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (.storage (voterF (.var "to") "delegate")) =
        .ok (delegateCurrentNextValue evm w) := by
  have hresolve := resolveStorageRef_delegate_current_voterDelegate evm I w
  have hread :
      ballotConfig.storageBackend.read (delegateCurrentVoterFieldRef w "delegate")
        (.elem .address) evm =
        .ok (delegateCurrentNextValue evm w) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := delegateVoterPackedSlot w, offset := 1, size := 20,
          hbound := _, type := .address }) =
      EvalResult.ok (delegateCurrentNextValue evm w)
    rw [storageLocLoad_address_offset1]
    simp [delegateCurrentNextValue, delegateCurrentVoterDelegateWordCurrent,
      delegateCurrentVoterPackedCurrent]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_current_loop_done (evm : EVM.State) (I : ExecutionEnv) (w : UInt256)
    (hdelegate : delegateCurrentVoterDelegateWordCurrent evm w = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr) =
        .ok (.bool false) := by
  have hstorage := evalExpr_delegate_current_voter_delegate evm I w
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure, hstorage, zeroAddr,
    evalBinaryOp?, hdelegate, addrSt, castValue?]

theorem evalExpr_delegate_current_loop_continues (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (hdelegate : delegateCurrentVoterDelegateWordCurrent evm w ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr) =
        .ok (.bool true) := by
  have hstorage := evalExpr_delegate_current_voter_delegate evm I w
  have haddr := delegateCurrentDelegateAddress_ne_zero evm w hdelegate
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure, hstorage, zeroAddr,
    evalBinaryOp?, haddr, addrSt, castValue?]

theorem assign_delegate_current_to_next (evm : EVM.State) (I : ExecutionEnv) (w : UInt256) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } evm
      .localVar ({ base := "to" } : StorageRef) (delegateCurrentNextValue evm w) =
        .ok ({ contract := ballotContract, locals := delegateCurrentNextStore evm I w }, evm) := by
  have hget :
      (delegateCurrentWithSenderStore I w)["to"]? = some (delegateCurrentToValue w) := by
    rw [← Std.HashMap.get?_eq_getElem?]
    exact delegateCurrentWithSenderStore_to I w
  simp [assignStorageRef?, updateLocalPath?, delegateCurrentNextStore, EvalResult.bind,
    bind, pure]

theorem evalExpr_delegate_current_next_ne_sender_true (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (hsrc : evm.executionEnv.source = I.source)
    (hnotSender : delegateCurrentVoterDelegateWordCurrent evm w ≠ delegateSourceWord I) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentNextStore evm I w }
      evm (.binary .ne (.var "to") sender) = .ok (.bool true) := by
  have haddr :
      AccountAddress.ofNat (delegateCurrentVoterDelegateWordCurrent evm w).toNat ≠
        evm.executionEnv.source := by
    intro h
    apply hnotSender
    apply delegateWord_eq_source_of_address_eq_source
      (solcAddrMask_result_canonical (UInt256.div (delegateCurrentVoterPackedCurrent evm w) ⟨256⟩))
    simpa [hsrc] using h
  have htoExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentNextStore evm I w }
        evm (.var "to") = .ok (delegateCurrentNextValue evm w) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((delegateCurrentNextStore evm I w).get? "to") = .ok (delegateCurrentNextValue evm w)
    rw [delegateCurrentNextStore_to]
    rfl
  have hsenderExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentNextStore evm I w }
        evm sender = .ok (.address evm.executionEnv.source) := by
    unfold sender
    rw [evalExpr?]
    rfl
  simpa [evalExpr?, EvalResult.bind, bind, htoExpr, hsenderExpr, delegateCurrentNextValue,
    evalBinaryOp?] using haddr

theorem evalExpr_delegate_current_next_ne_sender_false (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (hsrc : evm.executionEnv.source = I.source)
    (hSender : delegateCurrentVoterDelegateWordCurrent evm w = delegateSourceWord I) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentNextStore evm I w }
      evm (.binary .ne (.var "to") sender) = .ok (.bool false) := by
  have haddr :
      AccountAddress.ofNat (delegateCurrentVoterDelegateWordCurrent evm w).toNat =
        evm.executionEnv.source := by
    rw [hSender]
    simpa [hsrc] using delegateSource_ofNat I
  have htoExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentNextStore evm I w }
        evm (.var "to") = .ok (delegateCurrentNextValue evm w) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((delegateCurrentNextStore evm I w).get? "to") = .ok (delegateCurrentNextValue evm w)
    rw [delegateCurrentNextStore_to]
    rfl
  have hsenderExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentNextStore evm I w }
        evm sender = .ok (.address evm.executionEnv.source) := by
    unfold sender
    rw [evalExpr?]
    rfl
  simp [evalExpr?, EvalResult.bind, bind, htoExpr, hsenderExpr, delegateCurrentNextValue, haddr,
    evalBinaryOp?]

theorem ballotDelegateStele_loopExitCurrent (evm : EVM.State) (I : ExecutionEnv) (w : UInt256)
    (hdelegate : delegateCurrentVoterDelegateWordCurrent evm w = ⟨0⟩) :
    ExecStmt fork ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm
      (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
        [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
          .require (.binary .ne (.var "to") sender) ])
      (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } evm) := by
  exact ExecStmt.whileFalse (evalExpr_delegate_current_loop_done evm I w hdelegate)

theorem ballotDelegateStele_loopContinueBodyCurrent (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (hsrc : evm.executionEnv.source = I.source)
    (hnotSender : delegateCurrentVoterDelegateWordCurrent evm w ≠ delegateSourceWord I) :
    ExecBlock fork ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm
      [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
        .require (.binary .ne (.var "to") sender) ]
      (.ok { contract := ballotContract, locals := delegateCurrentNextStore evm I w } evm) := by
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
      (evalExpr_delegate_current_voter_delegate evm I w)
      (assign_delegate_current_to_next evm I w))
    (ExecBlock.consNormal
      (ExecStmt.requireTrue
        (evalExpr_delegate_current_next_ne_sender_true evm I w hsrc hnotSender))
      ExecBlock.nil)

theorem ballotDelegateStele_loopRevertSenderCurrent (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (hsrc : evm.executionEnv.source = I.source)
    (hdelegate : delegateCurrentVoterDelegateWordCurrent evm w ≠ ⟨0⟩)
    (hSender : delegateCurrentVoterDelegateWordCurrent evm w = delegateSourceWord I) :
    ExecStmt fork ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm
      (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
        [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
          .require (.binary .ne (.var "to") sender) ])
      .reverted := by
  refine ExecStmt.whileRevert (evalExpr_delegate_current_loop_continues evm I w hdelegate) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
      (evalExpr_delegate_current_voter_delegate evm I w)
      (assign_delegate_current_to_next evm I w))
      (ExecBlock.consRevert
      (ExecStmt.requireFalse
        (evalExpr_delegate_current_next_ne_sender_false evm I w hsrc hSender)))

/-! ### EVM loop segment at pc 972 (first iteration, sender hashing memory) -/

theorem ballotDelegateX_loopExitFrom972 {σ A I} {g : Sat256}
    {sel w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hdelegate : delegateVoterDelegateWord σ I w = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateHashMem (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd972⟩ := hreach
  exact ballotDelegateX_loopExitCore hcanon (delegateLoopHashMem_evm_first _ _ hcanon)
    hdelegate rd972

theorem ballotDelegateX_loopContinueFrom972 {σ A I} {g : Sat256}
    {sel w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hnotSender : delegateVoterDelegateWord σ I w ≠ delegateSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateHashMem (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, delegateVoterDelegateWord σ I w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd972⟩ := hreach
  exact ballotDelegateX_loopContinueCore hcanon (delegateLoopHashMem_evm_first _ _ hcanon)
    hnext hnotSender rd972

theorem ballotDelegateX_loopSenderRevertFrom972 {σ A I} {g : Sat256}
    {sel w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hcycle : delegateVoterDelegateWord σ I w = delegateSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateHashMem (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd972⟩ := hreach
  exact ballotDelegateX_loopSenderRevertCore hcanon (delegateLoopHashMem_evm_first _ _ hcanon)
    hnext hcycle rd972

theorem ballotDelegateBodyReverts_loopSender (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I) ≠ ⟨0⟩)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hnext : delegateCurrentVoterDelegateWordCurrent evm (delegateToWord I) ≠ ⟨0⟩)
    (hcycle : delegateCurrentVoterDelegateWordCurrent evm (delegateToWord I) =
      delegateSourceWord I) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) <|
        ExecBlock.consNormal (ExecStmt.requireTrue
          (evalExpr_delegate_sender_weight_zero_false evm I hweight)) <|
          ExecBlock.consNormal (ExecStmt.requireTrue
            (evalExpr_delegate_sender_not_voted_true evm I hvoted)) <|
            ExecBlock.consNormal (ExecStmt.requireTrue
              (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) <|
              ExecBlock.consRevert <| by
                simpa [delegateCurrentWithSenderStore, delegateCurrentStore,
                  delegateWithSenderStore, delegateStore, delegateCurrentToValue,
                  delegateToValue] using
                  ballotDelegateStele_loopRevertSenderCurrent evm I (delegateToWord I) hsrc
                    hnext hcycle

theorem ballotDelegateLoopSenderRevertEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hnext : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hcycle : delegateVoterDelegateWord σ I (delegateToWord I) = delegateSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := hvoted
  have hnextStele : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩ := hnext
  have hcycleStele :
      delegateVoterDelegateWord σ I (delegateToWord I) = delegateSourceWord I := hcycle
  have hnextCurrent :
      delegateCurrentVoterDelegateWordCurrent
          (initState σ (Sat256.ofUInt256 g) A I) (delegateToWord I) ≠
        ⟨0⟩ := by
    rw [delegateCurrentVoterDelegateWordCurrent_init]
    exact hnextStele
  have hcycleCurrent :
      delegateCurrentVoterDelegateWordCurrent
          (initState σ (Sat256.ofUInt256 g) A I) (delegateToWord I) =
        delegateSourceWord I := by
    rw [delegateCurrentVoterDelegateWordCurrent_init]
    exact hcycleStele
  have hbody := ballotDelegateBodyReverts_loopSender (fork := fork)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by simpa [delegateSenderWeightWord, delegateSenderSlot, initState] using! hweightStele)
    (by
      change UInt256.land (delegateSenderPackedWord σ I) ⟨255⟩ = ⟨0⟩
      rw [u256_land_comm (delegateSenderPackedWord σ I) ⟨255⟩]
      exact hvotedStele)
    hnotself
    hnextCurrent
    hcycleCurrent
  obtain ⟨_, _, rd972⟩ := ballotDelegateX_afterNotSelf
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    (sel := sel) hsz36 hsize hbig hcanon hweight hvoted hnotself hreach
  exact (ballotDelegateX_loopSenderRevertFrom972
      (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := delegateToWord I) hcanon hnext hcycle ⟨_, _, rd972⟩)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateBodyCoreLoopFrontier
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hcontinue :
      36 ≤ I.calldata.size →
      I.calldata.size < 2 ^ 255 + 4 →
      (delegateToWord I).toNat < EVM.addressModulus →
      delegateSenderWeightWord σ I ≠ ⟨0⟩ →
      delegateSenderVotedByte σ I = ⟨0⟩ →
      delegateToWord I ≠ delegateSourceWord I →
      delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩ →
      delegateVoterDelegateWord σ I (delegateToWord I) ≠ delegateSourceWord I →
      runtimeRefinementFor fork ballotConfig ballotContract
        σ g A I) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  refine ballotDelegateBodyCoreFrontier hcode hsize hwv hsel hreach ?_
  intro hsz36 hbig hcanon hweight hvoted hnotself hnext
  by_cases hcycle : delegateVoterDelegateWord σ I (delegateToWord I) = delegateSourceWord I
  · exact ballotDelegateLoopSenderRevertEquiv hcode hsize hwv hsel hsz36 hbig hcanon hweight
      hvoted hnotself hnext hcycle hreach
  · exact hcontinue hsz36 hbig hcanon hweight hvoted hnotself hnext hcycle

end Ballot
