import Reasoning.Solc
import Examples.Ballot.Common
import Reasoning.Memory
import Reasoning.SteleBody
import Reasoning.Storage

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Ballot

/-! ## `giveRightToVote(address)` -/

/-- The raw ABI word for `giveRightToVote`'s `voter` argument. -/
abbrev giveRightVoterWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

abbrev giveRightVoterValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (giveRightVoterWord I).toNat)

abbrev giveRightStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "voter" (giveRightVoterValue I)

abbrev giveRightSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def giveRightVoterSlot (I : ExecutionEnv) : UInt256 :=
  voterBase (.address (AccountAddress.ofNat (giveRightVoterWord I).toNat))

def giveRightVotedSlot (I : ExecutionEnv) : UInt256 :=
  giveRightVoterSlot I + ⟨1⟩

def giveRightChairWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def giveRightVotedPackedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (giveRightVotedSlot I) ⟨0⟩)

abbrev giveRightVotedByte (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land ⟨255⟩ (giveRightVotedPackedWord σ I)

def giveRightWeightWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (giveRightVoterSlot I) ⟨0⟩)

def giveRightPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (giveRightVoterSlot I) ⟨1⟩

theorem giveRightStore_voter (I : ExecutionEnv) :
    (giveRightStore I).get? "voter" = some (giveRightVoterValue I) := by
  simp [giveRightStore, giveRightVoterValue]

theorem giveRightSourceWord_toNat (I : ExecutionEnv) :
    (giveRightSourceWord I).toNat = I.source.val := by
  unfold giveRightSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem giveRightSourceWord_canonical (I : ExecutionEnv) :
    (giveRightSourceWord I).toNat < EVM.addressModulus := by
  rw [giveRightSourceWord_toNat]
  change I.source.val < AccountAddress.size
  exact I.source.isLt

theorem giveRightSource_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (giveRightSourceWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [giveRightSourceWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem giveRightMaskedAddress_eq_source_of_word_eq {w : UInt256} {I : ExecutionEnv}
    (h : UInt256.land w solcAddrMask = giveRightSourceWord I) :
    AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source := by
  rw [h, giveRightSource_ofNat]

theorem giveRightWord_eq_of_maskedAddress_eq_source {w : UInt256} {I : ExecutionEnv}
    (h : AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source) :
    UInt256.land w solcAddrMask = giveRightSourceWord I := by
  apply u256_inj
  have hcanon := solcAddrMask_result_canonical w
  have hval := congrArg Fin.val h
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat] at hval
  rw [giveRightSourceWord_toNat]
  rw [Nat.mod_eq_of_lt (by
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  exact hval


/-! ### ABI decode -/

theorem ballotDecode_giveRightToVote_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes I.calldata =
        some (giveRightStore I) := by
  show decodeCalldata ["voter"] [addr] I.calldata = _
  simpa [giveRightStore, giveRightVoterValue, giveRightVoterWord, calldataWord, addr]
    using! decodeCalldata_address_ok (cd := I.calldata) (x := "voter") hsz36 hbig hcanon

theorem ballotDecode_giveRightToVote_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["voter"] [addr] I.calldata = none
  simpa [addr] using
    decodeCalldata_address_none_short (cd := I.calldata) (x := "voter") hsz4 hshort

theorem ballotDecode_giveRightToVote_none_noncanon {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (giveRightVoterWord I).toNat < EVM.addressModulus) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["voter"] [addr] I.calldata = none
  simpa [giveRightVoterWord, calldataWord, addr] using
    decodeCalldata_address_none_noncanon (cd := I.calldata) (x := "voter") hsz36 hbig hnc

theorem ballotDecode_giveRightToVote_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["voter"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_huge (cd := I.calldata) (x := "voter") hbig

/-! ### Storage helpers -/


/-! ### Source-level body facts -/

def giveRightVoterEvaledRef (I : ExecutionEnv) (field : Ident) : EvaledStorageRef :=
  { base := "voters",
    steps := [.mindex (.address (AccountAddress.ofNat (giveRightVoterWord I).toNat)), .field field] }

theorem evalStorageRef_giveRight_voterField (evm : EVM.State) (I : ExecutionEnv)
    (field : Ident) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (voterF (.var "voter") field) = .ok (giveRightVoterEvaledRef I field) := by
  simp [evalStorageRef, evalStorageRefStep, voterF, giveRightVoterEvaledRef,
    giveRightStore, giveRightVoterValue, valueToKey?, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalExpr_giveRight_chair_true (evm : EVM.State) (I : ExecutionEnv)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask = UInt256.ofNat evm.executionEnv.source.val) :
    evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (.binary .eq sender (.storage chairpersonRef)) = .ok (.bool true) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
        (.storage chairpersonRef) =
          .ok (.address (AccountAddress.ofNat
            (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
              solcAddrMask).toNat)) := by
    erw [evalExpr_storage_scalar (hbackend := rfl)
      (er := ({ base := "chairperson", steps := [] } : EvaledStorageRef))
      (t := .address)
      (loc := { slot := ⟨0⟩, offset := 0, size := 20, hbound := by decide, type := .address })
      (hbase := by simp [giveRightStore, chairpersonRef])
      (her := by simp [evalStorageRef, evalStorageRefSteps, chairpersonRef, EvalResult.bind,
        bind, pure])
      (hty := by simp [storageTypeAt?, ballotContract, ballotStorageDecls, addrSt])
      (hloc := by rfl), storageLocLoad_address_offset0]
  have haddr : AccountAddress.ofNat
      (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
        solcAddrMask).toNat = evm.executionEnv.source := by
    have hto : (UInt256.ofNat evm.executionEnv.source.val).toNat =
        evm.executionEnv.source.val :=
      ulit_toNat' _ (lt_of_lt_of_le evm.executionEnv.source.isLt
        (show AccountAddress.size ≤ UInt256.size from by decide))
    rw [hchair]
    apply Fin.ext
    unfold AccountAddress.ofNat
    rw [hto, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt evm.executionEnv.source.isLt
  simp [evalExpr?, sender, envValue, EvalResult.bind, bind, pure, hstorage]
  rw [haddr]
  simp [evalBinaryOp?]

theorem evalExpr_giveRight_chair_false (evm : EVM.State) (I : ExecutionEnv)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask ≠ UInt256.ofNat evm.executionEnv.source.val) :
    evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (.binary .eq sender (.storage chairpersonRef)) = .ok (.bool false) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
        (.storage chairpersonRef) =
          .ok (.address (AccountAddress.ofNat
            (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
              solcAddrMask).toNat)) := by
    erw [evalExpr_storage_scalar (hbackend := rfl)
      (er := ({ base := "chairperson", steps := [] } : EvaledStorageRef))
      (t := .address)
      (loc := { slot := ⟨0⟩, offset := 0, size := 20, hbound := by decide, type := .address })
      (hbase := by simp [giveRightStore, chairpersonRef])
      (her := by simp [evalStorageRef, evalStorageRefSteps, chairpersonRef, EvalResult.bind,
        bind, pure])
      (hty := by simp [storageTypeAt?, ballotContract, ballotStorageDecls, addrSt])
      (hloc := by rfl), storageLocLoad_address_offset0]
  have haddr : AccountAddress.ofNat
      (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
        solcAddrMask).toNat ≠ evm.executionEnv.source := by
    intro h
    apply hchair
    apply u256_inj
    have hcanon := solcAddrMask_result_canonical
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
    have hval := congrArg Fin.val h
    unfold AccountAddress.ofNat at hval
    rw [Fin.val_ofNat] at hval
    rw [Nat.mod_eq_of_lt (by
      simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
    rw [hval]
    exact (ulit_toNat' _ (lt_of_lt_of_le evm.executionEnv.source.isLt
      (show AccountAddress.size ≤ UInt256.size from by decide))).symm
  simp [evalExpr?, sender, envValue, EvalResult.bind, bind, pure, hstorage]
  change EvalResult.ok
      (Value.bool ((Value.address evm.executionEnv.source ==
        Value.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
            solcAddrMask).toNat)))) =
    EvalResult.ok (Value.bool false)
  rw [show (Value.address evm.executionEnv.source ==
        Value.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
            solcAddrMask).toNat)) = false from by
      rw [beq_eq_false_iff_ne]
      intro hval
      apply haddr
      injection hval with haddr'
      exact haddr'.symm]

theorem evalExpr_giveRight_notVoted_true (evm : EVM.State) (I : ExecutionEnv)
    (hvoted : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (giveRightVotedSlot I)) ⟨255⟩ = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (.unary .not (.storage (voterF (.var "voter") "voted"))) = .ok (.bool true) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
        (.storage (voterF (.var "voter") "voted")) = .ok (.bool false) := by
    rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
      (hbase := by simp [giveRightStore, voterF])
      (her := evalStorageRef_giveRight_voterField evm I "voted")
      (hty := by simp [storageTypeAt?, giveRightVoterEvaledRef, ballotContract,
        ballotStorageDecls, voterStructTy, boolSt, storageTypeStep?])
      (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := giveRightVotedSlot I, offset := 0, size := 1, hbound := _, type := .bool }) =
      EvalResult.ok (Value.bool false)
    erw [storageLocLoad_bool_offset0_false' evm (giveRightVotedSlot I) hvoted]
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, hstorage, evalUnaryOp?]

theorem evalExpr_giveRight_notVoted_false (evm : EVM.State) (I : ExecutionEnv)
    (hvoted : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (giveRightVotedSlot I)) ⟨255⟩ ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (.unary .not (.storage (voterF (.var "voter") "voted"))) = .ok (.bool false) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
        (.storage (voterF (.var "voter") "voted")) = .ok (.bool true) := by
    rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool)
      (hbase := by simp [giveRightStore, voterF])
      (her := evalStorageRef_giveRight_voterField evm I "voted")
      (hty := by simp [storageTypeAt?, giveRightVoterEvaledRef, ballotContract,
        ballotStorageDecls, voterStructTy, boolSt, storageTypeStep?])
      (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := giveRightVotedSlot I, offset := 0, size := 1, hbound := _, type := .bool }) =
      EvalResult.ok (Value.bool true)
    erw [storageLocLoad_bool_offset0_true' evm (giveRightVotedSlot I) hvoted]
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, hstorage, evalUnaryOp?]

theorem evalExpr_giveRight_weight_zero_true (evm : EVM.State) (I : ExecutionEnv)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I) = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (.binary .eq (.storage (voterF (.var "voter") "weight")) (.intLit 0)) =
        .ok (.bool true) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
        (.storage (voterF (.var "voter") "weight")) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I)).toNat)) := by
    erw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
      (hbase := by simp [giveRightStore, voterF])
      (her := evalStorageRef_giveRight_voterField evm I "weight")
      (hty := by simp [storageTypeAt?, giveRightVoterEvaledRef, ballotContract,
        ballotStorageDecls, voterStructTy, uint256St, storageTypeStep?])
      (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm (uint256Loc (giveRightVoterSlot I))) = _
    rw [storageLocLoad_uint256]
  simp [EvalResult.bind, bind, pure, hstorage, evalExpr?, evalBinaryOp?, hweight]

theorem evalExpr_giveRight_weight_zero_false (evm : EVM.State) (I : ExecutionEnv)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I) ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      (.binary .eq (.storage (voterF (.var "voter") "weight")) (.intLit 0)) =
        .ok (.bool false) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
        (.storage (voterF (.var "voter") "weight")) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I)).toNat)) := by
    erw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
      (hbase := by simp [giveRightStore, voterF])
      (her := evalStorageRef_giveRight_voterField evm I "weight")
      (hty := by simp [storageTypeAt?, giveRightVoterEvaledRef, ballotContract,
        ballotStorageDecls, voterStructTy, uint256St, storageTypeStep?])
      (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm (uint256Loc (giveRightVoterSlot I))) = _
    rw [storageLocLoad_uint256]
  have hnat : (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I)).toNat ≠
      0 := by
    intro hz
    apply hweight
    apply u256_inj
    exact hz
  simp [EvalResult.bind, bind, pure, hstorage, evalExpr?, evalBinaryOp?, hnat]

theorem giveRightAssign (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := giveRightStore I } evm
      .storage (voterF (.var "voter") "weight") (.int 1) =
        .ok ({ contract := ballotContract, locals := giveRightStore I },
          giveRightPostState evm I) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (ty := .elem (.int uint256Int))
      (hbase := by simp [giveRightStore, voterF])
      (her := evalStorageRef_giveRight_voterField evm I "weight")
      (hty := by simp [storageTypeAt?, giveRightVoterEvaledRef, ballotContract, ballotStorageDecls,
        voterStructTy, uint256St, storageTypeStep?])
      (hloc := by rfl)
  change storageLocStore evm (wordLoc (giveRightVoterSlot I))
      (.int (Int.ofNat (⟨1⟩ : UInt256).toNat)) = some (giveRightPostState evm I)
  erw [storageLocStore_uint256]
  simp [giveRightPostState]

theorem ballotGiveRightToVoteBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask = UInt256.ofNat evm.executionEnv.source.val)
    (hvoted : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (giveRightVotedSlot I)) ⟨255⟩ = ⟨0⟩)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I) = ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (giveRightStore I)
      giveRightToVoteTransition.body
      (.returned { contract := ballotContract, locals := giveRightStore I }
        (giveRightPostState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue
    (evalExpr_giveRight_chair_true evm I hchair)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue
    (evalExpr_giveRight_notVoted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue
    (evalExpr_giveRight_weight_zero_true evm I hweight)) ?_
  exact ExecBlock.consNormal (ExecStmt.assign
    (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
    (by simp [evalExpr?, pure]) (giveRightAssign evm I))
    ExecBlock.nil

/-- Static mode: the body halts at the weight write. -/
theorem ballotGiveRightToVoteBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask = UInt256.ofNat evm.executionEnv.source.val)
    (hvoted : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (giveRightVotedSlot I)) ⟨255⟩ = ⟨0⟩)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I) = ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork ballotConfig ballotContract evm (giveRightStore I)
      giveRightToVoteTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue
    (evalExpr_giveRight_chair_true evm I hchair)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue
    (evalExpr_giveRight_notVoted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue
    (evalExpr_giveRight_weight_zero_true evm I hweight)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (giveRightAssign evm I) hperm)

theorem ballotGiveRightToVoteBodyReverts_chair (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask ≠ UInt256.ofNat evm.executionEnv.source.val) :
    ExecTransitionBody fork ballotConfig ballotContract evm (giveRightStore I)
      giveRightToVoteTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consRevert (ExecStmt.requireFalse
        (evalExpr_giveRight_chair_false evm I hchair))

theorem ballotGiveRightToVoteBodyReverts_voted (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask = UInt256.ofNat evm.executionEnv.source.val)
    (hvoted : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (giveRightVotedSlot I)) ⟨255⟩ ≠ ⟨0⟩) :
    ExecTransitionBody fork ballotConfig ballotContract evm (giveRightStore I)
      giveRightToVoteTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.requireTrue
        (evalExpr_giveRight_chair_true evm I hchair)) <|
        ExecBlock.consRevert (ExecStmt.requireFalse
          (evalExpr_giveRight_notVoted_false evm I hvoted))

theorem ballotGiveRightToVoteBodyReverts_weight (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hchair : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
      solcAddrMask = UInt256.ofNat evm.executionEnv.source.val)
    (hvoted : UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (giveRightVotedSlot I)) ⟨255⟩ = ⟨0⟩)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (giveRightVoterSlot I) ≠ ⟨0⟩) :
    ExecTransitionBody fork ballotConfig ballotContract evm (giveRightStore I)
      giveRightToVoteTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.requireTrue
        (evalExpr_giveRight_chair_true evm I hchair)) <|
        ExecBlock.consNormal (ExecStmt.requireTrue
          (evalExpr_giveRight_notVoted_true evm I hvoted)) <|
          ExecBlock.consRevert (ExecStmt.requireFalse
            (evalExpr_giveRight_weight_zero_false evm I hweight))

/-! ### Memory helpers for mapping slots and revert tails -/

def giveRightKeyMem (voter : UInt256) : ByteArray :=
  (UInt256.toByteArray voter).write 0 solcFreePtrMem 0 32

def giveRightHashMem (voter : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (giveRightKeyMem voter) 32 32

theorem giveRightKeyMem_size (voter : UInt256) : (giveRightKeyMem voter).size = 96 := by
  unfold giveRightKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem giveRightHashMem_size (voter : UInt256) : (giveRightHashMem voter).size = 96 := by
  unfold giveRightHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [giveRightKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, giveRightKeyMem_size, toByteArray_size]
  omega

theorem giveRightKeyMem_read0 (voter : UInt256) :
    (giveRightKeyMem voter).readWithPadding 0 32 = UInt256.toByteArray voter := by
  unfold giveRightKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray voter).extract 0 32 = UInt256.toByteArray voter from by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray voter).size ≤ 32
        rw [toByteArray_size])]

theorem giveRightHashMem_read0 (voter : UInt256) :
    (giveRightHashMem voter).readWithPadding 0 32 = UInt256.toByteArray voter := by
  unfold giveRightHashMem
  rw [write32_read_below _ _ 32 0 (by rw [toByteArray_size])
      (by rw [giveRightKeyMem_size]; omega) (by omega),
    giveRightKeyMem_read0]

theorem giveRightHashMem_writeKey (voter : UInt256) :
    (UInt256.toByteArray voter).write 0 (giveRightHashMem voter) 0 32 =
      giveRightHashMem voter := by
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by rw [giveRightHashMem_size]; omega)]
  have hempty : (giveRightHashMem voter).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have hvoterFull : (UInt256.toByteArray voter).extract 0 32 = UInt256.toByteArray voter := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray voter).size ≤ 32
      rw [toByteArray_size])
  have hbaseFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have htail :
      (giveRightHashMem voter).extract 32 (giveRightHashMem voter).size =
        UInt256.toByteArray (⟨1⟩ : UInt256) ++
          (giveRightKeyMem voter).extract 64 (giveRightKeyMem voter).size := by
    unfold giveRightHashMem
    rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [giveRightKeyMem_size]; omega)]
    rw [hbaseFull]
    rw [ByteArray.append_assoc]
    rw [extract_append_right_window ((giveRightKeyMem voter).extract 0 32)
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size) 32
      ((giveRightKeyMem voter).extract 0 32 ++
        (UInt256.toByteArray (⟨1⟩ : UInt256) ++
          (giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size)).size
      (by rw [ByteArray.size_extract, giveRightKeyMem_size]; omega)]
    rw [show 32 + 32 = 64 from rfl]
    have hprefixSize : ((giveRightKeyMem voter).extract 0 32).size = 32 := by
      rw [ByteArray.size_extract, giveRightKeyMem_size]
      omega
    simpa [hprefixSize, ByteArray.size_append] using byteArray_extract_self
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (giveRightKeyMem voter).extract 64 (giveRightKeyMem voter).size)
  have hkey0 :
      (giveRightKeyMem voter).extract 0 32 = UInt256.toByteArray voter := by
    have hread := giveRightKeyMem_read0 voter
    rw [readWithPadding_eq_extract _ 0 (by rw [giveRightKeyMem_size]; omega)] at hread
    exact hread
  rw [hempty, ByteArray.empty_append, hvoterFull, htail]
  unfold giveRightHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [giveRightKeyMem_size]; omega)]
  rw [hkey0]
  rw [hbaseFull]
  rw [show 32 + 32 = 64 from rfl]
  rw [ByteArray.append_assoc]

theorem giveRightHashMem_writeBase (voter : UInt256) :
    (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (giveRightHashMem voter) 32 32 =
      giveRightHashMem voter := by
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [giveRightHashMem_size]; omega)]
  have hhead :
      (giveRightHashMem voter).extract 0 32 = UInt256.toByteArray voter := by
    have hread := giveRightHashMem_read0 voter
    rw [readWithPadding_eq_extract _ 0 (by rw [giveRightHashMem_size]; omega)] at hread
    exact hread
  have hbaseFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have htail :
      (giveRightHashMem voter).extract (32 + 32) (giveRightHashMem voter).size =
        (giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size := by
    unfold giveRightHashMem
    rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [giveRightKeyMem_size]; omega)]
    rw [hbaseFull]
    rw [extract_append_right_window
      ((giveRightKeyMem voter).extract 0 32 ++
        UInt256.toByteArray (⟨1⟩ : UInt256))
      ((giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size)
      (32 + 32)
      ((giveRightKeyMem voter).extract 0 32 ++
        UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size).size
      (by
        rw [ByteArray.size_append, ByteArray.size_extract,
          giveRightKeyMem_size, toByteArray_size]
        norm_num)]
    have hprefixSize :
        ((giveRightKeyMem voter).extract 0 32 ++
          UInt256.toByteArray (⟨1⟩ : UInt256)).size = 64 := by
      rw [ByteArray.size_append, ByteArray.size_extract, giveRightKeyMem_size,
        toByteArray_size]
      norm_num
    simpa [hprefixSize, ByteArray.size_append] using byteArray_extract_self
      ((giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size)
  rw [hhead, hbaseFull, htail]
  unfold giveRightHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [giveRightKeyMem_size]; omega)]
  have hkey0 :
      (giveRightKeyMem voter).extract 0 32 = UInt256.toByteArray voter := by
    have hread := giveRightKeyMem_read0 voter
    rw [readWithPadding_eq_extract _ 0 (by rw [giveRightKeyMem_size]; omega)] at hread
    exact hread
  rw [hkey0, hbaseFull]

theorem giveRightHashMem_read0_64 (voter : UInt256) :
    (giveRightHashMem voter).readWithPadding 0 64 =
      UInt256.toByteArray voter ++ UInt256.toByteArray (⟨1⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [giveRightHashMem_size]; omega)]
  unfold giveRightHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [giveRightKeyMem_size]; omega)]
  have hvoterFull :
      (UInt256.toByteArray voter).extract 0 32 = UInt256.toByteArray voter := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray voter).size ≤ 32
      rw [toByteArray_size])
  have hbaseFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have hkey0 :
      (giveRightKeyMem voter).extract 0 32 = UInt256.toByteArray voter := by
    have hread := giveRightKeyMem_read0 voter
    rw [readWithPadding_eq_extract _ 0 (by rw [giveRightKeyMem_size]; omega)] at hread
    exact hread
  rw [hbaseFull]
  rw [ByteArray.append_assoc]
  rw [extract_append_span ((giveRightKeyMem voter).extract 0 32)
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (giveRightKeyMem voter).extract (32 + 32) (giveRightKeyMem voter).size) 0 64
      (by omega) (by rw [ByteArray.size_extract, giveRightKeyMem_size]; omega)]
  rw [show ((giveRightKeyMem voter).extract 0 32).size = 32 from by
      rw [ByteArray.size_extract, giveRightKeyMem_size]; omega]
  rw [show 64 - 32 = 32 from rfl]
  rw [hkey0, hvoterFull]
  rw [extract_append_left _ _ 0 32 (by rw [toByteArray_size])]
  rw [hbaseFull]

theorem giveRightVoterKeccakSlot (I : ExecutionEnv)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((giveRightHashMem (giveRightVoterWord I)).readWithPadding 0 64)))
      = giveRightVoterSlot I := by
  rw [giveRightHashMem_read0_64]
  unfold giveRightVoterSlot voterBase mapSlot
  rw [keyValueToWord_address_of_canonical _ hcanon]
  exact mappingSlot_single (giveRightVoterWord I) ⟨1⟩

end Ballot

namespace Ballot

/-! ### EVM traces -/

open ballotBlocks in
theorem ballotGiveRightToVoteX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1770⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨300⟩, ⟨156⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd286⟩ := hreach
  exact ⟨_, _, ballot_block_286 (by rd_stack) rd286⟩

open ballotBlocks in
theorem ballotGiveRightToVoteX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1425⟩
      [giveRightVoterWord I, ⟨156⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1770⟩ := ballotGiveRightToVoteX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  obtain ⟨_, _, rd300⟩ := RD.ballotDecodeAddrOk1770
    (R := [⟨156⟩, sel]) rd1770 hslt hcanon (by jump_dest) (by norm_num)
  exact ⟨_, _, ballot_block_300 (by rd_stack) rd300⟩

theorem ballotGiveRightToVoteX_decodeRevert_short {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
  obtain ⟨_, _, rd1770⟩ := ballotGiveRightToVoteX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddrLenRevert1770 (R := [⟨156⟩, sel]) rd1770 hslt (by norm_num)

theorem ballotGiveRightToVoteX_decodeRevert_huge {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  obtain ⟨_, _, rd1770⟩ := ballotGiveRightToVoteX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddrLenRevert1770 (R := [⟨156⟩, sel]) rd1770 hslt (by norm_num)

theorem ballotGiveRightToVoteX_decodeRevert_noncanon {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (giveRightVoterWord I) (UInt256.land (giveRightVoterWord I) solcAddrMask) =
      ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1770⟩ := ballotGiveRightToVoteX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddrNoncanonRevert1770
    (R := [⟨156⟩, sel]) rd1770 hslt hnc (by norm_num)

/-- `land voter mask` of a canonical voter is the voter itself. -/
theorem giveRightMasked {I : ExecutionEnv}
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    UInt256.land (giveRightVoterWord I) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
      (UInt256.ofNat 160)) (UInt256.ofNat 1)) = giveRightVoterWord I := by
  rw [ballot_addrMask]; exact solcAddrMask_clean hcanon

theorem giveRightMaskedL {I : ExecutionEnv}
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1)) (giveRightVoterWord I) = giveRightVoterWord I := by
  rw [ballot_addrMask]; exact solcAddrMask_clean_left hcanon

theorem giveRightHashMem_keccak {I : ExecutionEnv}
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (giveRightHashMem (giveRightVoterWord I)) =
      giveRightVoterSlot I :=
  giveRightVoterKeccakSlot I hcanon

theorem ballotGiveRightChairEq {σ I}
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I) :
    UInt256.eq (UInt256.ofNat I.source.val)
      (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) (giveRightChairWord σ I)) = ⟨1⟩ := by
  rw [ballot_addrMask]
  change UInt256.eq (giveRightSourceWord I)
    (UInt256.land solcAddrMask (giveRightChairWord σ I)) = ⟨1⟩
  rw [u256_land_comm solcAddrMask (giveRightChairWord σ I), hchair]
  exact uInt256_eq_self (giveRightSourceWord I)

open ballotBlocks in
theorem ballotGiveRightToVoteX_afterChair {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1531⟩
      [giveRightVoterWord I, ⟨156⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1425⟩ := ballotGiveRightToVoteX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hreach
  exact ballot_block_1425_taken (by rd_stack)
    (by erw [ballotGiveRightChairEq hchair]; decide) rd1425

open ballotBlocks in
theorem ballotGiveRightToVoteX_chairRevert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask ≠ giveRightSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1425⟩ := ballotGiveRightToVoteX_decoded
    (σ := σ) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hreach
  have heq : UInt256.eq (UInt256.ofNat I.source.val)
      (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) (giveRightChairWord σ I)) = ⟨0⟩ := by
    rw [ballot_addrMask]
    change UInt256.eq (giveRightSourceWord I)
      (UInt256.land solcAddrMask (giveRightChairWord σ I)) = ⟨0⟩
    apply u256_eq_of_ne
    intro h
    apply hchair
    rw [u256_land_comm (giveRightChairWord σ I) solcAddrMask]
    exact h.symm
  obtain ⟨_, _, r1⟩ := ballot_block_1425_fallthrough (by rd_stack) heq rd1425
  exact ballot_block_507 (by rd_stack) (ballot_block_1443 (by rd_stack) r1)

/-- The voter-slot hashing memory of the `voters[voter]` lookups, over the scratch memory `m`. -/
theorem giveRightHashMem_eq {I : ExecutionEnv}
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (giveRightVoterWord I) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
        (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 solcFreePtrMem
        (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32 =
      giveRightHashMem (giveRightVoterWord I) := by
  rw [giveRightMasked hcanon]; rfl

theorem giveRightHashMem_rehash {I : ExecutionEnv}
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (giveRightVoterWord I) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
        (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0
        (giveRightHashMem (giveRightVoterWord I)) (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 32).toNat 32 =
      giveRightHashMem (giveRightVoterWord I) := by
  rw [giveRightMasked hcanon]
  exact (congrArg (fun m => (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 m 32 32)
    (giveRightHashMem_writeKey _)).trans (giveRightHashMem_writeBase _)

theorem giveRightHashMem_rehashL {I : ExecutionEnv}
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) (giveRightVoterWord I)).toByteArray.write 0
        (giveRightHashMem (giveRightVoterWord I)) (⟨0⟩ : UInt256).toNat 32)
        (UInt256.ofNat 32).toNat 32 =
      giveRightHashMem (giveRightVoterWord I) := by
  rw [giveRightMaskedL hcanon]
  exact (congrArg (fun m => (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 m 32 32)
    (giveRightHashMem_writeKey _)).trans (giveRightHashMem_writeBase _)

open ballotBlocks in
theorem ballotGiveRightToVoteX_afterNotVoted {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I)
    (hvoted : giveRightVotedByte σ I = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1639⟩
      [giveRightVoterWord I, ⟨156⟩, sel]
      (giveRightHashMem (giveRightVoterWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1531⟩ := ballotGiveRightToVoteX_afterChair
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hchair hreach
  obtain ⟨_, _, r1⟩ := ballot_block_1531_taken (by rd_stack)
    (by
      rw [giveRightHashMem_eq hcanon, giveRightHashMem_keccak hcanon]
      change UInt256.isZero (giveRightVotedByte σ I) ≠ _
      rw [hvoted]; decide) rd1531
  simp only [rd_block, giveRightHashMem_eq hcanon] at r1
  exact ⟨_, _, r1.ballotCast rfl rfl (by decide) rfl⟩

open ballotBlocks in
theorem ballotGiveRightToVoteX_votedRevert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I)
    (hvoted : giveRightVotedByte σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1531⟩ := ballotGiveRightToVoteX_afterChair
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hchair hreach
  obtain ⟨_, _, r1⟩ := ballot_block_1531_fallthrough (by rd_stack)
    (by
      rw [giveRightHashMem_eq hcanon, giveRightHashMem_keccak hcanon]
      change UInt256.isZero (giveRightVotedByte σ I) = _
      exact isZero_eq_zero_of_ne hvoted) rd1531
  exact ballot_block_507 (by rd_stack) (ballot_block_1568 (by rd_stack) r1)

open ballotBlocks in
theorem ballotGiveRightToVoteX_success {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I)
    (hvoted : giveRightVotedByte σ I = ⟨0⟩)
    (hweight : giveRightWeightWord σ I = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork ballotBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ (giveRightVoterSlot I) ⟨1⟩) ByteArray.empty)
    ∨ (I.perm = false ∧ RDstatic fork ballotBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd1639⟩ := ballotGiveRightToVoteX_afterNotVoted
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hchair hvoted hreach
  obtain ⟨_, _, r1⟩ := ballot_block_1639_taken (by rd_stack)
    (by
      rw [giveRightHashMem_rehash hcanon, giveRightHashMem_keccak hcanon]
      change UInt256.isZero (giveRightWeightWord σ I) ≠ _
      rw [hweight]; decide) rd1639
  simp only [rd_block, giveRightHashMem_rehash hcanon] at r1
  by_cases hp : I.perm = true
  · obtain ⟨_, _, r2⟩ := ballot_block_1672 (by rd_stack) hp (by jump_dest) r1
    simp only [rd_block, giveRightHashMem_rehashL hcanon, giveRightHashMem_keccak hcanon] at r2
    exact Or.inl ⟨hp, ballot_block_156 (by rd_stack) r2⟩
  · have hpf : I.perm = false := by simpa using hp
    have r2 := ballot_seg_1672_1698 (by rd_stack) r1
    simp only [rd_block] at r2
    exact Or.inr ⟨hpf, r2.sstoreStatic hpf
      ((Examples.Ballot.Bytecode.decodes_code (t := 1672) rfl).drop 20 1698 rfl).head
      (by rd_stack)⟩

open ballotBlocks in
theorem ballotGiveRightToVoteX_weightRevert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus)
    (hchair : UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I)
    (hvoted : giveRightVotedByte σ I = ⟨0⟩)
    (hweight : giveRightWeightWord σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1639⟩ := ballotGiveRightToVoteX_afterNotVoted
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hchair hvoted hreach
  obtain ⟨_, _, r1⟩ := ballot_block_1639_fallthrough (by rd_stack)
    (by
      rw [giveRightHashMem_rehash hcanon, giveRightHashMem_keccak hcanon]
      change UInt256.isZero (giveRightWeightWord σ I) = _
      exact isZero_eq_zero_of_ne hweight) rd1639
  exact ballot_block_1669 (by rd_stack) r1

/-! ### Dispatch/decode glue -/

theorem ballotGiveRightToVoteSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x9e, 0x7b, 0x8d, 0x61]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x9e, 0x7b, 0x8d, 0x61]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ballotDispatch_giveRightToVote {cd : ByteArray}
    (hsel : ((⟨#[0x9e, 0x7b, 0x8d, 0x61]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some giveRightToVoteTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x9e, 0x7b, 0x8d, 0x61]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [voteTransition, proposalsGetter, chairpersonGetter, delegateTransition,
      winningProposalTransition])
    (post := [votersGetter, winnerNameTransition])
    rfl rfl ?_ (by rw [selectorOf, ballotGiveRightToVoteSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, ballotVoteSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotProposalsSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotChairpersonSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotDelegateSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotWinningProposalSelectorBytes, hcd]; decide

theorem ballotGiveRightToVoteBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x9e, 0x7b, 0x8d, 0x61]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨286⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hsz4 := ballotGiveRightToVoteSelector_size hsel
  have hd := ballotDispatch_giveRightToVote (cd := I.calldata) hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (giveRightVoterWord I).toNat < EVM.addressModulus
      · have hdec := ballotDecode_giveRightToVote_ok (I := I) hsz36 hbig hcanon
        by_cases hchair :
            UInt256.land (giveRightChairWord σ I) solcAddrMask = giveRightSourceWord I
        · by_cases hvoted : giveRightVotedByte σ I = ⟨0⟩
          · by_cases hweight : giveRightWeightWord σ I = ⟨0⟩
            · by_cases hperm : I.perm = true
              · have hbody := ballotGiveRightToVoteBodyReturns (fork := fork) (hperm := by assumption)
                  (initState σ (Sat256.ofUInt256 g) A I) I
                  (by simp only [initState]; exact hwv)
                  (by
                    simpa [giveRightChairWord, giveRightSourceWord, initState] using! hchair)
                  (by
                    simpa [giveRightVotedByte, giveRightVotedPackedWord, giveRightVotedSlot,
                      giveRightVoterSlot, u256_land_comm, initState] using! hvoted)
                  (by
                    simpa [giveRightWeightWord, giveRightVoterSlot, initState] using! hweight)
                exact (permSplit_true hperm (ballotGiveRightToVoteX_success
                    (g := Sat256.ofUInt256 g) hsz36 hsize hbig hcanon hchair hvoted hweight
                    hreach))
                  |>.reEquivExecutionGen hcode hd hdec hbody
                  (by
                    simp [giveRightPostState, giveRightVoterSlot, initState,
                      storageStore_accountMap])
                  (returnEquiv.fallthrough rfl rfl (by
                    simp [giveRightToVoteTransition, encodeReturnValues?, encodeABIValues?,
                      encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
              · have hpf : I.perm = false := by simpa using hperm
                have hbody := ballotGiveRightToVoteBodyStatic (fork := fork)
                  (initState σ (Sat256.ofUInt256 g) A I) I
                  (by simp only [initState]; exact hwv)
                  (by
                    simpa [giveRightChairWord, giveRightSourceWord, initState] using! hchair)
                  (by
                    simpa [giveRightVotedByte, giveRightVotedPackedWord, giveRightVotedSlot,
                      giveRightVoterSlot, u256_land_comm, initState] using! hvoted)
                  (by
                    simpa [giveRightWeightWord, giveRightVoterSlot, initState] using! hweight)
                  (by simp only [initState]; exact hpf)
                exact (permSplit_false hpf (ballotGiveRightToVoteX_success
                    (g := Sat256.ofUInt256 g) hsz36 hsize hbig hcanon hchair hvoted hweight
                    hreach))
                  |>.reEquivStaticHalt hcode hd hdec hbody
            · have hbody := ballotGiveRightToVoteBodyReverts_weight (fork := fork)
                (initState σ (Sat256.ofUInt256 g) A I) I
                (by simp only [initState]; exact hwv)
                (by
                  simpa [giveRightChairWord, giveRightSourceWord, initState] using! hchair)
                (by
                  simpa [giveRightVotedByte, giveRightVotedPackedWord, giveRightVotedSlot,
                    giveRightVoterSlot, u256_land_comm, initState] using! hvoted)
                (by
                  simpa [giveRightWeightWord, giveRightVoterSlot, initState] using! hweight)
              exact (ballotGiveRightToVoteX_weightRevert (g := Sat256.ofUInt256 g)
                  hsz36 hsize hbig hcanon hchair hvoted hweight hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hbody := ballotGiveRightToVoteBodyReverts_voted (fork := fork)
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
              (by
                simpa [giveRightChairWord, giveRightSourceWord, initState] using! hchair)
              (by
                simpa [giveRightVotedByte, giveRightVotedPackedWord, giveRightVotedSlot,
                  giveRightVoterSlot, u256_land_comm, initState] using! hvoted)
            exact (ballotGiveRightToVoteX_votedRevert (g := Sat256.ofUInt256 g)
                hsz36 hsize hbig hcanon hchair hvoted hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hbody := ballotGiveRightToVoteBodyReverts_chair (fork := fork)
            (initState σ (Sat256.ofUInt256 g) A I) I
            (by simp only [initState]; exact hwv)
            (by
              simpa [giveRightChairWord, giveRightSourceWord, initState] using! hchair)
          exact (ballotGiveRightToVoteX_chairRevert (g := Sat256.ofUInt256 g)
              hsz36 hsize hbig hcanon hchair hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := ballotDecode_giveRightToVote_none_noncanon (I := I) hsz36 hbig hcanon
        have hnc : UInt256.eq (giveRightVoterWord I)
            (UInt256.land (giveRightVoterWord I) solcAddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanon (solcAddrCanonical_of_clean he))
        exact (ballotGiveRightToVoteX_decodeRevert_noncanon (g := Sat256.ofUInt256 g)
            hsz36 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := ballotDecode_giveRightToVote_none_huge (I := I) hbigge
      exact (ballotGiveRightToVoteX_decodeRevert_huge (g := Sat256.ofUInt256 g)
          hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec := ballotDecode_giveRightToVote_none_short (I := I) hsz4 hshort
    exact (ballotGiveRightToVoteX_decodeRevert_short (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end Ballot
