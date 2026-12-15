import Reasoning.WordArithmetic
import Examples.Ballot.Common
import Examples.Ballot.Vote
import Reasoning.Memory
import Reasoning.SteleBody
import Reasoning.Storage

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Ballot

/-! ## `delegate(address)` -/

/-- The raw ABI word for `delegate`'s `to` argument. -/
abbrev delegateToWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

abbrev delegateToValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (delegateToWord I).toNat)

abbrev delegateStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "to" (delegateToValue I)

abbrev delegateSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def delegateSenderRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "voters", steps := [.mindex (.address I.source)] }

def delegateSenderFieldRef (I : ExecutionEnv) (field : Ident) : EvaledStorageRef :=
  { base := "voters", steps := [.mindex (.address I.source), .field field] }

def delegateSenderSlot (I : ExecutionEnv) : UInt256 :=
  voterBase (.address I.source)

def delegateSenderPackedSlot (I : ExecutionEnv) : UInt256 :=
  delegateSenderSlot I + ⟨1⟩

def delegateSenderWeightWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (delegateSenderSlot I) ⟨0⟩)

def delegateSenderPackedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD (delegateSenderPackedSlot I) ⟨0⟩)

abbrev delegateSenderVotedByte (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land ⟨255⟩ (delegateSenderPackedWord σ I)

def delegateVoterSlot (w : UInt256) : UInt256 :=
  voterBase (.address (AccountAddress.ofNat w.toNat))

def delegateVoterPackedSlot (w : UInt256) : UInt256 :=
  delegateVoterSlot w + ⟨1⟩

def delegateVoterVoteSlot (w : UInt256) : UInt256 :=
  delegateVoterSlot w + ⟨2⟩

def delegateVoterWeightWord (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (delegateVoterSlot w) ⟨0⟩)

def delegateVoterPackedWord (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD (delegateVoterPackedSlot w) ⟨0⟩)

def delegateVoterVoteWord (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD (delegateVoterVoteSlot w) ⟨0⟩)

abbrev delegateVoterVotedByte (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  UInt256.land ⟨255⟩ (delegateVoterPackedWord σ I w)

abbrev delegateVoterDelegateWord (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  UInt256.land (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩) solcAddrMask

def delegateSenderPackedStoreWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor ⟨1⟩
    (UInt256.lor
      (UInt256.mul (UInt256.land (delegateToWord I) solcAddrMask) ⟨256⟩)
      (UInt256.land
        (UInt256.lnot
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨168⟩) ⟨1⟩))
        (delegateSenderPackedWord σ I)))

def delegateAfterSenderMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (delegateSenderPackedSlot I)
    (delegateSenderPackedStoreWord σ I)

def delegateUpdatedVoterWeight (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.add (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I))
    (delegateSenderWeightWord (delegateAfterSenderMap σ I) I)

def delegateFalseSuccessMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (delegateAfterSenderMap σ I) (delegateVoterSlot (delegateToWord I))
    (delegateUpdatedVoterWeight σ I)

def delegateProposalsLengthWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  (delegateAfterSenderMap σ I).get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD ⟨2⟩ ⟨0⟩)

def delegateProposalCountSlot (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  (⟨1⟩ : UInt256) +
    (UInt256.mul ⟨2⟩
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)) +
      proposalsDataBase)

def delegateProposalCountWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  (delegateAfterSenderMap σ I).get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD (delegateProposalCountSlot σ I) ⟨0⟩)

def delegateUpdatedProposalCount (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.add (delegateProposalCountWord σ I)
    (delegateSenderWeightWord (delegateAfterSenderMap σ I) I)

def delegateTrueSuccessMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (delegateAfterSenderMap σ I) (delegateProposalCountSlot σ I)
    (delegateUpdatedProposalCount σ I)

abbrev delegateWithSenderStore (I : ExecutionEnv) : Store :=
  (delegateStore I).insert "sender" (.storageRef (delegateSenderRef I) voterStructTy)

def delegateVoterRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "voters",
    steps := [.mindex (.address (AccountAddress.ofNat (delegateToWord I).toNat))] }

def delegateVoterFieldRef (I : ExecutionEnv) (field : Ident) : EvaledStorageRef :=
  { base := "voters",
    steps := [.mindex (.address (AccountAddress.ofNat (delegateToWord I).toNat)), .field field] }

abbrev delegateWithDelegateStore (I : ExecutionEnv) : Store :=
  (delegateWithSenderStore I).insert "delegate_" (.storageRef (delegateVoterRef I) voterStructTy)

def delegateSenderPackedCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I)

def delegateSenderVotedByteCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (delegateSenderPackedCurrent evm I) ⟨255⟩

def delegateSenderWeightCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)

def delegateSenderVotedStoreCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor (UInt256.land (delegateSenderPackedCurrent evm I) (UInt256.lnot ⟨255⟩)) ⟨1⟩

def delegateAfterVotedState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I)
    (delegateSenderVotedStoreCurrent evm I)

def delegateSenderPackedStoreCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor ⟨1⟩
    (UInt256.lor
      (UInt256.mul (UInt256.land (delegateToWord I) solcAddrMask) ⟨256⟩)
      (UInt256.land
        (UInt256.lnot
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨168⟩) ⟨1⟩))
        (delegateSenderPackedCurrent evm I)))

def delegateAfterSenderState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (delegateAfterVotedState evm I) evm.executionEnv.codeOwner
    (delegateSenderPackedSlot I)
    (delegateSenderPackedStoreCurrent evm I)

@[simp] theorem delegateAfterVotedState_executionEnv (evm : EVM.State) (I : ExecutionEnv) :
    (delegateAfterVotedState evm I).executionEnv = evm.executionEnv := by
  simp [delegateAfterVotedState]

@[simp] theorem delegateAfterSenderState_executionEnv (evm : EVM.State) (I : ExecutionEnv) :
    (delegateAfterSenderState evm I).executionEnv = evm.executionEnv := by
  simp [delegateAfterSenderState]

def delegateVoterWeightCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateVoterSlot (delegateToWord I))

def delegateVoterPackedCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateVoterPackedSlot (delegateToWord I))

def delegateVoterVotedByteCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.land ⟨255⟩ (delegateVoterPackedCurrent evm I)

def delegateVoterDelegateWordCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (UInt256.div (delegateVoterPackedCurrent evm I) ⟨256⟩) solcAddrMask

def delegateVoterVoteCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateVoterVoteSlot (delegateToWord I))

def delegateUpdatedVoterWeightCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.add (delegateVoterWeightCurrent (delegateAfterSenderState evm I) I)
    (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I)

def delegateFalseSuccessState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (delegateAfterSenderState evm I)
    (delegateAfterSenderState evm I).executionEnv.codeOwner (delegateVoterSlot (delegateToWord I))
    (delegateUpdatedVoterWeightCurrent evm I)

def delegateProposalsLengthCurrent (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨2⟩

def delegateProposalCountSlotCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  (⟨1⟩ : UInt256) +
    (UInt256.mul ⟨2⟩ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I) +
      proposalsDataBase)

def delegateProposalCountCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  Stele.EVM.storageLoad (delegateAfterSenderState evm I)
    (delegateAfterSenderState evm I).executionEnv.codeOwner (delegateProposalCountSlotCurrent evm I)

def delegateProposalCountEvaledRef (evm : EVM.State) (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "proposals",
    steps := [.aindex (.int
      (Int.ofNat (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat)),
      .field "voteCount"] }

def delegateUpdatedProposalCountCurrent (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.add (delegateProposalCountCurrent evm I)
    (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I)

def delegateTrueSuccessState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (delegateAfterSenderState evm I)
    (delegateAfterSenderState evm I).executionEnv.codeOwner (delegateProposalCountSlotCurrent evm I)
    (delegateUpdatedProposalCountCurrent evm I)

theorem delegateSourceWord_toNat (I : ExecutionEnv) :
    (delegateSourceWord I).toNat = I.source.val := by
  unfold delegateSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem delegateSourceWord_canonical (I : ExecutionEnv) :
    (delegateSourceWord I).toNat < EVM.addressModulus := by
  rw [delegateSourceWord_toNat]
  change I.source.val < AccountAddress.size
  exact I.source.isLt

theorem delegateSource_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (delegateSourceWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [delegateSourceWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem delegateWord_eq_of_address_eq_source {I : ExecutionEnv}
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (haddr : AccountAddress.ofNat (delegateToWord I).toNat = I.source) :
    delegateToWord I = delegateSourceWord I := by
  apply u256_inj
  have hval := congrArg Fin.val haddr
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat] at hval
  rw [Nat.mod_eq_of_lt (by
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  rw [delegateSourceWord_toNat]
  exact hval

theorem delegateStore_to (I : ExecutionEnv) :
    (delegateStore I).get? "to" = some (delegateToValue I) := by
  simp [delegateStore]

theorem delegateWithSenderStore_to (I : ExecutionEnv) :
    (delegateWithSenderStore I).get? "to" = some (delegateToValue I) := by
  unfold delegateWithSenderStore
  rw [store_get_ne (delegateStore I) (.storageRef (delegateSenderRef I) voterStructTy)
    (by decide), delegateStore_to]

theorem delegateWithDelegateStore_to (I : ExecutionEnv) :
    (delegateWithDelegateStore I).get? "to" = some (delegateToValue I) := by
  unfold delegateWithDelegateStore
  rw [store_get_ne (delegateWithSenderStore I) (.storageRef (delegateVoterRef I) voterStructTy)
    (by decide), delegateWithSenderStore_to]

/-! ### ABI decode -/

theorem ballotDecode_delegate_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes I.calldata = some (delegateStore I) := by
  show decodeCalldata ["to"] [addr] I.calldata = _
  simpa [delegateStore, delegateToValue, delegateToWord, calldataWord, addr]
    using! decodeCalldata_address_ok (cd := I.calldata) (x := "to") hsz36 hbig hcanon

theorem ballotDecode_delegate_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_short (cd := I.calldata) (x := "to") hsz4 hshort

theorem ballotDecode_delegate_none_noncanon {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (delegateToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to"] [addr] I.calldata = none
  simpa [delegateToWord, calldataWord, addr] using
    decodeCalldata_address_none_noncanon (cd := I.calldata) (x := "to") hsz36 hbig hnc

theorem ballotDecode_delegate_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to"] [addr] I.calldata = none
  simpa [addr] using decodeCalldata_address_none_huge (cd := I.calldata) (x := "to") hbig

/-! ### Source-level alias facts for the first guard -/

theorem evalStorageRef_delegate_sender (evm : EVM.State) (I : ExecutionEnv)
    (hsrc : evm.executionEnv.source = I.source) :
      evalStorageRef ballotConfig { contract := ballotContract, locals := delegateStore I } evm
      (voterRef sender) = .ok (delegateSenderRef I) := by
  simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, voterRef, sender,
    evalExpr?, envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  rw [hsrc]
  rfl

theorem resolveStorageRef_delegate_sender (evm : EVM.State) (I : ExecutionEnv)
    (hsrc : evm.executionEnv.source = I.source) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateStore I } evm
      (voterRef sender) = .ok (delegateSenderRef I, voterStructTy) := by
  exact resolveStorageRef?_ok
    (hbase := by simp [delegateStore, voterRef])
    (her := evalStorageRef_delegate_sender evm I hsrc)
    (hty := by
      simp [delegateSenderRef, storageTypeAt?, storageTypeStep?, ballotContract,
        ballotStorageDecls, voterStructTy])

theorem resolveStorageRef_delegate_senderWeight (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
      evm (aliasF "sender" "weight") =
        .ok (delegateSenderFieldRef I "weight", .elem (.int uint256Int)) := by
  simp [resolveStorageRef?, evalStorageRefFrom?, evalStorageRefStep, aliasF,
    delegateWithSenderStore, delegateSenderRef, delegateSenderFieldRef, EvalResult.bind, bind, pure,
    EvalResult.ofOption, storageTypeStep?, voterStructTy, uint256St]

theorem resolveStorageRef_delegate_senderVoted (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
      evm (aliasF "sender" "voted") =
        .ok (delegateSenderFieldRef I "voted", .elem .bool) := by
  simp [resolveStorageRef?, evalStorageRefFrom?, evalStorageRefStep, aliasF,
    delegateWithSenderStore, delegateSenderRef, delegateSenderFieldRef, EvalResult.bind, bind, pure,
    EvalResult.ofOption, storageTypeStep?, voterStructTy, boolSt]

theorem evalExpr_delegate_sender_weight (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.storage (aliasF "sender" "weight")) =
        .ok (.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)).toNat)) := by
  have hresolve := resolveStorageRef_delegate_senderWeight evm I
  have hread :
      ballotConfig.storageBackend.read (delegateSenderFieldRef I "weight") (.elem (.int uint256Int)) evm =
        .ok (.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm (uint256Loc (delegateSenderSlot I))) = _
    rw [storageLocLoad_uint256]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_sender_weight_zero_false (evm : EVM.State) (I : ExecutionEnv)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I) ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.binary .ne (.storage (aliasF "sender" "weight")) (.intLit 0)) = .ok (.bool true) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
        (.storage (aliasF "sender" "weight")) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)).toNat)) :=
    evalExpr_delegate_sender_weight evm I
  have hnat : (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)).toNat ≠
      0 := by
    intro hz
    apply hweight
    apply u256_inj
    exact hz
  simp [EvalResult.bind, bind, pure, hstorage, evalExpr?, evalBinaryOp?, hnat]

theorem evalExpr_delegate_sender_weight_zero_true (evm : EVM.State) (I : ExecutionEnv)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I) = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.binary .ne (.storage (aliasF "sender" "weight")) (.intLit 0)) = .ok (.bool false) := by
  have hstorage :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
        (.storage (aliasF "sender" "weight")) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)).toNat)) :=
    evalExpr_delegate_sender_weight evm I
  have hnat :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I)).toNat = 0 := by
    rw [hweight]
    rfl
  simp [EvalResult.bind, bind, pure, hstorage, evalExpr?, evalBinaryOp?, hnat]


theorem evalExpr_delegate_sender_voted_false (evm : EVM.State) (I : ExecutionEnv)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.storage (aliasF "sender" "voted")) = .ok (.bool false) := by
  have hresolve := resolveStorageRef_delegate_senderVoted evm I
  have hread :
      ballotConfig.storageBackend.read (delegateSenderFieldRef I "voted") (.elem .bool) evm =
        .ok (.bool false) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := delegateSenderPackedSlot I, offset := 0, size := 1, hbound := _,
          type := .bool }) =
      EvalResult.ok (Value.bool false)
    erw [storageLocLoad_bool_offset0_false evm (delegateSenderPackedSlot I)]
    exact hvoted
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_sender_voted_true (evm : EVM.State) (I : ExecutionEnv)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.storage (aliasF "sender" "voted")) = .ok (.bool true) := by
  have hresolve := resolveStorageRef_delegate_senderVoted evm I
  have hread :
      ballotConfig.storageBackend.read (delegateSenderFieldRef I "voted") (.elem .bool) evm =
        .ok (.bool true) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := delegateSenderPackedSlot I, offset := 0, size := 1, hbound := _,
          type := .bool }) =
      EvalResult.ok (Value.bool true)
    erw [storageLocLoad_bool_offset0_true evm (delegateSenderPackedSlot I)]
    exact hvoted
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_sender_not_voted_true (evm : EVM.State) (I : ExecutionEnv)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.unary .not (.storage (aliasF "sender" "voted"))) = .ok (.bool true) := by
  have hstorage := evalExpr_delegate_sender_voted_false evm I hvoted
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, hstorage, evalUnaryOp?]

theorem evalExpr_delegate_sender_not_voted_false (evm : EVM.State) (I : ExecutionEnv)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.unary .not (.storage (aliasF "sender" "voted"))) = .ok (.bool false) := by
  have hstorage := evalExpr_delegate_sender_voted_true evm I hvoted
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, hstorage, evalUnaryOp?]

theorem evalExpr_delegate_to_ne_sender_false (evm : EVM.State) (I : ExecutionEnv)
    (hsrc : evm.executionEnv.source = I.source)
    (hself : delegateToWord I = delegateSourceWord I) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.binary .ne (.var "to") sender) = .ok (.bool false) := by
  have haddr : AccountAddress.ofNat (delegateToWord I).toNat = evm.executionEnv.source := by
    simpa [hsrc, hself] using delegateSource_ofNat I
  have htoExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        evm (.var "to") = .ok (delegateToValue I) := by
    rw [evalExpr?]
    exact congrArg (EvalResult.ofOption EvalError.unboundVariable)
      (delegateWithSenderStore_to I)
  have hsenderExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        evm sender = .ok (.address evm.executionEnv.source) := by
    unfold sender
    rw [evalExpr?]
    rfl
  simp [evalExpr?, EvalResult.bind, bind, htoExpr, hsenderExpr, delegateToValue, haddr,
    evalBinaryOp?]

theorem evalExpr_delegate_to_ne_sender_true (evm : EVM.State) (I : ExecutionEnv)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hnotself : delegateToWord I ≠ delegateSourceWord I) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.binary .ne (.var "to") sender) = .ok (.bool true) := by
  have haddr :
      AccountAddress.ofNat (delegateToWord I).toNat ≠ evm.executionEnv.source := by
    intro h
    apply hnotself
    apply delegateWord_eq_of_address_eq_source hcanon
    simpa [hsrc] using h
  have htoExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        evm (.var "to") = .ok (delegateToValue I) := by
    rw [evalExpr?]
    exact congrArg (EvalResult.ofOption EvalError.unboundVariable)
      (delegateWithSenderStore_to I)
  have hsenderExpr :
      evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        evm sender = .ok (.address evm.executionEnv.source) := by
    unfold sender
    rw [evalExpr?]
    rfl
  simpa [evalExpr?, EvalResult.bind, bind, htoExpr, hsenderExpr, delegateToValue,
    evalBinaryOp?] using haddr

theorem ballotDelegateBodyReverts_weight (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I) = ⟨0⟩) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) <|
        ExecBlock.consRevert (ExecStmt.requireFalse
          (evalExpr_delegate_sender_weight_zero_true evm I hweight))

theorem ballotDelegateBodyReverts_voted (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I) ≠ ⟨0⟩)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ ≠ ⟨0⟩) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) <|
        ExecBlock.consNormal (ExecStmt.requireTrue
          (evalExpr_delegate_sender_weight_zero_false evm I hweight)) <|
          ExecBlock.consRevert (ExecStmt.requireFalse
            (evalExpr_delegate_sender_not_voted_false evm I hvoted))

theorem ballotDelegateBodyReverts_self (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hweight : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderSlot I) ≠ ⟨0⟩)
    (hvoted : UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner (delegateSenderPackedSlot I))
        ⟨255⟩ = ⟨0⟩)
    (hself : delegateToWord I = delegateSourceWord I) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) <|
        ExecBlock.consNormal (ExecStmt.requireTrue
          (evalExpr_delegate_sender_weight_zero_false evm I hweight)) <|
          ExecBlock.consNormal (ExecStmt.requireTrue
            (evalExpr_delegate_sender_not_voted_true evm I hvoted)) <|
            ExecBlock.consRevert (ExecStmt.requireFalse
              (evalExpr_delegate_to_ne_sender_false evm I hsrc hself))

theorem evalExpr_delegate_to (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.var "to") = .ok (delegateToValue I) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable ((delegateWithSenderStore I).get? "to") =
    .ok (delegateToValue I)
  rw [delegateWithSenderStore_to]
  rfl

theorem evalExpr_delegate_to_afterDelegate (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.var "to") = .ok (delegateToValue I) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable ((delegateWithDelegateStore I).get? "to") =
    .ok (delegateToValue I)
  rw [delegateWithDelegateStore_to]
  rfl

theorem evalStorageRef_delegate_voter (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
      evm (voterRef (.var "to")) = .ok (delegateVoterRef I) := by
  simp only [evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def, voterRef,
    evalExpr_delegate_to evm I, delegateToValue, valueToKey?, EvalResult.ofOption,
    EvalResult.bind, bind, pure, List.nil_append]
  simp [delegateVoterRef]

theorem evalStorageRef_delegate_voterField (evm : EVM.State) (I : ExecutionEnv)
    (field : Ident) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
      evm (voterF (.var "to") field) = .ok (delegateVoterFieldRef I field) := by
  simp only [evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def, voterF,
    evalExpr_delegate_to evm I, delegateToValue, valueToKey?, EvalResult.ofOption,
    EvalResult.bind, bind, pure, List.nil_append]
  simp [delegateVoterFieldRef]

theorem resolveStorageRef_delegate_voter (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
      evm (voterRef (.var "to")) = .ok (delegateVoterRef I, voterStructTy) := by
  exact resolveStorageRef?_ok
    (hbase := by simp [delegateWithSenderStore, delegateStore, voterRef])
    (her := evalStorageRef_delegate_voter evm I)
    (hty := by
      simp [delegateVoterRef, storageTypeAt?, storageTypeStep?, ballotContract, ballotStorageDecls,
        voterStructTy])

theorem resolveStorageRef_delegate_voterDelegate (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
      evm (voterF (.var "to") "delegate") =
        .ok (delegateVoterFieldRef I "delegate", .elem .address) := by
  exact resolveStorageRef?_ok
    (hbase := by simp [delegateWithSenderStore, delegateStore, voterF])
    (her := evalStorageRef_delegate_voterField evm I "delegate")
    (hty := by
      simp [delegateVoterFieldRef, storageTypeAt?, storageTypeStep?, ballotContract,
        ballotStorageDecls, voterStructTy, addrSt])

theorem resolveStorageRef_delegate_delegateField (evm : EVM.State) (I : ExecutionEnv)
    (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      evm (aliasF "delegate_" field) = .ok (delegateVoterFieldRef I field, ty) := by
  rw [resolveStorageRef?]
  have hget :
      (delegateWithDelegateStore I).get? "delegate_" =
        some (.storageRef (delegateVoterRef I) voterStructTy) := by
    simp [delegateWithDelegateStore]
  change
    (match (delegateWithDelegateStore I).get? "delegate_" with
    | some (.storageRef er ty') =>
        evalStorageRefFrom? ballotConfig
          { contract := ballotContract, locals := delegateWithDelegateStore I } evm er ty'
          [StorageRefStep.field field]
    | _ =>
        match
          evalStorageRef ballotConfig
            { contract := ballotContract, locals := delegateWithDelegateStore I } evm
            (aliasF "delegate_" field) with
        | .ok er => do
            let ty' <- EvalResult.ofOption EvalError.storageError
              (storageTypeAt? ballotContract.storage er)
            pure (er, ty')
        | .revert => .revert
        | .error e => .error e) = .ok (delegateVoterFieldRef I field, ty)
  rw [hget]
  simp [evalStorageRefFrom?, evalStorageRefStep, delegateVoterRef, delegateVoterFieldRef,
    EvalResult.bind, EvalResult.ofOption, bind, pure, hty]

theorem resolveStorageRef_delegate_senderField_afterDelegate (evm : EVM.State) (I : ExecutionEnv)
    (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      evm (aliasF "sender" field) = .ok (delegateSenderFieldRef I field, ty) := by
  rw [resolveStorageRef?]
  have hget :
      (delegateWithDelegateStore I).get? "sender" =
        some (.storageRef (delegateSenderRef I) voterStructTy) := by
    unfold delegateWithDelegateStore delegateWithSenderStore
    rw [store_get_ne ((delegateStore I).insert "sender"
      (.storageRef (delegateSenderRef I) voterStructTy))
      (.storageRef (delegateVoterRef I) voterStructTy) (by decide)]
    exact store_get_self (delegateStore I) "sender"
      (.storageRef (delegateSenderRef I) voterStructTy)
  change
    (match (delegateWithDelegateStore I).get? "sender" with
    | some (.storageRef er ty') =>
        evalStorageRefFrom? ballotConfig
          { contract := ballotContract, locals := delegateWithDelegateStore I } evm er ty'
          [StorageRefStep.field field]
    | _ =>
        match
          evalStorageRef ballotConfig
            { contract := ballotContract, locals := delegateWithDelegateStore I } evm
            (aliasF "sender" field) with
        | .ok er => do
            let ty' <- EvalResult.ofOption EvalError.storageError
              (storageTypeAt? ballotContract.storage er)
            pure (er, ty')
        | .revert => .revert
        | .error e => .error e) = .ok (delegateSenderFieldRef I field, ty)
  rw [hget]
  simp [evalStorageRefFrom?, evalStorageRefStep, delegateSenderRef, delegateSenderFieldRef,
    EvalResult.bind, EvalResult.ofOption, bind, pure, hty]


theorem evalExpr_delegate_voter_delegate (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.storage (voterF (.var "to") "delegate")) =
        .ok (.address (AccountAddress.ofNat (delegateVoterDelegateWordCurrent evm I).toNat)) := by
  have hresolve := resolveStorageRef_delegate_voterDelegate evm I
  have hread :
      ballotConfig.storageBackend.read (delegateVoterFieldRef I "delegate") (.elem .address) evm =
        .ok (.address
          (AccountAddress.ofNat (delegateVoterDelegateWordCurrent evm I).toNat)) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := delegateVoterPackedSlot (delegateToWord I), offset := 1, size := 20,
          hbound := _, type := .address }) =
      EvalResult.ok
        (Value.address (AccountAddress.ofNat (delegateVoterDelegateWordCurrent evm I).toNat))
    rw [storageLocLoad_address_offset1]
    simp [delegateVoterDelegateWordCurrent, delegateVoterPackedCurrent]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_loop_done (evm : EVM.State) (I : ExecutionEnv)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I } evm
      (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr) = .ok (.bool false) := by
  have hstorage := evalExpr_delegate_voter_delegate evm I
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure, hstorage, zeroAddr,
    evalBinaryOp?, hdelegate, addrSt, castValue?]

theorem delegateAssignVoted (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      evm .storage (aliasF "sender" "voted") (.bool true) =
        .ok ({ contract := ballotContract, locals := delegateWithDelegateStore I },
          delegateAfterVotedState evm I) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_senderField_afterDelegate evm I "voted" (.elem .bool)
    (by rfl), bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [solidityStorageBackend_write_elem
    (loc := { slot := delegateSenderPackedSlot I, offset := 0, size := 1, hbound := by decide, type := .bool })
    (hloc := by rfl)
    (hstore := by
      change storageLocStore evm (boolOffset0Loc (delegateSenderPackedSlot I)) (.bool true) = _
      rw [storageLocStore_bool_true_offset0])]
  simp [delegateAfterVotedState, delegateSenderVotedStoreCurrent, delegateSenderPackedCurrent,
    delegateSenderPackedSlot, delegateSenderSlot]


theorem delegateAssignDelegate (evm : EVM.State) (I : ExecutionEnv)
    (hacc : evm.lookupAccount evm.executionEnv.codeOwner ≠ none)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterVotedState evm I) .storage (aliasF "sender" "delegate") (delegateToValue I) =
        .ok ({ contract := ballotContract, locals := delegateWithDelegateStore I },
          delegateAfterSenderState evm I) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_senderField_afterDelegate (delegateAfterVotedState evm I) I
    "delegate" (.elem .address) (by rfl), bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [solidityStorageBackend_write_elem
    (loc := { slot := delegateSenderPackedSlot I, offset := 1, size := 20, hbound := by decide, type := .address })
    (evm' := delegateAfterSenderState evm I)
    (hloc := by rfl)
    (hstore := by
      rcases hlookup : evm.lookupAccount evm.executionEnv.codeOwner with _ | acc
      · exact False.elim (hacc hlookup)
      unfold delegateAfterSenderState delegateAfterVotedState delegateSenderPackedStoreCurrent
        delegateSenderVotedStoreCurrent delegateSenderPackedCurrent delegateToValue
      unfold delegateSenderPackedSlot delegateSenderSlot
      rw [storageLocStore_address_offset1_after_bool_true (acc := acc) (hacc := hlookup)
        (hcanon := hcanon)])]

theorem evalExpr_delegate_delegate_voted_false (evm : EVM.State) (I : ExecutionEnv)
    (hzero : delegateVoterVotedByteCurrent evm I = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.storage (aliasF "delegate_" "voted")) = .ok (.bool false) := by
  have hresolve := resolveStorageRef_delegate_delegateField evm I "voted" (.elem .bool) (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateVoterFieldRef I "voted") (.elem .bool) evm =
        .ok (.bool false) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := delegateVoterPackedSlot (delegateToWord I), offset := 0, size := 1,
          hbound := _, type := .bool }) = EvalResult.ok (Value.bool false)
    erw [storageLocLoad_bool_offset0_false]
    simpa [delegateVoterVotedByteCurrent, delegateVoterPackedCurrent, u256_land_comm] using hzero
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_delegate_voted_true (evm : EVM.State) (I : ExecutionEnv)
    (hnz : delegateVoterVotedByteCurrent evm I ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.storage (aliasF "delegate_" "voted")) = .ok (.bool true) := by
  have hresolve := resolveStorageRef_delegate_delegateField evm I "voted" (.elem .bool) (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateVoterFieldRef I "voted") (.elem .bool) evm =
        .ok (.bool true) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm
        { slot := delegateVoterPackedSlot (delegateToWord I), offset := 0, size := 1,
          hbound := _, type := .bool }) = EvalResult.ok (Value.bool true)
    erw [storageLocLoad_bool_offset0_true]
    simpa [delegateVoterVotedByteCurrent, delegateVoterPackedCurrent, u256_land_comm] using hnz
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_delegate_weight (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.storage (aliasF "delegate_" "weight")) =
        .ok (.int (Int.ofNat (delegateVoterWeightCurrent evm I).toNat)) := by
  have hresolve := resolveStorageRef_delegate_delegateField evm I "weight" (.elem (.int uint256Int))
    (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateVoterFieldRef I "weight")
          (.elem (.int uint256Int)) evm =
        .ok (.int (Int.ofNat (delegateVoterWeightCurrent evm I).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm (uint256Loc (delegateVoterSlot (delegateToWord I)))) = _
    rw [storageLocLoad_uint256]
    simp [delegateVoterWeightCurrent]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_delegate_weight_ge_true (evm : EVM.State) (I : ExecutionEnv)
    (hweight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) = .ok (.bool true) := by
  have hnat : 1 ≤ (delegateVoterWeightCurrent evm I).toNat := by
    have hnz : (delegateVoterWeightCurrent evm I).toNat ≠ 0 := by
      intro hz
      apply hweight
      apply u256_inj
      exact hz
    omega
  have hstorage := evalExpr_delegate_delegate_weight evm I
  simp [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, hstorage, hnat]

theorem evalExpr_delegate_delegate_weight_ge_false (evm : EVM.State) (I : ExecutionEnv)
    (hweight : delegateVoterWeightCurrent evm I = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) = .ok (.bool false) := by
  have hstorage := evalExpr_delegate_delegate_weight evm I
  simp [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, hstorage, hweight]

theorem evalExpr_delegate_sender_weight_afterDelegate (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.storage (aliasF "sender" "weight")) =
        .ok (.int (Int.ofNat (delegateSenderWeightCurrent evm I).toNat)) := by
  have hresolve := resolveStorageRef_delegate_senderField_afterDelegate evm I "weight"
    (.elem (.int uint256Int)) (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateSenderFieldRef I "weight")
          (.elem (.int uint256Int)) evm =
        .ok (.int (Int.ofNat (delegateSenderWeightCurrent evm I).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm (uint256Loc (delegateSenderSlot I))) = _
    rw [storageLocLoad_uint256]
    simp [delegateSenderWeightCurrent]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_delegate_weight_add (evm : EVM.State) (I : ExecutionEnv)
    (hfit :
      (delegateVoterWeightCurrent evm I).toNat + (delegateSenderWeightCurrent evm I).toNat <
        UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (u256 (.binary .add (.storage (aliasF "delegate_" "weight"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add (delegateVoterWeightCurrent evm I)
          (delegateSenderWeightCurrent evm I)).toNat)) := by
  have hdel := evalExpr_delegate_delegate_weight evm I
  have hsender := evalExpr_delegate_sender_weight_afterDelegate evm I
  have hlt : ¬ Int.ofNat ((delegateVoterWeightCurrent evm I).toNat +
      (delegateSenderWeightCurrent evm I).toNat) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat ((delegateVoterWeightCurrent evm I).toNat +
      (delegateSenderWeightCurrent evm I).toNat) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg _)
  have hadd :
      Int.ofNat (delegateVoterWeightCurrent evm I).toNat +
          Int.ofNat (delegateSenderWeightCurrent evm I).toNat =
        Int.ofNat ((delegateVoterWeightCurrent evm I).toNat +
          (delegateSenderWeightCurrent evm I).toNat) := by
    exact (Int.natCast_add _ _).symm
  have hword :
      (UInt256.add (delegateVoterWeightCurrent evm I) (delegateSenderWeightCurrent evm I)).toNat =
        (delegateVoterWeightCurrent evm I).toNat + (delegateSenderWeightCurrent evm I).toNat := by
    change ((delegateVoterWeightCurrent evm I) + (delegateSenderWeightCurrent evm I)).toNat = _
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt hfit
  simp [u256, evalExpr?, EvalResult.bind, bind, hdel, hsender, evalBinaryOp?, uint256Int,
    hadd, hword]
  rw [if_neg]
  · rfl
  · intro hbad
    rcases hbad with hbad | hbad
    · exact hnonneg hbad
    · exact hlt hbad

theorem evalExpr_delegate_delegate_weight_add_revert (evm : EVM.State) (I : ExecutionEnv)
    (hover : UInt256.size ≤
      (delegateVoterWeightCurrent evm I).toNat + (delegateSenderWeightCurrent evm I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (u256 (.binary .add (.storage (aliasF "delegate_" "weight"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hdel := evalExpr_delegate_delegate_weight evm I
  have hsender := evalExpr_delegate_sender_weight_afterDelegate evm I
  have hge : Int.ofNat ((delegateVoterWeightCurrent evm I).toNat +
      (delegateSenderWeightCurrent evm I).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  have hadd :
      Int.ofNat (delegateVoterWeightCurrent evm I).toNat +
          Int.ofNat (delegateSenderWeightCurrent evm I).toNat =
        Int.ofNat ((delegateVoterWeightCurrent evm I).toNat +
          (delegateSenderWeightCurrent evm I).toNat) := by
    exact (Int.natCast_add _ _).symm
  simp [u256, evalExpr?, EvalResult.bind, bind, hdel, hsender, evalBinaryOp?, uint256Int,
    hadd]
  intro _
  exact_mod_cast hover

theorem delegateAssignVoterWeight (evm : EVM.State) (I : ExecutionEnv) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I) .storage (aliasF "delegate_" "weight")
      (.int (Int.ofNat (delegateUpdatedVoterWeightCurrent evm I).toNat)) =
        .ok ({ contract := ballotContract, locals := delegateWithDelegateStore I },
          delegateFalseSuccessState evm I) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_delegateField (delegateAfterSenderState evm I) I "weight"
    (.elem (.int uint256Int)) (by rfl), bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [solidityStorageBackend_write_elem
    (loc := wordLoc (delegateVoterSlot (delegateToWord I))) (hloc := by rfl)
    (hstore := by
      change storageLocStore (delegateAfterSenderState evm I)
        (uint256Loc (delegateVoterSlot (delegateToWord I)))
        (.int (Int.ofNat (delegateUpdatedVoterWeightCurrent evm I).toNat)) = _
      rw [storageLocStore_uint256])]
  simp [delegateFalseSuccessState, delegateUpdatedVoterWeightCurrent, delegateVoterSlot]

theorem evalExpr_delegate_delegate_vote (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I } evm
      (.storage (aliasF "delegate_" "vote")) =
        .ok (.int (Int.ofNat (delegateVoterVoteCurrent evm I).toNat)) := by
  have hresolve := resolveStorageRef_delegate_delegateField evm I "vote" (.elem (.int uint256Int))
    (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateVoterFieldRef I "vote")
          (.elem (.int uint256Int)) evm =
        .ok (.int (Int.ofNat (delegateVoterVoteCurrent evm I).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad evm (uint256Loc (delegateVoterVoteSlot (delegateToWord I)))) = _
    rw [storageLocLoad_uint256]
    simp [delegateVoterVoteCurrent]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem delegateProposalCountSlotCurrent_spec (evm : EVM.State) (I : ExecutionEnv) :
    delegateProposalCountSlotCurrent evm I =
      proposalElemSlot
          (.int (Int.ofNat (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat)) +
        ⟨1⟩ := by
  unfold delegateProposalCountSlotCurrent proposalElemSlot
  rw [keyValueToWord_uint256,
    u256_mul_comm ⟨2⟩ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I),
    u256_mul_two_ofNat]
  rw [u256_add_comm (UInt256.ofNat
    ((delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat * 2)) proposalsDataBase]
  exact u256_add_comm _ _

theorem delegateArrayIndexInBounds_ok (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat) :
    arrayIndexInBounds? ballotConfig (delegateAfterSenderState evm I) ballotContract.storage
      "proposals" []
      (.int (Int.ofNat (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat)) =
        .ok () := by
  have hboundStorage :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        UInt256.toNat (Stele.EVM.storageLoad (delegateAfterSenderState evm I)
          evm.executionEnv.codeOwner ⟨2⟩) := by
    simpa [delegateProposalsLengthCurrent] using hbound
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp [hboundStorage]

theorem delegateArrayIndexInBounds_revert (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      ¬ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat) :
    arrayIndexInBounds? ballotConfig (delegateAfterSenderState evm I) ballotContract.storage
      "proposals" []
      (.int (Int.ofNat (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat)) =
        .revert := by
  have hboundStorage :
      ¬ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        UInt256.toNat (Stele.EVM.storageLoad (delegateAfterSenderState evm I)
          evm.executionEnv.codeOwner ⟨2⟩) := by
    simpa [delegateProposalsLengthCurrent] using hbound
  have hleStorage :
      UInt256.toNat (Stele.EVM.storageLoad (delegateAfterSenderState evm I)
          evm.executionEnv.codeOwner ⟨2⟩) ≤
        (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat :=
    Nat.le_of_not_gt hboundStorage
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp [hleStorage]

theorem evalStorageRef_delegate_proposalCount (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I)
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount") =
        .ok (delegateProposalCountEvaledRef evm I) := by
  have hvote := evalExpr_delegate_delegate_vote (delegateAfterSenderState evm I) I
  have hboundsOk :
      arrayIndexInBounds? ballotConfig (delegateAfterSenderState evm I) ballotContract.storage
        "proposals" []
        (.int (Int.ofNat (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat)) =
          .ok () :=
    delegateArrayIndexInBounds_ok evm I hbound
  simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    hvote, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hboundsOk]
  simp [delegateProposalCountEvaledRef]

theorem evalStorageRef_delegate_proposalCount_revert (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      ¬ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I)
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount") = .revert := by
  have hvote := evalExpr_delegate_delegate_vote (delegateAfterSenderState evm I) I
  have hboundsRevert :
      arrayIndexInBounds? ballotConfig (delegateAfterSenderState evm I) ballotContract.storage
        "proposals" []
        (.int (Int.ofNat (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat)) =
          .revert :=
    delegateArrayIndexInBounds_revert evm I hbound
  simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    hvote, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hboundsRevert]

theorem evalExpr_delegate_proposal_count (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I)
      (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount")) =
        .ok (.int (Int.ofNat
          (delegateProposalCountCurrent evm I).toNat)) := by
  have hbase :
      (delegateWithDelegateStore I).get?
          (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount").base = none := by
    simp [delegateWithDelegateStore, delegateWithSenderStore, delegateStore, proposalF]
  have hty :
      storageTypeAt? ballotContract.storage (delegateProposalCountEvaledRef evm I) =
        some (.elem (.int uint256Int)) := by
    simp [delegateProposalCountEvaledRef, storageTypeAt?, storageTypeStep?, ballotContract,
      ballotStorageDecls, proposalStructTy, uint256St]
  have hloc :
      ballotConfig.storageBackend.locate? (delegateProposalCountEvaledRef evm I) =
        some (.leaf (wordLoc (delegateProposalCountSlotCurrent evm I))) := by
    simp [delegateProposalCountEvaledRef, ballotConfig,
      delegateProposalCountSlotCurrent_spec, u256_add_comm]
  have hload :
      storageLocLoad (delegateAfterSenderState evm I)
          (wordLoc (delegateProposalCountSlotCurrent evm I)) =
        .int (Int.ofNat
          (delegateProposalCountCurrent evm I).toNat) := by
    change storageLocLoad (delegateAfterSenderState evm I)
        (wordLoc (delegateProposalCountSlotCurrent evm I)) =
      .int (Int.ofNat (Stele.EVM.storageLoad (delegateAfterSenderState evm I)
        (delegateAfterSenderState evm I).executionEnv.codeOwner
        (delegateProposalCountSlotCurrent evm I)).toNat)
    exact storageLocLoad_uint256 (delegateAfterSenderState evm I)
      (delegateProposalCountSlotCurrent evm I)
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase)
    (her := evalStorageRef_delegate_proposalCount evm I hbound) (hty := hty) (hloc := hloc)]
  rw [hload]

theorem evalExpr_delegate_proposal_count_add (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat)
    (hfit :
      (delegateProposalCountCurrent evm I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat <
        UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I)
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add
          (delegateProposalCountCurrent evm I)
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I)).toNat)) := by
  have hcount := evalExpr_delegate_proposal_count evm I hbound
  have hweight := evalExpr_delegate_sender_weight_afterDelegate (delegateAfterSenderState evm I) I
  have hlt : ¬ Int.ofNat
      ((delegateProposalCountCurrent evm I).toNat +
      (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat
      ((delegateProposalCountCurrent evm I).toNat +
      (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg _)
  have hadd :
      Int.ofNat (delegateProposalCountCurrent evm I).toNat +
          Int.ofNat (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat =
        Int.ofNat ((delegateProposalCountCurrent evm I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat) := by
    exact (Int.natCast_add _ _).symm
  have hword :
      (UInt256.add (delegateProposalCountCurrent evm I)
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I)).toNat =
        (delegateProposalCountCurrent evm I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat := by
    change ((delegateProposalCountCurrent evm I) +
        (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I)).toNat = _
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt hfit
  simp [u256, evalExpr?, EvalResult.bind, bind, hcount, hweight, evalBinaryOp?, uint256Int,
    hadd, hword]
  rw [if_neg]
  · rfl
  · intro hbad
    rcases hbad with hbad | hbad
    · exact hnonneg hbad
    · exact hlt hbad

theorem evalExpr_delegate_proposal_count_add_revert (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat)
    (hover : UInt256.size ≤
      (delegateProposalCountCurrent evm I).toNat +
        (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I)
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hcount := evalExpr_delegate_proposal_count evm I hbound
  have hweight := evalExpr_delegate_sender_weight_afterDelegate (delegateAfterSenderState evm I) I
  have hge : Int.ofNat
      ((delegateProposalCountCurrent evm I).toNat +
      (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  have hadd :
      Int.ofNat (delegateProposalCountCurrent evm I).toNat +
          Int.ofNat (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat =
        Int.ofNat ((delegateProposalCountCurrent evm I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat) := by
    exact (Int.natCast_add _ _).symm
  simp [u256, evalExpr?, EvalResult.bind, bind, hcount, hweight, evalBinaryOp?, uint256Int,
    hadd]
  intro _
  exact_mod_cast hover

theorem evalExpr_delegate_proposal_count_add_oob_revert (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      ¬ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I)
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hrevert := evalStorageRef_delegate_proposalCount_revert evm I hbound
  have hbase :
      (delegateWithDelegateStore I).get?
          (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount").base = none := by
    simp [delegateWithDelegateStore, delegateWithSenderStore, delegateStore, proposalF]
  rw [u256, evalExpr?]
  simp only [evalExpr?, hbase, resolveStorageRef?, hrevert, EvalResult.bind, bind]

theorem delegateAssignProposalCount (evm : EVM.State) (I : ExecutionEnv)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat)
    (_hfit :
      (delegateProposalCountCurrent evm I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat <
        UInt256.size) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := delegateWithDelegateStore I }
      (delegateAfterSenderState evm I) .storage
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount")
      (.int (Int.ofNat (delegateUpdatedProposalCountCurrent evm I).toNat)) =
        .ok ({ contract := ballotContract, locals := delegateWithDelegateStore I },
          delegateTrueSuccessState evm I) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (er := delegateProposalCountEvaledRef evm I)
      (loc := wordLoc (delegateProposalCountSlotCurrent evm I)) (ty := .elem (.int uint256Int))
      (hbase := by simp [delegateWithDelegateStore, delegateWithSenderStore, delegateStore,
        proposalF])
      (her := evalStorageRef_delegate_proposalCount evm I hbound)
      (hty := by simp [storageTypeAt?, delegateProposalCountEvaledRef, ballotContract,
        ballotStorageDecls, proposalStructTy, uint256St, storageTypeStep?])
      (hloc := by
        simp [delegateProposalCountEvaledRef,
          delegateProposalCountSlotCurrent_spec, u256_add_comm])
  erw [storageLocStore_uint256]
  simp [delegateTrueSuccessState, delegateUpdatedProposalCountCurrent]

theorem delegateSenderWeightCurrent_ne_zero_account (evm : EVM.State) (I : ExecutionEnv)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩) :
    evm.lookupAccount evm.executionEnv.codeOwner ≠ none := by
  intro hnone
  apply hweight
  unfold delegateSenderWeightCurrent Stele.EVM.storageLoad
  rw [hnone]
  rfl

theorem ballotDelegateBodyReverts_delegateWeight (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I = ⟨0⟩) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse
    (evalExpr_delegate_delegate_weight_ge_false evm I hdelegateWeight))

theorem ballotDelegateBodyReturns_notVoted (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩)
    (hdelegateNotVoted : delegateVoterVotedByteCurrent (delegateAfterSenderState evm I) I = ⟨0⟩)
    (hfit :
      (delegateVoterWeightCurrent (delegateAfterSenderState evm I) I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat <
        UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body
      (.returned { contract := ballotContract, locals := delegateWithDelegateStore I }
        (delegateFalseSuccessState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_delegate_weight_ge_true evm I hdelegateWeight)) ?_
  have hacc := delegateSenderWeightCurrent_ne_zero_account evm I hweight
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignVoted evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_to_afterDelegate (delegateAfterVotedState evm I) I)
      (delegateAssignDelegate evm I hacc hcanon)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  refine ExecStmt.iteFalse (evalExpr_delegate_delegate_voted_false
    (delegateAfterSenderState evm I) I hdelegateNotVoted) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_delegate_weight_add (delegateAfterSenderState evm I) I hfit)
      (delegateAssignVoterWeight evm I)) ExecBlock.nil

/-- Static mode (no delegation chain): the body halts at `sender.voted = true`. -/
theorem ballotDelegateBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_delegate_weight_ge_true evm I hdelegateWeight)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (delegateAssignVoted evm I) hperm)

theorem ballotDelegateBodyReverts_notVotedOverflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩)
    (hdelegateNotVoted : delegateVoterVotedByteCurrent (delegateAfterSenderState evm I) I = ⟨0⟩)
    (hover : UInt256.size ≤
      (delegateVoterWeightCurrent (delegateAfterSenderState evm I) I).toNat +
        (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_delegate_weight_ge_true evm I hdelegateWeight)) ?_
  have hacc := delegateSenderWeightCurrent_ne_zero_account evm I hweight
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignVoted evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_to_afterDelegate (delegateAfterVotedState evm I) I)
      (delegateAssignDelegate evm I hacc hcanon)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteFalse (evalExpr_delegate_delegate_voted_false
    (delegateAfterSenderState evm I) I hdelegateNotVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_delegate_weight_add_revert (delegateAfterSenderState evm I) I hover))

theorem ballotDelegateBodyReturns_voted (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩)
    (hdelegateVoted : delegateVoterVotedByteCurrent (delegateAfterSenderState evm I) I ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat)
    (hfit :
      (delegateProposalCountCurrent evm I).toNat +
          (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat <
        UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body
      (.returned { contract := ballotContract, locals := delegateWithDelegateStore I }
        (delegateTrueSuccessState evm I) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_delegate_weight_ge_true evm I hdelegateWeight)) ?_
  have hacc := delegateSenderWeightCurrent_ne_zero_account evm I hweight
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignVoted evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_to_afterDelegate (delegateAfterVotedState evm I) I)
      (delegateAssignDelegate evm I hacc hcanon)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  refine ExecStmt.iteTrue (evalExpr_delegate_delegate_voted_true
    (delegateAfterSenderState evm I) I hdelegateVoted) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_proposal_count_add evm I hbound hfit)
      (delegateAssignProposalCount evm I hbound hfit)) ExecBlock.nil

theorem ballotDelegateBodyReverts_votedOob (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩)
    (hdelegateVoted : delegateVoterVotedByteCurrent (delegateAfterSenderState evm I) I ≠ ⟨0⟩)
    (hbound :
      ¬ (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_delegate_weight_ge_true evm I hdelegateWeight)) ?_
  have hacc := delegateSenderWeightCurrent_ne_zero_account evm I hweight
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignVoted evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_to_afterDelegate (delegateAfterVotedState evm I) I)
      (delegateAssignDelegate evm I hacc hcanon)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteTrue (evalExpr_delegate_delegate_voted_true
    (delegateAfterSenderState evm I) I hdelegateVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_proposal_count_add_oob_revert evm I hbound))

theorem ballotDelegateBodyReverts_votedOverflow (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightCurrent evm I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteCurrent evm I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWordCurrent evm I = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightCurrent evm I ≠ ⟨0⟩)
    (hdelegateVoted : delegateVoterVotedByteCurrent (delegateAfterSenderState evm I) I ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteCurrent (delegateAfterSenderState evm I) I).toNat <
        (delegateProposalsLengthCurrent (delegateAfterSenderState evm I)).toNat)
    (hover : UInt256.size ≤
      (delegateProposalCountCurrent evm I).toNat +
        (delegateSenderWeightCurrent (delegateAfterSenderState evm I) I).toNat)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender evm I hsrc)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false evm I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true evm I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true evm I hsrc hcanon hnotself)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.whileFalse (evalExpr_delegate_loop_done evm I hdelegate)) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_voter evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_delegate_weight_ge_true evm I hdelegateWeight)) ?_
  have hacc := delegateSenderWeightCurrent_ne_zero_account evm I hweight
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignVoted evm I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [delegateAfterVotedState, delegateAfterSenderState] using hperm))
      (evalExpr_delegate_to_afterDelegate (delegateAfterVotedState evm I) I)
      (delegateAssignDelegate evm I hacc hcanon)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteTrue (evalExpr_delegate_delegate_voted_true
    (delegateAfterSenderState evm I) I hdelegateVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_proposal_count_add_revert evm I hbound hover))

theorem delegateSenderWeightCurrent_init {σ A I} {g : Sat256} :
    delegateSenderWeightCurrent (initState σ g A I) I =
      delegateSenderWeightWord σ I := by
  rfl

theorem delegateSenderVotedByteCurrent_init {σ A I} {g : Sat256} :
    delegateSenderVotedByteCurrent (initState σ g A I) I =
      delegateSenderVotedByte σ I := by
  unfold delegateSenderVotedByteCurrent delegateSenderVotedByte delegateSenderPackedCurrent
    delegateSenderPackedWord
  simp [Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage, initState,
    u256_land_comm]

theorem delegateVoterWeightCurrent_init {σ A I} {g : Sat256} :
    delegateVoterWeightCurrent (initState σ g A I) I =
      delegateVoterWeightWord σ I (delegateToWord I) := by
  rfl

theorem delegateVoterDelegateWordCurrent_init {σ A I} {g : Sat256} :
    delegateVoterDelegateWordCurrent (initState σ g A I) I =
      delegateVoterDelegateWord σ I (delegateToWord I) := by
  rfl


theorem delegateAfterSenderState_getD_init {σ A I} {g : Sat256}
    (readSlot : UInt256) :
    (((delegateAfterSenderState (initState σ g A I) I).accountMap.get?
          (delegateAfterSenderState (initState σ g A I) I).executionEnv.codeOwner).option
        (default : UInt256)
        (fun acc => acc.storage.getD readSlot default)) =
      (((delegateAfterSenderMap σ I).get? I.codeOwner).option (default : UInt256)
        (fun acc => acc.storage.getD readSlot default)) := by
  have hlookup := congrArg
    (fun accounts : AccountMap =>
      (accounts.get? I.codeOwner).option (default : UInt256)
        (fun acc => acc.storage.getD readSlot default))
    (sstoreAccountMap_self_update σ I.codeOwner (delegateSenderPackedSlot I)
      (delegateSenderVotedStoreCurrent (initState σ g A I) I)
      (delegateSenderPackedStoreWord σ I)).symm
  simpa [delegateAfterSenderState, delegateAfterVotedState, delegateAfterSenderMap,
    delegateSenderPackedStoreCurrent, delegateSenderPackedStoreWord, delegateSenderVotedStoreCurrent,
    delegateSenderPackedCurrent, delegateSenderPackedWord, initState, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage, storageStore_accountMap, storageStore_executionEnv'']
    using hlookup

theorem delegateVoterVotedByteCurrent_afterSenderState_init {σ A I} {g : Sat256} :
    delegateVoterVotedByteCurrent
        (delegateAfterSenderState (initState σ g A I) I) I =
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) := by
  simpa [delegateVoterVotedByteCurrent, delegateVoterVotedByte, delegateVoterPackedCurrent,
    delegateVoterPackedWord, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]
    using! congrArg (fun w => UInt256.land ⟨255⟩ w)
      (delegateAfterSenderState_getD_init (σ := σ)
        (A := A) (I := I) (g := g)
        (delegateVoterPackedSlot (delegateToWord I)))

theorem delegateVoterWeightCurrent_afterSenderState_init {σ A I} {g : Sat256} :
    delegateVoterWeightCurrent
        (delegateAfterSenderState (initState σ g A I) I) I =
      delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I) := by
  simpa [delegateVoterWeightCurrent, delegateVoterWeightWord, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage]
    using! delegateAfterSenderState_getD_init (σ := σ)
      (A := A) (I := I) (g := g) (delegateVoterSlot (delegateToWord I))

theorem delegateSenderWeightCurrent_afterSenderState_init {σ A I} {g : Sat256} :
    delegateSenderWeightCurrent
        (delegateAfterSenderState (initState σ g A I) I) I =
      delegateSenderWeightWord (delegateAfterSenderMap σ I) I := by
  simpa [delegateSenderWeightCurrent, delegateSenderWeightWord, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage]
    using! delegateAfterSenderState_getD_init (σ := σ)
      (A := A) (I := I) (g := g) (delegateSenderSlot I)

theorem delegateVoterVoteCurrent_afterSenderState_init {σ A I} {g : Sat256} :
    delegateVoterVoteCurrent
        (delegateAfterSenderState (initState σ g A I) I) I =
      delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I) := by
  simpa [delegateVoterVoteCurrent, delegateVoterVoteWord, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage]
    using! delegateAfterSenderState_getD_init (σ := σ)
      (A := A) (I := I) (g := g)
      (delegateVoterVoteSlot (delegateToWord I))

theorem delegateProposalsLengthCurrent_afterSenderState_init {σ A I} {g : Sat256} :
    delegateProposalsLengthCurrent
        (delegateAfterSenderState (initState σ g A I) I) =
      delegateProposalsLengthWord σ I := by
  simpa [delegateProposalsLengthCurrent, delegateProposalsLengthWord, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage]
    using! delegateAfterSenderState_getD_init (σ := σ)
      (A := A) (I := I) (g := g) ⟨2⟩

theorem delegateProposalCountCurrent_init {σ A I} {g : Sat256} :
    delegateProposalCountCurrent (initState σ g A I) I =
      delegateProposalCountWord σ I := by
  unfold delegateProposalCountCurrent delegateProposalCountSlotCurrent
  rw [delegateVoterVoteCurrent_afterSenderState_init]
  simpa [delegateProposalCountWord, delegateProposalCountSlot, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage, initState, storageStore_executionEnv'']
    using! delegateAfterSenderState_getD_init (σ := σ)
      (A := A) (I := I) (g := g) (delegateProposalCountSlot σ I)


theorem delegateSenderSlot_ne_packedSlot (I : ExecutionEnv) :
    delegateSenderSlot I ≠ delegateSenderPackedSlot I := by
  intro h
  exact (u256_add_one_ne_self' (delegateSenderSlot I))
    (by simpa [delegateSenderPackedSlot] using h.symm)

theorem delegateSenderWeightWord_afterSenderMap (σ : AccountMap) (I : ExecutionEnv) :
    delegateSenderWeightWord (delegateAfterSenderMap σ I) I =
      delegateSenderWeightWord σ I := by
  unfold delegateSenderWeightWord delegateAfterSenderMap
  exact sstoreAccountMap_storage_getD_ne σ I.codeOwner (delegateSenderSlot I)
    (delegateSenderPackedSlot I) (delegateSenderPackedStoreWord σ I)
    (delegateSenderSlot_ne_packedSlot I)

theorem delegateUpdatedVoterWeight_ne_zero (σ : AccountMap) (I : ExecutionEnv)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size) :
    delegateUpdatedVoterWeight σ I ≠ ⟨0⟩ := by
  unfold delegateUpdatedVoterWeight
  apply u256_add_ne_zero_of_right_ne_zero
  · simpa [delegateSenderWeightWord_afterSenderMap] using hweight
  · exact hfit

theorem delegateUpdatedProposalCount_ne_zero (σ : AccountMap) (I : ExecutionEnv)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hfit :
      (delegateProposalCountWord σ I).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size) :
    delegateUpdatedProposalCount σ I ≠ ⟨0⟩ := by
  unfold delegateUpdatedProposalCount
  apply u256_add_ne_zero_of_right_ne_zero
  · simpa [delegateSenderWeightWord_afterSenderMap] using hweight
  · exact hfit

theorem delegateAfterSenderState_accountMap_eq_init {σ A I} {g : Sat256} :
    delegateAfterSenderMap σ I =
      (delegateAfterSenderState (initState σ g A I) I).accountMap := by
  have h := sstoreAccountMap_self_update
    σ I.codeOwner (delegateSenderPackedSlot I)
    (delegateSenderVotedStoreCurrent (initState σ g A I) I)
    (delegateSenderPackedStoreWord σ I)
  simpa [delegateAfterSenderState, delegateAfterVotedState, delegateAfterSenderMap,
    delegateSenderPackedStoreCurrent, delegateSenderPackedStoreWord, delegateSenderVotedStoreCurrent,
    delegateSenderPackedCurrent, delegateSenderPackedWord, initState, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage, storageStore_accountMap, storageStore_executionEnv'']
    using h

theorem delegateFalseSuccessState_accountMap_eq_init {σ A I} {g : Sat256} :
    delegateFalseSuccessMap σ I =
      (delegateFalseSuccessState (initState σ g A I) I).accountMap := by
  have hbase := delegateAfterSenderState_accountMap_eq_init
    (σ := σ) (A := A) (I := I) (g := g)
  have h := congrArg (fun map => sstoreAccountMap I.codeOwner map
    (delegateVoterSlot (delegateToWord I)) (delegateUpdatedVoterWeight σ I)) hbase
  simpa [delegateFalseSuccessState, delegateFalseSuccessMap, delegateUpdatedVoterWeightCurrent,
    delegateUpdatedVoterWeight, delegateVoterWeightCurrent_afterSenderState_init,
    delegateSenderWeightCurrent_afterSenderState_init, storageStore_accountMap,
    storageStore_executionEnv''] using! h

theorem delegateTrueSuccessState_accountMap_eq_init {σ A I} {g : Sat256} :
    delegateTrueSuccessMap σ I =
      (delegateTrueSuccessState (initState σ g A I) I).accountMap := by
  have hbase := delegateAfterSenderState_accountMap_eq_init
    (σ := σ) (A := A) (I := I) (g := g)
  have h := congrArg (fun map => sstoreAccountMap I.codeOwner map
    (delegateProposalCountSlot σ I) (delegateUpdatedProposalCount σ I)) hbase
  simpa [delegateTrueSuccessState, delegateTrueSuccessMap, delegateUpdatedProposalCountCurrent,
    delegateUpdatedProposalCount, delegateProposalCountCurrent_init,
    delegateSenderWeightCurrent_afterSenderState_init, delegateProposalCountSlot,
    delegateProposalCountSlotCurrent, delegateVoterVoteCurrent_afterSenderState_init,
    storageStore_accountMap, storageStore_executionEnv''] using! h

/-! ### `EVMStateEquiv` simulation chains for the delegate success states

These document the simulation relation through the writes. The runtime proofs use the direct
account-map equalities below, which absorb the packed same-slot double write in
`delegateAfterSenderState`. -/

theorem delegateAfterSenderState_EVMStateEquiv
    {σ A I} {g : Sat256} :
    EVMStateEquiv (delegateAfterSenderState (initState σ g A I) I)
      (delegateAfterSenderState (initState σ g A I) I) := by
  exact ⟨rfl, rfl⟩

theorem delegateFalseSuccessState_EVMStateEquiv
    {σ A I} {g : Sat256} :
    EVMStateEquiv (delegateFalseSuccessState (initState σ g A I) I)
      (delegateFalseSuccessState (initState σ g A I) I) := by
  exact ⟨rfl, rfl⟩

theorem delegateTrueSuccessState_EVMStateEquiv
    {σ A I} {g : Sat256} :
    EVMStateEquiv (delegateTrueSuccessState (initState σ g A I) I)
      (delegateTrueSuccessState (initState σ g A I) I) := by
  exact ⟨rfl, rfl⟩

/-! ### Memory helpers for the sender mapping slot -/

def delegateKeyMem (senderWord : UInt256) : ByteArray :=
  (UInt256.toByteArray senderWord).write 0 solcFreePtrMem 0 32

def delegateHashMem (senderWord : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (delegateKeyMem senderWord) 32 32

def delegateLoopKeyMem (toWord senderWord : UInt256) : ByteArray :=
  (UInt256.toByteArray toWord).write 0 (delegateHashMem senderWord) 0 32

def delegateLoopHashMem (toWord senderWord : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (delegateLoopKeyMem toWord senderWord) 32 32

def delegateProposalBaseMem (toWord senderWord : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨2⟩ : UInt256)).write 0
    (delegateLoopHashMem toWord senderWord) 0 32

theorem delegateKeyMem_size (senderWord : UInt256) : (delegateKeyMem senderWord).size = 96 := by
  unfold delegateKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem delegateHashMem_size (senderWord : UInt256) : (delegateHashMem senderWord).size = 96 := by
  unfold delegateHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [delegateKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, delegateKeyMem_size, toByteArray_size]
  omega

theorem delegateLoopKeyMem_size (toWord senderWord : UInt256) :
    (delegateLoopKeyMem toWord senderWord).size = 96 := by
  unfold delegateLoopKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [delegateHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, delegateHashMem_size, toByteArray_size]
  omega

theorem delegateLoopHashMem_size (toWord senderWord : UInt256) :
    (delegateLoopHashMem toWord senderWord).size = 96 := by
  unfold delegateLoopHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [delegateLoopKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, delegateLoopKeyMem_size, toByteArray_size]
  omega

theorem delegateKeyMem_read0 (senderWord : UInt256) :
    (delegateKeyMem senderWord).readWithPadding 0 32 = UInt256.toByteArray senderWord := by
  unfold delegateKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray senderWord).extract 0 32 = UInt256.toByteArray senderWord from by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      exact Array.extract_eq_self_of_le (by
        change (UInt256.toByteArray senderWord).size ≤ 32
        rw [toByteArray_size])]

theorem delegateKeyMem_read64 (senderWord : UInt256) :
    (delegateKeyMem senderWord).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold delegateKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega) (by omega)
      (by rw [solcFreePtrMem_size]),
    solcFreePtrMem_read64]

theorem delegateHashMem_read64 (senderWord : UInt256) :
    (delegateHashMem senderWord).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold delegateHashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [delegateKeyMem_size]; omega) (by omega)
      (by rw [delegateKeyMem_size]),
    delegateKeyMem_read64]

theorem delegateLoopKeyMem_read0 (toWord senderWord : UInt256) :
    (delegateLoopKeyMem toWord senderWord).readWithPadding 0 32 =
      UInt256.toByteArray toWord := by
  unfold delegateLoopKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (by rw [delegateHashMem_size]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray toWord).size ≤ 32
    rw [toByteArray_size])

theorem delegateLoopKeyMem_read64 (toWord senderWord : UInt256) :
    (delegateLoopKeyMem toWord senderWord).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold delegateLoopKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [delegateHashMem_size]; omega) (by omega)
      (by rw [delegateHashMem_size]),
    delegateHashMem_read64]

theorem delegateLoopHashMem_read0 (toWord senderWord : UInt256) :
    (delegateLoopHashMem toWord senderWord).readWithPadding 0 32 =
      UInt256.toByteArray toWord := by
  unfold delegateLoopHashMem
  rw [write32_read_below _ _ 32 0 (by rw [toByteArray_size])
      (by rw [delegateLoopKeyMem_size]; omega) (by omega),
    delegateLoopKeyMem_read0]

theorem delegateProposalBaseMem_read0 (toWord senderWord : UInt256) :
    (delegateProposalBaseMem toWord senderWord).readWithPadding 0 32 =
      UInt256.toByteArray (⟨2⟩ : UInt256) := by
  unfold delegateProposalBaseMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (by rw [delegateLoopHashMem_size]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray (⟨2⟩ : UInt256)).size ≤ 32
    rw [toByteArray_size])

theorem delegateHashMem_read0_64 (senderWord : UInt256) :
    (delegateHashMem senderWord).readWithPadding 0 64 =
      UInt256.toByteArray senderWord ++ UInt256.toByteArray (⟨1⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [delegateHashMem_size]; omega)]
  unfold delegateHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [delegateKeyMem_size]; omega)]
  have hsenderFull :
      (UInt256.toByteArray senderWord).extract 0 32 = UInt256.toByteArray senderWord := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray senderWord).size ≤ 32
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
      (delegateKeyMem senderWord).extract 0 32 = UInt256.toByteArray senderWord := by
    have hread := delegateKeyMem_read0 senderWord
    rw [readWithPadding_eq_extract _ 0 (by rw [delegateKeyMem_size]; omega)] at hread
    exact hread
  rw [hbaseFull]
  rw [ByteArray.append_assoc]
  rw [extract_append_span ((delegateKeyMem senderWord).extract 0 32)
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (delegateKeyMem senderWord).extract (32 + 32) (delegateKeyMem senderWord).size) 0 64
      (by omega) (by rw [ByteArray.size_extract, delegateKeyMem_size]; omega)]
  rw [show ((delegateKeyMem senderWord).extract 0 32).size = 32 from by
      rw [ByteArray.size_extract, delegateKeyMem_size]; omega]
  rw [show 64 - 32 = 32 from rfl]
  rw [hkey0, hsenderFull]
  rw [extract_append_left _ _ 0 32 (by rw [toByteArray_size])]
  rw [hbaseFull]

theorem delegateLoopHashMem_read0_64 (toWord senderWord : UInt256) :
    (delegateLoopHashMem toWord senderWord).readWithPadding 0 64 =
      UInt256.toByteArray toWord ++ UInt256.toByteArray (⟨1⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [delegateLoopHashMem_size]; omega)]
  unfold delegateLoopHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size])
      (by rw [delegateLoopKeyMem_size]; omega)]
  have htoFull :
      (UInt256.toByteArray toWord).extract 0 32 = UInt256.toByteArray toWord := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray toWord).size ≤ 32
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
      (delegateLoopKeyMem toWord senderWord).extract 0 32 = UInt256.toByteArray toWord := by
    have hread := delegateLoopKeyMem_read0 toWord senderWord
    rw [readWithPadding_eq_extract _ 0 (by rw [delegateLoopKeyMem_size]; omega)] at hread
    exact hread
  rw [hbaseFull]
  rw [ByteArray.append_assoc]
  rw [extract_append_span ((delegateLoopKeyMem toWord senderWord).extract 0 32)
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (delegateLoopKeyMem toWord senderWord).extract (32 + 32)
          (delegateLoopKeyMem toWord senderWord).size) 0 64
      (by omega) (by rw [ByteArray.size_extract, delegateLoopKeyMem_size]; omega)]
  rw [show ((delegateLoopKeyMem toWord senderWord).extract 0 32).size = 32 from by
      rw [ByteArray.size_extract, delegateLoopKeyMem_size]; omega]
  rw [show 64 - 32 = 32 from rfl]
  rw [hkey0, htoFull]
  rw [extract_append_left _ _ 0 32 (by rw [toByteArray_size])]
  rw [hbaseFull]

theorem delegateLoopHashMem_writeKey (toWord senderWord : UInt256) :
    (UInt256.toByteArray toWord).write 0 (delegateLoopHashMem toWord senderWord) 0 32 =
      delegateLoopHashMem toWord senderWord := by
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by rw [delegateLoopHashMem_size]; omega)]
  have hempty : (delegateLoopHashMem toWord senderWord).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have htoFull : (UInt256.toByteArray toWord).extract 0 32 = UInt256.toByteArray toWord := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray toWord).size ≤ 32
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
      (delegateLoopHashMem toWord senderWord).extract 32
          (delegateLoopHashMem toWord senderWord).size =
        UInt256.toByteArray (⟨1⟩ : UInt256) ++
          (delegateLoopKeyMem toWord senderWord).extract 64
            (delegateLoopKeyMem toWord senderWord).size := by
    unfold delegateLoopHashMem
    rw [write32_eq _ _ 32 (by rw [toByteArray_size])
        (by rw [delegateLoopKeyMem_size]; omega)]
    rw [hbaseFull]
    rw [ByteArray.append_assoc]
    rw [extract_append_right_window ((delegateLoopKeyMem toWord senderWord).extract 0 32)
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (delegateLoopKeyMem toWord senderWord).extract (32 + 32)
          (delegateLoopKeyMem toWord senderWord).size) 32
      (((delegateLoopKeyMem toWord senderWord).extract 0 32) ++
        (UInt256.toByteArray (⟨1⟩ : UInt256) ++
          (delegateLoopKeyMem toWord senderWord).extract (32 + 32)
            (delegateLoopKeyMem toWord senderWord).size)).size
      (by rw [ByteArray.size_extract, delegateLoopKeyMem_size]; omega)]
    rw [show 32 + 32 = 64 from rfl]
    have hprefixSize : ((delegateLoopKeyMem toWord senderWord).extract 0 32).size = 32 := by
      rw [ByteArray.size_extract, delegateLoopKeyMem_size]
      omega
    simpa [hprefixSize, ByteArray.size_append] using byteArray_extract_self
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (delegateLoopKeyMem toWord senderWord).extract 64
          (delegateLoopKeyMem toWord senderWord).size)
  have hkey0 :
      (delegateLoopKeyMem toWord senderWord).extract 0 32 = UInt256.toByteArray toWord := by
    have hread := delegateLoopKeyMem_read0 toWord senderWord
    rw [readWithPadding_eq_extract _ 0 (by rw [delegateLoopKeyMem_size]; omega)] at hread
    exact hread
  rw [hempty, ByteArray.empty_append, htoFull, htail]
  unfold delegateLoopHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [delegateLoopKeyMem_size]; omega)]
  rw [hkey0]
  rw [hbaseFull]
  rw [show 32 + 32 = 64 from rfl]
  rw [ByteArray.append_assoc]

theorem delegateLoopHashMem_writeBase (toWord senderWord : UInt256) :
    (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0
        (delegateLoopHashMem toWord senderWord) 32 32 =
      delegateLoopHashMem toWord senderWord := by
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [delegateLoopHashMem_size]; omega)]
  have hhead :
      (delegateLoopHashMem toWord senderWord).extract 0 32 =
        UInt256.toByteArray toWord := by
    have hread := delegateLoopHashMem_read0 toWord senderWord
    rw [readWithPadding_eq_extract _ 0 (by rw [delegateLoopHashMem_size]; omega)] at hread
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
      (delegateLoopHashMem toWord senderWord).extract (32 + 32)
          (delegateLoopHashMem toWord senderWord).size =
        (delegateLoopKeyMem toWord senderWord).extract (32 + 32)
          (delegateLoopKeyMem toWord senderWord).size := by
    unfold delegateLoopHashMem
    rw [write32_eq _ _ 32 (by rw [toByteArray_size])
        (by rw [delegateLoopKeyMem_size]; omega)]
    rw [hbaseFull]
    rw [extract_append_right_window
      ((delegateLoopKeyMem toWord senderWord).extract 0 32 ++
        UInt256.toByteArray (⟨1⟩ : UInt256))
      ((delegateLoopKeyMem toWord senderWord).extract (32 + 32)
        (delegateLoopKeyMem toWord senderWord).size)
      (32 + 32)
      ((delegateLoopKeyMem toWord senderWord).extract 0 32 ++
        UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (delegateLoopKeyMem toWord senderWord).extract (32 + 32)
          (delegateLoopKeyMem toWord senderWord).size).size
      (by
        rw [ByteArray.size_append, ByteArray.size_extract,
          delegateLoopKeyMem_size, toByteArray_size]
        norm_num)]
    have hprefixSize :
        ((delegateLoopKeyMem toWord senderWord).extract 0 32 ++
          UInt256.toByteArray (⟨1⟩ : UInt256)).size = 64 := by
      rw [ByteArray.size_append, ByteArray.size_extract, delegateLoopKeyMem_size,
        toByteArray_size]
      norm_num
    simpa [hprefixSize, ByteArray.size_append] using byteArray_extract_self
      ((delegateLoopKeyMem toWord senderWord).extract (32 + 32)
        (delegateLoopKeyMem toWord senderWord).size)
  rw [hhead, hbaseFull, htail]
  unfold delegateLoopHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [delegateLoopKeyMem_size]; omega)]
  have hkey0 :
      (delegateLoopKeyMem toWord senderWord).extract 0 32 = UInt256.toByteArray toWord := by
    have hread := delegateLoopKeyMem_read0 toWord senderWord
    rw [readWithPadding_eq_extract _ 0 (by rw [delegateLoopKeyMem_size]; omega)] at hread
    exact hread
  rw [hkey0]
  rw [hbaseFull]

theorem delegateSenderKeccakSlot (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((delegateHashMem (delegateSourceWord I)).readWithPadding 0 64)))
      = delegateSenderSlot I := by
  rw [delegateHashMem_read0_64]
  unfold delegateSenderSlot voterBase mapSlot
  rw [show keyValueToWord (.address I.source) = delegateSourceWord I by
    simpa [delegateSourceWord] using keyValueToWord_address I.source]
  exact mappingSlot_single (delegateSourceWord I) ⟨1⟩

theorem delegateLoopVoterKeccakSlot (toWord senderWord : UInt256)
    (hcanon : toWord.toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((delegateLoopHashMem toWord senderWord).readWithPadding 0 64)))
      = delegateVoterSlot toWord := by
  rw [delegateLoopHashMem_read0_64]
  unfold delegateVoterSlot voterBase mapSlot
  rw [keyValueToWord_address_of_canonical toWord hcanon]
  exact mappingSlot_single toWord ⟨1⟩

theorem delegateProposalsDataBaseKeccak (toWord senderWord : UInt256) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((delegateProposalBaseMem toWord senderWord).readWithPadding 0 32))) =
      proposalsDataBase := by
  rw [delegateProposalBaseMem_read0]
  unfold proposalsDataBase
  exact keccakSlot_eq _


/-! ### Generated-block forms of the delegate scratch memory and storage words -/

theorem delegateHashMem_evm (I : ExecutionEnv) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.ofNat I.source.val).toByteArray.write 0 solcFreePtrMem (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateHashMem (delegateSourceWord I) := rfl

theorem delegateSenderKeccak_evm (I : ExecutionEnv) :
    keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (delegateHashMem (delegateSourceWord I)) =
      delegateSenderSlot I :=
  delegateSenderKeccakSlot I

theorem delegateLoopKeccak_evm (w s : UInt256) (hcanon : w.toNat < EVM.addressModulus) :
    keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) (delegateLoopHashMem w s) =
      delegateVoterSlot w :=
  delegateLoopVoterKeccakSlot w s hcanon

/-- The `voters[w]` hashing writes of the loop head (pc 972, mask on the left) over the
    sender hashing memory. -/
theorem delegateLoopHashMem_evm_first (w s : UInt256) (hcanon : w.toNat < EVM.addressModulus) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) w).toByteArray.write 0 (delegateHashMem s) (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateLoopHashMem w s := by
  rw [ballot_addrMask, solcAddrMask_clean_left hcanon]; rfl

/-- Re-hashing `voters[w]` (mask on the left) over memory that already holds that key. -/
theorem delegateLoopHashMem_evm_againL (w s : UInt256) (hcanon : w.toNat < EVM.addressModulus) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) w).toByteArray.write 0 (delegateLoopHashMem w s)
        (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateLoopHashMem w s := by
  rw [ballot_addrMask, solcAddrMask_clean_left hcanon]
  exact (congrArg (fun m => (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 m 32 32)
    (delegateLoopHashMem_writeKey w s)).trans (delegateLoopHashMem_writeBase w s)

/-- Re-hashing `voters[w]` (mask on the right, pc 1134) over memory that already holds that
    key. -/
theorem delegateLoopHashMem_evm_againR (w s : UInt256) (hcanon : w.toNat < EVM.addressModulus) :
    (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land w (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1))).toByteArray.write 0 (delegateLoopHashMem w s)
        (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateLoopHashMem w s := by
  rw [ballot_addrMask, solcAddrMask_clean hcanon]
  exact (congrArg (fun m => (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 m 32 32)
    (delegateLoopHashMem_writeKey w s)).trans (delegateLoopHashMem_writeBase w s)

theorem delegateVoterDelegate_evm (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) :
    UInt256.land (UInt256.div (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun ac => ac.storage.getD (delegateVoterSlot w + UInt256.ofNat 1) (⟨0⟩ : UInt256)))
        (UInt256.ofNat 256))
      (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) =
      delegateVoterDelegateWord σ I w := by
  rw [ballot_addrMask]; rfl

theorem delegateVoterDelegate_evmL (σ : AccountMap) (I : ExecutionEnv) (w : UInt256) :
    UInt256.land
      (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))
      (UInt256.div (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun ac => ac.storage.getD (delegateVoterSlot w + UInt256.ofNat 1) (⟨0⟩ : UInt256)))
        (UInt256.ofNat 256)) =
      delegateVoterDelegateWord σ I w := by
  rw [ballot_addrMask, u256_land_comm]; rfl

/-- The sender packed-slot store of pc 1210 (new delegate word `w`), as the generated `1174`
    block writes it. -/
theorem delegateAfterSenderMap_evm (σ : AccountMap) (I : ExecutionEnv) :
    sstoreAccountMap I.codeOwner σ (UInt256.ofNat 1 + delegateSenderSlot I)
      (UInt256.lor (UInt256.ofNat 1) (UInt256.lor (UInt256.mul (UInt256.land (delegateToWord I)
        (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)))
        (UInt256.ofNat 256))
        (UInt256.land (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1)
          (UInt256.ofNat 168)) (UInt256.ofNat 1)))
          (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac =>
            ac.storage.getD (UInt256.ofNat 1 + delegateSenderSlot I) (⟨0⟩ : UInt256)))))) =
      delegateAfterSenderMap σ I := by
  rw [ballot_addrMask,
    show UInt256.ofNat 1 + delegateSenderSlot I = delegateSenderPackedSlot I from
      u256_add_comm _ _]
  rfl

theorem delegateProposalBaseMem_evm (w s : UInt256) :
    (UInt256.ofNat 2).toByteArray.write 0 (delegateLoopHashMem w s) (⟨0⟩ : UInt256).toNat 32 =
      delegateProposalBaseMem w s := rfl

theorem delegateProposalBaseKeccak_evm (w s : UInt256) :
    keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (delegateProposalBaseMem w s) =
      proposalsDataBase :=
  delegateProposalsDataBaseKeccak w s

/-! ### Delegation-loop head (pc 972), parametric in the incoming scratch memory `M` -/

section LoopCore

open ballotBlocks

/-- Loop exit at pc 972: `voters[w].delegate == 0` jumps to the post-loop code at pc 1134. -/
theorem ballotDelegateX_loopExitCore {σ A I} {g : Sat256} {sel w : UInt256} {M : ByteArray}
    {k C : ℕ}
    (hcanon : w.toNat < EVM.addressModulus)
    (hmem : (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) w).toByteArray.write 0 M (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateLoopHashMem w (delegateSourceWord I))
    (hdelegate : delegateVoterDelegateWord σ I w = ⟨0⟩)
    (h : RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel] M (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateLoopHashMem w (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := ballot_block_972_taken (by rd_stack)
    (by
      rw [hmem, delegateLoopKeccak_evm _ _ hcanon, delegateVoterDelegate_evm, hdelegate]
      decide) h
  simp only [rd_block, hmem] at r
  exact ⟨_, _, r.ballotCast rfl rfl (by decide) rfl⟩

/-- One loop iteration from pc 972 back to pc 972: `to = voters[w].delegate`, which is
    neither zero nor the sender. -/
theorem ballotDelegateX_loopContinueCore {σ A I} {g : Sat256} {sel w : UInt256}
    {M : ByteArray} {k C : ℕ}
    (hcanon : w.toNat < EVM.addressModulus)
    (hmem : (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) w).toByteArray.write 0 M (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateLoopHashMem w (delegateSourceWord I))
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hnotSender : delegateVoterDelegateWord σ I w ≠ delegateSourceWord I)
    (h : RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel] M (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, delegateVoterDelegateWord σ I w, ⟨156⟩, sel]
      (delegateLoopHashMem w (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r1⟩ := ballot_block_972_fallthrough (by rd_stack)
    (by
      rw [hmem, delegateLoopKeccak_evm _ _ hcanon, delegateVoterDelegate_evm]
      exact isZero_eq_zero_of_ne hnext) h
  simp only [rd_block, hmem] at r1
  obtain ⟨_, _, r2⟩ := ballot_block_1013_taken (by rd_stack)
    (by
      rw [delegateLoopHashMem_evm_againL _ _ hcanon, delegateLoopKeccak_evm _ _ hcanon,
        delegateVoterDelegate_evmL]
      exact u256_sub_ne_zero_of_ne hnotSender) r1
  simp only [rd_block, delegateLoopHashMem_evm_againL _ _ hcanon,
    delegateLoopKeccak_evm _ _ hcanon, delegateVoterDelegate_evmL] at r2
  exact ⟨_, _, (ballot_block_1129 (by rd_stack) r2).ballotCast rfl rfl (by decide) rfl⟩

/-- Loop at pc 972 whose next delegate is the sender: reaches the "Found loop in delegation."
    revert at pc 1058. -/
theorem ballotDelegateX_loopSenderRevertCore {σ A I} {g : Sat256} {sel w : UInt256}
    {M : ByteArray} {k C : ℕ}
    (hcanon : w.toNat < EVM.addressModulus)
    (hmem : (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
        (UInt256.ofNat 1)) w).toByteArray.write 0 M (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = delegateLoopHashMem w (delegateSourceWord I))
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hcycle : delegateVoterDelegateWord σ I w = delegateSourceWord I)
    (h : RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel] M (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r1⟩ := ballot_block_972_fallthrough (by rd_stack)
    (by
      rw [hmem, delegateLoopKeccak_evm _ _ hcanon, delegateVoterDelegate_evm]
      exact isZero_eq_zero_of_ne hnext) h
  simp only [rd_block, hmem] at r1
  obtain ⟨_, _, r2⟩ := ballot_block_1013_fallthrough (by rd_stack)
    (by
      rw [delegateLoopHashMem_evm_againL _ _ hcanon, delegateLoopKeccak_evm _ _ hcanon,
        delegateVoterDelegate_evmL, hcycle]
      exact u256_sub_self _) r1
  exact ballot_block_507 (by rd_stack) (ballot_block_1058 (by rd_stack) r2)

end LoopCore

open ballotBlocks

/-! ### EVM traces through the first delegate guard -/

theorem ballotDelegateX_toDecoder {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1770⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨259⟩, ⟨156⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd245⟩ := hreach
  exact ⟨_, _, ballot_block_245 (by rd_stack) rd245⟩

theorem ballotDelegateX_decoded {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨715⟩
      [delegateToWord I, ⟨156⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1770⟩ := ballotDelegateX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  obtain ⟨_, _, rd259⟩ := RD.ballotDecodeAddrOk1770
    (R := [⟨156⟩, sel]) rd1770 hslt hcanon (by jump_dest) (by norm_num)
  exact ⟨_, _, ballot_block_259 (by rd_stack) rd259⟩

theorem ballotDelegateX_decodeRevert_short {σ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
  obtain ⟨_, _, rd1770⟩ := ballotDelegateX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddrLenRevert1770 (R := [⟨156⟩, sel]) rd1770 hslt (by norm_num)

theorem ballotDelegateX_decodeRevert_huge {σ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  obtain ⟨_, _, rd1770⟩ := ballotDelegateX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddrLenRevert1770 (R := [⟨156⟩, sel]) rd1770 hslt (by norm_num)

theorem ballotDelegateX_decodeRevert_noncanon {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (delegateToWord I) (UInt256.land (delegateToWord I) solcAddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1770⟩ := ballotDelegateX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeAddrNoncanonRevert1770
    (R := [⟨156⟩, sel]) rd1770 hslt hnc (by norm_num)

theorem ballotDelegateX_afterWeight {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨810⟩
      [delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateHashMem (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd715⟩ := ballotDelegateX_decoded
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hreach
  obtain ⟨_, _, r⟩ := ballot_block_715_taken (by rd_stack)
    (by
      rw [delegateHashMem_evm, delegateSenderKeccak_evm]
      exact u256_zero_sub_ne_zero hweight) rd715
  simp only [rd_block, delegateHashMem_evm, delegateSenderKeccak_evm] at r
  exact ⟨_, _, r.ballotCast rfl rfl (by decide) rfl⟩

theorem ballotDelegateX_weightRevert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd715⟩ := ballotDelegateX_decoded
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hreach
  obtain ⟨_, _, r⟩ := ballot_block_715_fallthrough (by rd_stack)
    (by
      rw [delegateHashMem_evm, delegateSenderKeccak_evm]
      change UInt256.sub ⟨0⟩ (delegateSenderWeightWord σ I) = _
      rw [hweight]; decide) rd715
  exact ballot_block_507 (by rd_stack) (ballot_block_739 (by rd_stack) r)

theorem delegateSenderPacked_evm (σ : AccountMap) (I : ExecutionEnv) :
    (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
      (fun ac => ac.storage.getD (delegateSenderSlot I + UInt256.ofNat 1) (⟨0⟩ : UInt256))) =
        delegateSenderPackedWord σ I := rfl

theorem ballotDelegateX_afterNotVoted {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨884⟩
      [delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateHashMem (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd810⟩ := ballotDelegateX_afterWeight
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hreach
  exact ballot_block_810_taken (by rd_stack)
    (by
      rw [delegateSenderPacked_evm]
      change UInt256.isZero (delegateSenderVotedByte σ I) ≠ _
      rw [hvoted]; decide) rd810

theorem ballotDelegateX_votedRevert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd810⟩ := ballotDelegateX_afterWeight
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hreach
  obtain ⟨_, _, r⟩ := ballot_block_810_fallthrough (by rd_stack)
    (by
      rw [delegateSenderPacked_evm]
      change UInt256.isZero (delegateSenderVotedByte σ I) = _
      exact isZero_eq_zero_of_ne hvoted) rd810
  exact ballot_block_507 (by rd_stack) (ballot_block_824 (by rd_stack) r)

theorem ballotDelegateX_selfRevert {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hself : delegateToWord I = delegateSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd884⟩ := ballotDelegateX_afterNotVoted
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hreach
  have r := ballot_block_884_fallthrough (by rd_stack)
    (by
      rw [ballot_addrMask, solcAddrMask_clean hcanon, hself]
      exact u256_sub_self (delegateSourceWord I)) rd884
  exact ballot_block_507 (by rd_stack) (ballot_block_901 (by rd_stack) r)

theorem ballotDelegateX_afterNotSelf {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨972⟩
      [delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateHashMem (delegateSourceWord I)) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd884⟩ := ballotDelegateX_afterNotVoted
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hreach
  exact ⟨_, _, ballot_block_884_taken (by rd_stack)
    (by
      rw [ballot_addrMask, solcAddrMask_clean hcanon]
      exact u256_sub_ne_zero_of_ne hnotself) rd884⟩

theorem ballotDelegateX_loopExit {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1134⟩
      [delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty σ k C := by
  obtain ⟨_, _, rd972⟩ := ballotDelegateX_afterNotSelf
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hnotself hreach
  exact ballotDelegateX_loopExitCore hcanon
    (delegateLoopHashMem_evm_first _ _ hcanon) hdelegate rd972

theorem ballotDelegateX_afterDelegateWeight {σ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1174⟩
      [delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1134⟩ := ballotDelegateX_loopExit
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hnotself hdelegate hreach
  have hgt :
      UInt256.gt (⟨1⟩ : UInt256) (delegateVoterWeightWord σ I (delegateToWord I)) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by
      change 1 ≤ (delegateVoterWeightWord σ I (delegateToWord I)).toNat
      have hnz : (delegateVoterWeightWord σ I (delegateToWord I)).toNat ≠ 0 := fun h0 =>
        hdelegateWeight (u256_inj h0)
      omega)
  obtain ⟨_, _, r⟩ := ballot_block_1134_taken (by rd_stack)
    (by
      rw [delegateLoopHashMem_evm_againR _ _ hcanon, delegateLoopKeccak_evm _ _ hcanon]
      change UInt256.isZero (UInt256.gt (⟨1⟩ : UInt256)
        (delegateVoterWeightWord σ I (delegateToWord I))) ≠ _
      rw [hgt]; decide) rd1134
  simp only [rd_block, delegateLoopHashMem_evm_againR _ _ hcanon,
    delegateLoopKeccak_evm _ _ hcanon] at r
  exact ⟨_, _, r.ballotCast rfl rfl (by decide) rfl⟩

theorem ballotDelegateX_delegateWeightRevert {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1134⟩ := ballotDelegateX_loopExit
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hnotself hdelegate hreach
  obtain ⟨_, _, r⟩ := ballot_block_1134_fallthrough (by rd_stack)
    (by
      rw [delegateLoopHashMem_evm_againR _ _ hcanon, delegateLoopKeccak_evm _ _ hcanon]
      change UInt256.isZero (UInt256.gt (⟨1⟩ : UInt256)
        (delegateVoterWeightWord σ I (delegateToWord I))) = _
      rw [hdelegateWeight]; decide) rd1134
  exact ballot_block_1171 (by rd_stack) r

/-- The sender packed-slot store at pc 1210: with write permission the cursor stays at pc 1174
    (the store is part of the generated `1174` blocks); without it the `SSTORE` halts. -/
theorem ballotDelegateX_afterSenderPackedStore {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1174⟩
      [delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty σ k C)
    ∨ (I.perm = false ∧ RDstatic fork ballotBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, rd1174⟩ := ballotDelegateX_afterDelegateWeight
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hnotself hdelegate hdelegateWeight hreach
  by_cases hp : I.perm = true
  · exact Or.inl ⟨hp, _, _, rd1174⟩
  · have hpf : I.perm = false := by simpa using hp
    obtain ⟨_, _, r⟩ := ballot_seg_1174_1210 (by rd_stack) rd1174
    simp only [rd_block] at r
    exact Or.inr ⟨hpf, r.sstoreStatic hpf
      ((Examples.Ballot.Bytecode.decodes_code (t := 1174) rfl).drop 27 1210 rfl).head
      (by rd_stack)⟩

theorem ballotDelegateX_delegateNotVotedBranch {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1285⟩
      [delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateAfterSenderMap σ I) k C := by
  obtain ⟨_, _, rd1174⟩ := permSplit_true hperm (ballotDelegateX_afterSenderPackedStore
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hnotself hdelegate hdelegateWeight hreach)
  obtain ⟨_, _, r⟩ := ballot_block_1174_taken (by rd_stack) hperm
    (by
      rw [delegateAfterSenderMap_evm]
      change UInt256.isZero
        (delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I)) ≠ _
      rw [hdelegateNotVoted]; decide) rd1174
  rw [delegateAfterSenderMap_evm] at r
  exact ⟨_, _, r⟩

theorem ballotDelegateX_delegateVotedBranch {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1222⟩
      [delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩, sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateAfterSenderMap σ I) k C := by
  obtain ⟨_, _, rd1174⟩ := permSplit_true hperm (ballotDelegateX_afterSenderPackedStore
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hcanon hweight hvoted hnotself hdelegate hdelegateWeight hreach)
  obtain ⟨_, _, r⟩ := ballot_block_1174_fallthrough (by rd_stack) hperm
    (by
      rw [delegateAfterSenderMap_evm]
      change UInt256.isZero
        (delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I)) = _
      exact isZero_eq_zero_of_ne hdelegateVoted) rd1174
  rw [delegateAfterSenderMap_evm] at r
  exact ⟨_, _, r⟩

theorem ballotDelegateX_delegateNotVotedToCheckedAdd {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1835⟩
      [delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I),
        delegateSenderWeightWord (delegateAfterSenderMap σ I) I, ⟨1304⟩, ⟨0⟩,
        delegateVoterSlot (delegateToWord I),
        delegateSenderWeightWord (delegateAfterSenderMap σ I) I,
        delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩,
        sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateAfterSenderMap σ I) k C := by
  obtain ⟨_, _, rd1285⟩ := ballotDelegateX_delegateNotVotedBranch
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
    hdelegateNotVoted hreach
  exact ballot_block_1285 (by rd_stack) rd1285

theorem ballotDelegateX_delegateNotVotedAfterCheckedAdd {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1304⟩
      [delegateSenderWeightWord (delegateAfterSenderMap σ I) I +
          delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I),
        ⟨0⟩, delegateVoterSlot (delegateToWord I),
        delegateSenderWeightWord (delegateAfterSenderMap σ I) I,
        delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩,
        sel]
      (delegateLoopHashMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateAfterSenderMap σ I) k C := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_delegateNotVotedToCheckedAdd
    (σ := σ) (A := A) (I := I) (g := g)
    (sel := sel) hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate
    hdelegateWeight hdelegateNotVoted hreach
  let target := delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)
  let addend := delegateSenderWeightWord (delegateAfterSenderMap σ I) I
  have hsumNat : (addend + target).toNat = addend.toNat + target.toNat := by
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt (by simpa [target, addend, Nat.add_comm] using hfit)
  have hgt : UInt256.gt target (addend + target) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsumNat]; omega)
  have r := ballot_block_1835_taken (by rd_stack)
    (by
      change UInt256.isZero (UInt256.gt target (addend + target)) ≠ _
      rw [hgt]; decide) rd1835
  exact ⟨_, _, ballot_block_1866 (by rd_stack) (by jump_dest) r⟩

theorem ballotDelegateX_delegateNotVotedSuccess {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork ballotBytecode g (initState σ g A I)
      (delegateFalseSuccessMap σ I) ByteArray.empty := by
  obtain ⟨_, _, rd1304⟩ := ballotDelegateX_delegateNotVotedAfterCheckedAdd
    (σ := σ) (A := A) (I := I) (g := g)
    (sel := sel) hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate
    hdelegateWeight hdelegateNotVoted hfit hreach
  obtain ⟨_, _, r⟩ := ballot_block_1304 (by rd_stack) hperm rd1304
  have hmap : sstoreAccountMap I.codeOwner (delegateAfterSenderMap σ I)
      (delegateVoterSlot (delegateToWord I))
      (delegateSenderWeightWord (delegateAfterSenderMap σ I) I +
        delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)) =
      delegateFalseSuccessMap σ I := by
    unfold delegateFalseSuccessMap delegateUpdatedVoterWeight
    rw [u256_add_comm]; rfl
  rw [hmap] at r
  exact ballot_block_156 (by rd_stack) (ballot_block_1310 (by rd_stack) (by jump_dest) r)

theorem ballotDelegateX_delegateNotVotedOverflow {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hover : UInt256.size ≤
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
        (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_delegateNotVotedToCheckedAdd
    (σ := σ) (A := A) (I := I) (g := g)
    (sel := sel) hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate
    hdelegateWeight hdelegateNotVoted hreach
  let target := delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)
  let addend := delegateSenderWeightWord (delegateAfterSenderMap σ I) I
  have hgt : UInt256.gt target (addend + target) = ⟨1⟩ := by
    exact u256_gt_add_right_of_overflow target addend (by simpa [target, addend] using hover)
  have r := ballot_block_1835_fallthrough (by rd_stack)
    (by
      change UInt256.isZero (UInt256.gt target (addend + target)) = _
      rw [hgt]; decide) rd1835
  exact RD.ballotPanic11Revert1847 r (by rd_stack)

theorem ballotDelegateX_delegateVotedOob {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound : ¬
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1222⟩ := ballotDelegateX_delegateVotedBranch
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
    hdelegateVoted hreach
  have hlt :
      UInt256.lt (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I))
        (delegateProposalsLengthWord σ I) = ⟨0⟩ :=
    ult_zero (Nat.le_of_not_gt hbound)
  obtain ⟨_, _, r⟩ := ballot_block_1222_fallthrough (by rd_stack)
    (by
      rw [show UInt256.ofNat 2 + delegateVoterSlot (delegateToWord I) =
        delegateVoterVoteSlot (delegateToWord I) from u256_add_comm _ _]
      change UInt256.lt (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I))
        (delegateProposalsLengthWord σ I) = _
      rw [hlt]; rfl) rd1222
  exact RD.ballotPanic32Revert1815 (ballot_block_1238 (by rd_stack) r) (by rd_stack)

theorem ballotDelegateX_delegateVotedToCheckedAdd {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1835⟩
      [delegateProposalCountWord σ I,
        delegateSenderWeightWord (delegateAfterSenderMap σ I) I, ⟨1274⟩, ⟨0⟩,
        delegateProposalCountSlot σ I,
        delegateSenderWeightWord (delegateAfterSenderMap σ I) I,
        delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩,
        sel]
      (delegateProposalBaseMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateAfterSenderMap σ I) k C := by
  obtain ⟨_, _, rd1222⟩ := ballotDelegateX_delegateVotedBranch
    (σ := σ) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
    hdelegateVoted hreach
  have hlt :
      UInt256.lt (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I))
        (delegateProposalsLengthWord σ I) = ⟨1⟩ :=
    ult_one hbound
  have hvs : UInt256.ofNat 2 + delegateVoterSlot (delegateToWord I) =
      delegateVoterVoteSlot (delegateToWord I) := u256_add_comm _ _
  obtain ⟨_, _, r1⟩ := ballot_block_1222_taken (by rd_stack)
    (by
      rw [hvs]
      change UInt256.lt (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I))
        (delegateProposalsLengthWord σ I) ≠ _
      rw [hlt]; decide) rd1222
  simp only [rd_block, hvs] at r1
  obtain ⟨_, _, r2⟩ := ballot_block_1245 (by rd_stack) r1
  simp only [rd_block, delegateProposalBaseMem_evm, delegateProposalBaseKeccak_evm] at r2
  exact ⟨_, _, r2.ballotCast rfl rfl (by decide) rfl⟩

theorem ballotDelegateX_delegateVotedAfterCheckedAdd {σ A I}
    {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hfit :
      (delegateProposalCountWord σ I).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨1274⟩
      [delegateSenderWeightWord (delegateAfterSenderMap σ I) I + delegateProposalCountWord σ I,
        ⟨0⟩, delegateProposalCountSlot σ I,
        delegateSenderWeightWord (delegateAfterSenderMap σ I) I,
        delegateVoterSlot (delegateToWord I), delegateSenderSlot I, delegateToWord I, ⟨156⟩,
        sel]
      (delegateProposalBaseMem (delegateToWord I) (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateAfterSenderMap σ I) k C := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_delegateVotedToCheckedAdd
    (σ := σ) (A := A) (I := I) (g := g)
    (sel := sel) hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate
    hdelegateWeight hdelegateVoted hbound hreach
  let target := delegateProposalCountWord σ I
  let addend := delegateSenderWeightWord (delegateAfterSenderMap σ I) I
  have hsumNat : (addend + target).toNat = addend.toNat + target.toNat := by
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt (by simpa [target, addend, Nat.add_comm] using hfit)
  have hgt : UInt256.gt target (addend + target) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsumNat]; omega)
  have r := ballot_block_1835_taken (by rd_stack)
    (by
      change UInt256.isZero (UInt256.gt target (addend + target)) ≠ _
      rw [hgt]; decide) rd1835
  exact ⟨_, _, ballot_block_1866 (by rd_stack) (by jump_dest) r⟩

theorem ballotDelegateX_delegateVotedSuccess {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hfit :
      (delegateProposalCountWord σ I).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork ballotBytecode g (initState σ g A I)
      (delegateTrueSuccessMap σ I) ByteArray.empty := by
  obtain ⟨_, _, rd1274⟩ := ballotDelegateX_delegateVotedAfterCheckedAdd
    (σ := σ) (A := A) (I := I) (g := g)
    (sel := sel) hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate
    hdelegateWeight hdelegateVoted hbound hfit hreach
  obtain ⟨_, _, r⟩ := ballot_block_1274 (by rd_stack) hperm rd1274
  have hmap : sstoreAccountMap I.codeOwner (delegateAfterSenderMap σ I)
      (delegateProposalCountSlot σ I)
      (delegateSenderWeightWord (delegateAfterSenderMap σ I) I + delegateProposalCountWord σ I) =
      delegateTrueSuccessMap σ I := by
    unfold delegateTrueSuccessMap delegateUpdatedProposalCount
    rw [u256_add_comm]; rfl
  rw [hmap] at r
  exact ballot_block_156 (by rd_stack) (ballot_block_1310 (by rd_stack) (by jump_dest) r)

theorem ballotDelegateX_delegateVotedOverflow {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hover : UInt256.size ≤
      (delegateProposalCountWord σ I).toNat +
        (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I g (initState σ g A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ballotBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_delegateVotedToCheckedAdd
    (σ := σ) (A := A) (I := I) (g := g)
    (sel := sel) hsz36 hsize hszhi hperm hcanon hweight hvoted hnotself hdelegate
    hdelegateWeight hdelegateVoted hbound hreach
  let target := delegateProposalCountWord σ I
  let addend := delegateSenderWeightWord (delegateAfterSenderMap σ I) I
  have hgt : UInt256.gt target (addend + target) = ⟨1⟩ := by
    exact u256_gt_add_right_of_overflow target addend (by simpa [target, addend] using hover)
  have r := ballot_block_1835_fallthrough (by rd_stack)
    (by
      change UInt256.isZero (UInt256.gt target (addend + target)) = _
      rw [hgt]; decide) rd1835
  exact RD.ballotPanic11Revert1847 r (by rd_stack)

theorem ballotDelegateSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ballotDispatch_delegate {cd : ByteArray}
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some delegateTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [voteTransition, proposalsGetter, chairpersonGetter])
    (post := [winningProposalTransition, giveRightToVoteTransition, votersGetter,
      winnerNameTransition])
    rfl rfl ?_ (by rw [selectorOf, ballotDelegateSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, ballotVoteSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotProposalsSelectorBytes, hcd]; decide
  · rw [selectorOf, ballotChairpersonSelectorBytes, hcd]; decide

theorem ballotDelegateWeightRevertEquiv
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hbody := ballotDelegateBodyReverts_weight (fork := fork)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      have hweightStele : delegateSenderWeightWord σ I = ⟨0⟩ := by
        exact hweight
      simpa [delegateSenderWeightWord, delegateSenderSlot, initState] using! hweightStele)
  exact (ballotDelegateX_weightRevert (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hcanon hweight hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateVotedRevertEquiv
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hbody := ballotDelegateBodyReverts_voted (fork := fork)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
        exact hweight
      simpa [delegateSenderWeightWord, delegateSenderSlot, initState] using! hweightStele)
    (by
      have hvotedStele : delegateSenderVotedByte σ I ≠ ⟨0⟩ := by
        exact hvoted
      intro hz
      apply hvotedStele
      have hcomm :
          UInt256.land ⟨255⟩ (delegateSenderPackedWord σ I) =
            UInt256.land (delegateSenderPackedWord σ I) ⟨255⟩ :=
        u256_land_comm ⟨255⟩ (delegateSenderPackedWord σ I)
      change UInt256.land ⟨255⟩ (delegateSenderPackedWord σ I) = ⟨0⟩
      rw [hcomm]
      simpa [delegateSenderPackedWord, delegateSenderPackedSlot, delegateSenderSlot, initState]
        using! hz)
  exact (ballotDelegateX_votedRevert (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hcanon hweight hvoted hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateSelfRevertEquiv
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hself : delegateToWord I = delegateSourceWord I)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hbody := ballotDelegateBodyReverts_self (fork := fork)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
        exact hweight
      simpa [delegateSenderWeightWord, delegateSenderSlot, initState] using! hweightStele)
    (by
      have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
        exact hvoted
      change UInt256.land (delegateSenderPackedWord σ I) ⟨255⟩ = ⟨0⟩
      rw [u256_land_comm (delegateSenderPackedWord σ I) ⟨255⟩]
      exact hvotedStele)
    hself
  exact (ballotDelegateX_selfRevert (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hcanon hweight hvoted hself hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateDelegateWeightRevertEquiv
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
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) = ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hbody := ballotDelegateBodyReverts_delegateWeight (fork := fork)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by
      rw [delegateSenderWeightCurrent_init]
      exact hweight)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
  exact (ballotDelegateX_delegateWeightRevert (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hcanon hweight hvoted hnotself hdelegate hdelegateWeight hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

/-- Static mode (no delegation chain): both sides halt at the packed sender write. -/
theorem ballotDelegateStaticEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hpf : I.perm = false)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hbody := ballotDelegateBodyStatic (fork := fork)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by rw [delegateSenderWeightCurrent_init]; exact hweight)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
    (by simp only [initState]; exact hpf)
  exact (permSplit_false hpf (ballotDelegateX_afterSenderPackedStore (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hcanon hweight hvoted hnotself hdelegate hdelegateWeight hreach))
    |>.reEquivStaticHalt hcode hd hdec hbody

theorem ballotDelegateNotVotedSuccessEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hafter : delegateAfterSenderMap σ I = delegateAfterSenderMap σ I := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hfitStele :
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size := by
    exact hfit
  have hbody := ballotDelegateBodyReturns_notVoted (fork := fork) (hperm := by assumption)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by rw [delegateSenderWeightCurrent_init]; exact hweightStele)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
    (by
      rw [delegateVoterVotedByteCurrent_afterSenderState_init]
      exact hdelegateNotVoted)
    (by
      rw [delegateVoterWeightCurrent_afterSenderState_init,
        delegateSenderWeightCurrent_afterSenderState_init]
      exact hfitStele)
  exact (ballotDelegateX_delegateNotVotedSuccess (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
      hdelegateNotVoted hfit hreach)
    |>.reEquivExecutionGen hcode hd hdec hbody
      (delegateFalseSuccessState_accountMap_eq_init
        (σ := σ)         (A := A) (I := I) (g := Sat256.ofUInt256 g))
      (returnEquiv.fallthrough rfl rfl (by
        simp [delegateTransition, encodeReturnValues?, encodeABIValues?,
          encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))

theorem ballotDelegateVotedSuccessEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hfit :
      (delegateProposalCountWord σ I).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hafter : delegateAfterSenderMap σ I = delegateAfterSenderMap σ I := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hboundStele :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat := hbound
  have hfitStele :
      (delegateProposalCountWord σ I).toNat +
          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
        UInt256.size := hfit
  have hbody := ballotDelegateBodyReturns_voted (fork := fork) (hperm := by assumption)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by rw [delegateSenderWeightCurrent_init]; exact hweightStele)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
    (by
      rw [delegateVoterVotedByteCurrent_afterSenderState_init]
      exact hdelegateVoted)
    (by
      rw [delegateVoterVoteCurrent_afterSenderState_init,
        delegateProposalsLengthCurrent_afterSenderState_init]
      exact hboundStele)
    (by
      rw [delegateProposalCountCurrent_init,
        delegateSenderWeightCurrent_afterSenderState_init]
      exact hfitStele)
  exact (ballotDelegateX_delegateVotedSuccess (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
      hdelegateVoted hbound hfit hreach)
    |>.reEquivExecutionGen hcode hd hdec hbody
      (delegateTrueSuccessState_accountMap_eq_init
        (σ := σ)         (A := A) (I := I) (g := Sat256.ofUInt256 g))
      (returnEquiv.fallthrough rfl rfl (by
        simp [delegateTransition, encodeReturnValues?, encodeABIValues?,
          encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))

theorem ballotDelegateNotVotedOverflowEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) = ⟨0⟩)
    (hover : UInt256.size ≤
      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat +
        (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hafter : delegateAfterSenderMap σ I = delegateAfterSenderMap σ I := rfl
  have hbody := ballotDelegateBodyReverts_notVotedOverflow (fork := fork) (hperm := by assumption)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by
      rw [delegateSenderWeightCurrent_init]
      exact hweight)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
    (by
      rw [delegateVoterVotedByteCurrent_afterSenderState_init]
      exact hdelegateNotVoted)
    (by
      rw [delegateVoterWeightCurrent_afterSenderState_init,
        delegateSenderWeightCurrent_afterSenderState_init]
      exact hover)
  exact (ballotDelegateX_delegateNotVotedOverflow (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
      hdelegateNotVoted hover hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateVotedOobEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound : ¬
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hafter : delegateAfterSenderMap σ I = delegateAfterSenderMap σ I := rfl
  have hbody := ballotDelegateBodyReverts_votedOob (fork := fork) (hperm := by assumption)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by
      rw [delegateSenderWeightCurrent_init]
      exact hweight)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
    (by
      rw [delegateVoterVotedByteCurrent_afterSenderState_init]
      exact hdelegateVoted)
    (by
      rw [delegateVoterVoteCurrent_afterSenderState_init,
        delegateProposalsLengthCurrent_afterSenderState_init]
      exact hbound)
  exact (ballotDelegateX_delegateVotedOob (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
      hdelegateVoted hbound hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateVotedOverflowEquiv
    {σ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hdelegate : delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩)
    (hdelegateWeight : delegateVoterWeightWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateAfterSenderMap σ I) I (delegateToWord I) ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I (delegateToWord I)).toNat <
        (delegateProposalsLengthWord σ I).toNat)
    (hover : UInt256.size ≤
      (delegateProposalCountWord σ I).toNat +
        (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanon
  have hafter : delegateAfterSenderMap σ I = delegateAfterSenderMap σ I := rfl
  have hbody := ballotDelegateBodyReverts_votedOverflow (fork := fork) (hperm := by assumption)
    (initState σ (Sat256.ofUInt256 g) A I) I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanon
    (by
      rw [delegateSenderWeightCurrent_init]
      exact hweight)
    (by
      rw [delegateSenderVotedByteCurrent_init]
      exact hvoted)
    hnotself
    (by
      rw [delegateVoterDelegateWordCurrent_init]
      exact hdelegate)
    (by
      rw [delegateVoterWeightCurrent_init]
      exact hdelegateWeight)
    (by
      rw [delegateVoterVotedByteCurrent_afterSenderState_init]
      exact hdelegateVoted)
    (by
      rw [delegateVoterVoteCurrent_afterSenderState_init,
        delegateProposalsLengthCurrent_afterSenderState_init]
      exact hbound)
    (by
      rw [delegateProposalCountCurrent_init,
        delegateSenderWeightCurrent_afterSenderState_init]
      exact hover)
  exact (ballotDelegateX_delegateVotedOverflow (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hcanon hweight hvoted hnotself hdelegate hdelegateWeight
      hdelegateVoted hbound hover hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateDecodeShortEquiv
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hsz4 := ballotDelegateSelector_size hsel
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_none_short (I := I) hsz4 hshort
  exact (ballotDelegateX_decodeRevert_short (g := Sat256.ofUInt256 g)
      hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hd hdec

theorem ballotDelegateDecodeHugeEquiv
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_none_huge (I := I) hbig
  exact (ballotDelegateX_decodeRevert_huge (g := Sat256.ofUInt256 g) hsize hbig hreach)
    |>.reEquivDecodingFailed hcode hd hdec

theorem ballotDelegateDecodeNoncanonEquiv
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (delegateToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_none_noncanon (I := I) hsz36 hbig hnc
  have hclean :
      UInt256.eq (delegateToWord I) (UInt256.land (delegateToWord I) solcAddrMask) = ⟨0⟩ :=
    uInt256_eq_zero_of_ne (fun he => hnc (solcAddrCanonical_of_clean he))
  exact (ballotDelegateX_decodeRevert_noncanon (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hclean hreach)
    |>.reEquivDecodingFailed hcode hd hdec

theorem ballotDelegateBodyCoreFrontier
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsuccess :
      36 ≤ I.calldata.size →
      I.calldata.size < 2 ^ 255 + 4 →
      (delegateToWord I).toNat < EVM.addressModulus →
      delegateSenderWeightWord σ I ≠ ⟨0⟩ →
      delegateSenderVotedByte σ I = ⟨0⟩ →
      delegateToWord I ≠ delegateSourceWord I →
      delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩ →
      runtimeRefinementFor fork ballotConfig ballotContract
        σ g A I) :
    runtimeRefinementFor fork ballotConfig ballotContract
      σ g A I := by
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanon : (delegateToWord I).toNat < EVM.addressModulus
      · by_cases hweight : delegateSenderWeightWord σ I = ⟨0⟩
        · exact ballotDelegateWeightRevertEquiv hcode hsize hwv hsel hsz36 hbig hcanon hweight
            hreach
        · by_cases hvoted : delegateSenderVotedByte σ I = ⟨0⟩
          · by_cases hself : delegateToWord I = delegateSourceWord I
            · exact ballotDelegateSelfRevertEquiv hcode hsize hwv hsel hsz36 hbig hcanon hweight
                hvoted hself hreach
            · by_cases hdelegate :
                delegateVoterDelegateWord σ I (delegateToWord I) = ⟨0⟩
              · by_cases hdelegateWeight :
                  delegateVoterWeightWord σ I (delegateToWord I) = ⟨0⟩
                · exact ballotDelegateDelegateWeightRevertEquiv hcode hsize hwv hsel hsz36 hbig
                    hcanon hweight hvoted hself hdelegate hdelegateWeight hreach
                · by_cases hperm : I.perm = true
                  swap
                  · exact ballotDelegateStaticEquiv hcode hsize hwv (by simpa using hperm) hsel
                      hsz36 hbig hcanon hweight hvoted hself hdelegate hdelegateWeight hreach
                  by_cases hdelegateNotVoted :
                    delegateVoterVotedByte (delegateAfterSenderMap σ I) I
                      (delegateToWord I) = ⟨0⟩
                  · by_cases hfit :
                      (delegateVoterWeightWord (delegateAfterSenderMap σ I) I
                          (delegateToWord I)).toNat +
                          (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
                        UInt256.size
                    · exact ballotDelegateNotVotedSuccessEquiv hcode hsize hwv hperm hsel
                        hsz36 hbig hcanon hweight hvoted hself hdelegate hdelegateWeight
                        hdelegateNotVoted hfit hreach
                    · have hover :
                        UInt256.size ≤
                          (delegateVoterWeightWord (delegateAfterSenderMap σ I) I
                              (delegateToWord I)).toNat +
                            (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat := by
                        omega
                      exact ballotDelegateNotVotedOverflowEquiv hcode hsize hwv hperm hsel
                        hsz36 hbig hcanon hweight hvoted hself hdelegate hdelegateWeight
                        hdelegateNotVoted hover hreach
                  · by_cases hbound :
                      (delegateVoterVoteWord (delegateAfterSenderMap σ I) I
                          (delegateToWord I)).toNat <
                        (delegateProposalsLengthWord σ I).toNat
                    · by_cases hfit :
                        (delegateProposalCountWord σ I).toNat +
                            (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat <
                          UInt256.size
                      · exact ballotDelegateVotedSuccessEquiv hcode hsize hwv hperm hsel hsz36
                          hbig hcanon hweight hvoted hself hdelegate hdelegateWeight
                          hdelegateNotVoted hbound hfit hreach
                      · have hover :
                          UInt256.size ≤
                            (delegateProposalCountWord σ I).toNat +
                              (delegateSenderWeightWord (delegateAfterSenderMap σ I) I).toNat := by
                          omega
                        exact ballotDelegateVotedOverflowEquiv hcode hsize hwv hperm hsel hsz36
                          hbig hcanon hweight hvoted hself hdelegate hdelegateWeight
                          hdelegateNotVoted hbound hover hreach
                    · exact ballotDelegateVotedOobEquiv hcode hsize hwv hperm hsel hsz36 hbig
                        hcanon hweight hvoted hself hdelegate hdelegateWeight hdelegateNotVoted
                        hbound hreach
              · exact hsuccess hsz36 hbig hcanon hweight hvoted hself hdelegate
          · exact ballotDelegateVotedRevertEquiv hcode hsize hwv hsel hsz36 hbig hcanon hweight
              hvoted hreach
      · exact ballotDelegateDecodeNoncanonEquiv hcode hsize hsel hsz36 hbig hcanon hreach
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      exact ballotDelegateDecodeHugeEquiv hcode hsize hsel hbigge hreach
  · have hshort : I.calldata.size < 36 := by omega
    exact ballotDelegateDecodeShortEquiv hcode hsize hsel hshort hreach

end Ballot
