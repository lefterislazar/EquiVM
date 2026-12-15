import Reasoning.PackedStorage
import Reasoning.WordArithmetic
import Examples.BlindAuction.Reveal.Common
import Examples.BlindAuction.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 800000
namespace BlindAuction

def scratch_placeBidStore (bidder : AccountAddress) (value : UInt256) : Store :=
  ((∅ : Store).insert "value" (.int (Int.ofNat value.toNat))).insert "bidder" (.address bidder)

def scratch_placeBidAfterPending (evm : EVM.State) (oldAddr : AccountAddress)
    (sum : UInt256) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (pendingReturnsSlot (.address oldAddr)) sum

def scratch_placeBidAfterHigh (evm : EVM.State) (value : UInt256) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨6⟩ value

def scratch_placeBidAfterBidder (evm : EVM.State) (bidder : AccountAddress) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨5⟩
    (Reasoning.Theory.setAddressOffset0Word
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩)
      (UInt256.ofNat bidder.val))


theorem scratch_placeBidStore_value (bidder : AccountAddress) (value : UInt256) :
    (scratch_placeBidStore bidder value).get? "value" =
      some (.int (Int.ofNat value.toNat)) := by
  unfold scratch_placeBidStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem scratch_placeBidStore_bidder (bidder : AccountAddress) (value : UInt256) :
    (scratch_placeBidStore bidder value).get? "bidder" = some (.address bidder) := by
  unfold scratch_placeBidStore
  exact store_get_self _ _ _

theorem scratch_placeBidStore_base_none (bidder : AccountAddress) (value : UInt256)
    {name : Ident} (hname : name ≠ "value") (hname' : name ≠ "bidder") :
    (scratch_placeBidStore bidder value).get? name = none := by
  unfold scratch_placeBidStore
  rw [store_get_ne]
  · rw [store_get_ne]
    · simp
    · simp [beq_eq_false_iff_ne]
      exact fun h => hname h.symm
  · simp [beq_eq_false_iff_ne]
    exact fun h => hname' h.symm

theorem scratch_placeBid_lookup :
    lookupCallable? blindAuctionContract "placeBid" = some placeBidFn.toCallable := by
  rfl

theorem scratch_placeBid_bind (bidder : AccountAddress) (value : UInt256) :
    bindParams? placeBidFn.params [.address bidder, .int (Int.ofNat value.toNat)] =
      some (scratch_placeBidStore bidder value) := by
  rfl

theorem scratch_blindAuctionStorageLocStore_address_offset0 (evm : EVM.State)
    (slot addr : UInt256) (hcanon : addr.toNat < EVM.addressModulus) :
    storageLocStore evm (blindAuctionAddrLoc slot)
        (.address (AccountAddress.ofNat addr.toNat)) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (Reasoning.Theory.setAddressOffset0Word
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) addr)) := by
  simpa [blindAuctionAddrLoc, SimpleAuction.simpleAuctionAddrLoc] using!
    Reasoning.Theory.storageLocStore_address_offset0 evm slot addr hcanon

theorem scratch_eval_placeBid_highestBid
    (evm : EVM.State) (bidder : AccountAddress) (value high : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.storage highestBidRef) = .ok (.int (Int.ofNat high.toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (cfg := blindAuctionConfig)
    (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm := evm)
    (slot := highestBidRef)
    (er := { base := "highestBid", steps := [] })
    (t := .int uint256Int)
    (loc := blindAuctionUint256Loc ⟨6⟩)]
  · erw [storageLocLoad_uint256, hhigh]
  · exact scratch_placeBidStore_base_none bidder value (by decide) (by decide)
  · simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
  · simp [storageTypeAt?, blindAuctionContract, storageDecls, highestBidRef, uint256St]
  · exact blindAuctionConfig_storage_highestBid

theorem scratch_eval_placeBid_value_le_highestBid_true
    (evm : EVM.State) (bidder : AccountAddress) (value high : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hle : value.toNat ≤ high.toNat) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.binary .le (.var "value") (.storage highestBidRef)) = .ok (.bool true) := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_var_int evm (scratch_placeBidStore bidder value) "value"
    (Int.ofNat value.toNat) (scratch_placeBidStore_value bidder value), EvalResult.bind, bind]
  rw [scratch_eval_placeBid_highestBid evm bidder value high hhigh]
  simp [evalBinaryOp?, hle]
  all_goals decide

theorem scratch_eval_placeBid_value_le_highestBid_false
    (evm : EVM.State) (bidder : AccountAddress) (value high : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hlt : high.toNat < value.toNat) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.binary .le (.var "value") (.storage highestBidRef)) = .ok (.bool false) := by
  rw [evalExpr?]
  simp only [evalExpr_reveal_var_int evm (scratch_placeBidStore bidder value) "value"
    (Int.ofNat value.toNat) (scratch_placeBidStore_value bidder value), EvalResult.bind, bind]
  rw [scratch_eval_placeBid_highestBid evm bidder value high hhigh]
  have hltInt : (Int.ofNat high.toNat) < Int.ofNat value.toNat := Int.ofNat_lt.mpr hlt
  have hnot : ¬ Int.ofNat value.toNat ≤ Int.ofNat high.toNat := not_le_of_gt hltInt
  simp [evalBinaryOp?, hnot, hlt]
  all_goals decide

theorem scratch_eval_placeBid_highestBidder
    (evm : EVM.State) (bidder : AccountAddress) (value old : UInt256)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.storage highestBidderRef) =
        .ok (.address (AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (cfg := blindAuctionConfig)
    (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm := evm)
    (slot := highestBidderRef)
    (er := { base := "highestBidder", steps := [] })
    (t := .address)
    (loc := blindAuctionAddrLoc ⟨5⟩)]
  · erw [storageLocLoad_address_offset0, hold]
  · exact scratch_placeBidStore_base_none bidder value (by decide) (by decide)
  · simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind, pure, bind]
  · simp [storageTypeAt?, blindAuctionContract, storageDecls, highestBidderRef, addrSt]
  · exact blindAuctionConfig_storage_highestBidder

theorem scratch_eval_placeBid_highestBidder_ne_zero_false
    (evm : EVM.State) (bidder : AccountAddress) (value old : UInt256)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (hzero : UInt256.land old solcAddrMask = ⟨0⟩) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.binary .ne (.storage highestBidderRef) zeroAddr) = .ok (.bool false) := by
  rw [evalExpr?]
  simp only [scratch_eval_placeBid_highestBidder evm bidder value old hold,
    EvalResult.bind, bind]
  simp [zeroAddr, addrSt, evalExpr?, hzero, evalBinaryOp?, castValue?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, AccountAddress.ofNat]
  all_goals decide

theorem scratch_eval_placeBid_highestBidder_ne_zero_true
    (evm : EVM.State) (bidder : AccountAddress) (value old : UInt256)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (hnonzero : UInt256.land old solcAddrMask ≠ ⟨0⟩) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.binary .ne (.storage highestBidderRef) zeroAddr) = .ok (.bool true) := by
  rw [evalExpr?]
  simp only [scratch_eval_placeBid_highestBidder evm bidder value old hold,
    EvalResult.bind, bind]
  by_cases haddr :
      AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat = (0 : AccountAddress)
  · exfalso
    apply hnonzero
    apply u256_inj
    have hcanon := solcAddrMask_result_canonical old
    have hmod : (UInt256.land old solcAddrMask).toNat % AccountAddress.size =
        (UInt256.land old solcAddrMask).toNat := by
      apply Nat.mod_eq_of_lt
      simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon
    have hnat := congrArg Fin.val haddr
    simp [AccountAddress.ofNat, hmod] at hnat
    exact hnat
  · have hnotdiv : ¬ AccountAddress.size ∣ (UInt256.land old solcAddrMask).toNat := by
      intro hdiv
      have hcanon := solcAddrMask_result_canonical old
      have hltSize : (UInt256.land old solcAddrMask).toNat < AccountAddress.size := by
        simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon
      obtain ⟨k, hk⟩ := hdiv
      cases k with
      | zero =>
          apply hnonzero
          apply u256_inj
          simp [hk]
      | succ k =>
          have hle : AccountAddress.size ≤ (UInt256.land old solcAddrMask).toNat := by
            rw [hk]
            nlinarith [show 0 < AccountAddress.size by decide]
          omega
    simp [zeroAddr, addrSt, evalExpr?, evalBinaryOp?, castValue?, EvalResult.ofOption,
      EvalResult.bind, bind, pure, AccountAddress.ofNat, haddr, hnotdiv]
    all_goals decide
  all_goals decide

theorem scratch_evalStorageRef_placeBid_pendingReturns
    (evm : EVM.State) (bidder oldAddr : AccountAddress) (value old : UInt256)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat) :
    evalStorageRef blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (pendingReturnsRef (.storage highestBidderRef)) =
    .ok { base := "pendingReturns", steps := [.mindex (.address oldAddr)] } := by
  subst oldAddr
  simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, pendingReturnsRef,
    scratch_eval_placeBid_highestBidder evm bidder value old hold, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, pure, bind]

theorem scratch_eval_placeBid_pendingReturns
    (evm : EVM.State) (bidder oldAddr : AccountAddress) (value old pending : UInt256)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)
    (hpending : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (pendingReturnsSlot (.address oldAddr)) = pending) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (.storage (pendingReturnsRef (.storage highestBidderRef))) =
        .ok (.int (Int.ofNat pending.toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (cfg := blindAuctionConfig)
    (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm := evm)
    (slot := pendingReturnsRef (.storage highestBidderRef))
    (er := { base := "pendingReturns", steps := [.mindex (.address oldAddr)] })
    (t := .int uint256Int)
    (loc := blindAuctionUint256Loc (pendingReturnsSlot (.address oldAddr)))]
  · erw [storageLocLoad_uint256, hpending]
  · exact scratch_placeBidStore_base_none bidder value (by decide) (by decide)
  · exact scratch_evalStorageRef_placeBid_pendingReturns evm bidder oldAddr value old hold holdAddr
  · simp [storageTypeAt?, blindAuctionContract, storageDecls, storageTypeStep?,
      pendingReturnsRef, uint256St]
  · exact blindAuctionConfig_storage_pendingReturns (.address oldAddr)

theorem scratch_eval_placeBid_pending_add
    (evm : EVM.State) (bidder oldAddr : AccountAddress) (value old high pending : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)
    (hpending : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (pendingReturnsSlot (.address oldAddr)) = pending)
    (hsum : pending.toNat + high.toNat < UInt256.size) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (u256 (.binary .add (.storage (pendingReturnsRef (.storage highestBidderRef)))
        (.storage highestBidRef))) =
        .ok (.int (Int.ofNat (pending.toNat + high.toNat))) := by
  unfold u256
  rw [evalExpr?]
  rw [evalExpr?]
  simp only [scratch_eval_placeBid_pendingReturns evm bidder oldAddr value old pending hold
      holdAddr hpending,
    scratch_eval_placeBid_highestBid evm bidder value high hhigh,
    EvalResult.bind, bind]
  simp [evalBinaryOp?]
  have hnonneg : ¬ (((pending.toNat : Int) + (high.toNat : Int)) < 0) := by
    exact not_lt_of_ge (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hlt : ¬ ((2 : Int) ^ 256 ≤ (pending.toNat : Int) + (high.toNat : Int)) := by
    norm_num [UInt256.size] at hsum ⊢
    omega
  have hif :
      ¬ ((pending.toNat : Int) + (high.toNat : Int) < 0 ∨
        (2 : Int) ^ 256 ≤ (pending.toNat : Int) + (high.toNat : Int)) := by
    intro hcond
    rcases hcond with hneg | hge
    · exact hnonneg hneg
    · apply hlt
      norm_num at hge ⊢
      exact hge
  simp only [uint256Int]
  rw [if_neg hif]
  rfl
  all_goals decide

theorem scratch_eval_placeBid_pending_add_revert
    (evm : EVM.State) (bidder oldAddr : AccountAddress) (value old high pending : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)
    (hpending : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (pendingReturnsSlot (.address oldAddr)) = pending)
    (hover : UInt256.size ≤ pending.toNat + high.toNat) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      (u256 (.binary .add (.storage (pendingReturnsRef (.storage highestBidderRef)))
        (.storage highestBidRef))) = .revert := by
  unfold u256
  rw [evalExpr?]
  rw [evalExpr?]
  simp only [scratch_eval_placeBid_pendingReturns evm bidder oldAddr value old pending hold
      holdAddr hpending,
    scratch_eval_placeBid_highestBid evm bidder value high hhigh,
    EvalResult.bind, bind]
  simp [evalBinaryOp?]
  have hnonneg : ¬ (((pending.toNat : Int) + (high.toNat : Int)) < 0) := by
    exact not_lt_of_ge (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hge : (2 : Int) ^ 256 ≤ (pending.toNat : Int) + (high.toNat : Int) := by
    norm_num [UInt256.size] at hover ⊢
    omega
  have hif :
      (pending.toNat : Int) + (high.toNat : Int) < 0 ∨
        (2 : Int) ^ 256 ≤ (pending.toNat : Int) + (high.toNat : Int) := by
    right
    norm_num at hge ⊢
    exact hge
  simp only [uint256Int]
  rw [if_pos hif]
  all_goals decide

theorem scratch_assign_placeBid_pendingReturns
    (evm : EVM.State) (bidder oldAddr : AccountAddress)
    (value old pending high : UInt256)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)
    (hsum : pending.toNat + high.toNat < UInt256.size) :
    assignStorageRef? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      .storage (pendingReturnsRef (.storage highestBidderRef))
      (.int (Int.ofNat (pending.toNat + high.toNat))) =
    .ok ({ contract := blindAuctionContract, locals := scratch_placeBidStore bidder value },
      scratch_placeBidAfterPending evm oldAddr (UInt256.ofNat (pending.toNat + high.toNat))) := by
  unfold scratch_placeBidAfterPending
  have hsumToNat : (UInt256.ofNat (pending.toNat + high.toNat)).toNat =
      pending.toNat + high.toNat := UInt256.toNat_ofNat_of_lt hsum
  exact assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩)
    (cfg := blindAuctionConfig)
    (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm := evm)
    (evm' := Stele.EVM.storageStore evm evm.executionEnv.codeOwner
      (pendingReturnsSlot (.address oldAddr)) (UInt256.ofNat (pending.toNat + high.toNat)))
    (slot := pendingReturnsRef (.storage highestBidderRef))
    (er := { base := "pendingReturns", steps := [.mindex (.address oldAddr)] })
    (ty := uint256St)
    (loc := blindAuctionUint256Loc (pendingReturnsSlot (.address oldAddr)))
    (n := Int.ofNat (pending.toNat + high.toNat))
    (scratch_placeBidStore_base_none bidder value (by decide) (by decide))
    (scratch_evalStorageRef_placeBid_pendingReturns evm bidder oldAddr value old hold holdAddr)
    (by simp [storageTypeAt?, blindAuctionContract, storageDecls, storageTypeStep?, pendingReturnsRef])
    (blindAuctionConfig_storage_pendingReturns (.address oldAddr))
    (by
      simpa [hsumToNat] using
        blindAuctionStorageLocStore_uint256_natCast evm
          (pendingReturnsSlot (.address oldAddr))
          (UInt256.ofNat (pending.toNat + high.toNat)))

theorem scratch_assign_placeBid_highestBid
    (evm : EVM.State) (bidder : AccountAddress) (value : UInt256) :
    assignStorageRef? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      .storage highestBidRef (.int (Int.ofNat value.toNat)) =
    .ok ({ contract := blindAuctionContract, locals := scratch_placeBidStore bidder value },
      scratch_placeBidAfterHigh evm value) := by
  unfold scratch_placeBidAfterHigh
  exact assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩)
    (cfg := blindAuctionConfig)
    (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm := evm)
    (evm' := Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨6⟩ value)
    (slot := highestBidRef)
    (er := { base := "highestBid", steps := [] })
    (ty := uint256St)
    (loc := blindAuctionUint256Loc ⟨6⟩)
    (n := Int.ofNat value.toNat)
    (scratch_placeBidStore_base_none bidder value (by decide) (by decide))
    (by simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, blindAuctionContract, storageDecls, highestBidRef])
    (blindAuctionConfig_storage_highestBid)
    (blindAuctionStorageLocStore_uint256_natCast evm ⟨6⟩ value)

theorem scratch_assign_placeBid_highestBidder
    (evm : EVM.State) (bidder : AccountAddress) (value : UInt256) :
    assignStorageRef? blindAuctionConfig
      { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
      .storage highestBidderRef (.address bidder) =
    .ok ({ contract := blindAuctionContract, locals := scratch_placeBidStore bidder value },
      scratch_placeBidAfterBidder evm bidder) := by
  unfold scratch_placeBidAfterBidder
  have haddrOfNat : AccountAddress.ofNat (UInt256.ofNat bidder.val).toNat = bidder := by
    apply Fin.ext
    rw [UInt256.toNat_ofNat_of_lt
      (lt_of_lt_of_le bidder.isLt (by decide : AccountAddress.size ≤ UInt256.size))]
    simp [AccountAddress.ofNat, Nat.mod_eq_of_lt bidder.isLt]
  have hstore :
      storageLocStore evm (blindAuctionAddrLoc ⟨5⟩) (.address bidder) =
        some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨5⟩
          (Reasoning.Theory.setAddressOffset0Word
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩)
            (UInt256.ofNat bidder.val))) := by
    simpa [haddrOfNat] using
      scratch_blindAuctionStorageLocStore_address_offset0 evm ⟨5⟩ (UInt256.ofNat bidder.val)
        (addressWord_canonical bidder)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩)
    (cfg := blindAuctionConfig)
    (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm := evm)
    (evm' := Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨5⟩
      (Reasoning.Theory.setAddressOffset0Word
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩) (UInt256.ofNat bidder.val)))
    (slot := highestBidderRef)
    (er := { base := "highestBidder", steps := [] })
    (ty := addrSt)
    (loc := blindAuctionAddrLoc ⟨5⟩)
    (value := .address bidder)
    (scratch_placeBidStore_base_none bidder value (by decide) (by decide))
    (by simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, blindAuctionContract, storageDecls, highestBidderRef, addrSt])
    (blindAuctionConfig_storage_highestBidder)
    hstore

theorem scratch_blindAuctionPlaceBidBodyReturns_false
    (evm : EVM.State) (bidder : AccountAddress) (value high : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hle : value.toNat ≤ high.toNat) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm
      (scratch_placeBidStore bidder value) placeBidFn.body
      (.returned { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value }
        evm (some [(.bool false)])) := by
  refine ExecFuncBody.execBlockRet ?_
  unfold placeBidFn
  refine ExecBlock.consReturn ?_
  refine ExecStmt.iteTrue ?_ ?_
  · exact scratch_eval_placeBid_value_le_highestBid_true evm bidder value high hhigh hle
  · exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

theorem scratch_blindAuctionPlaceBidBodyReturns_true_zero
    (evm : EVM.State) (bidder : AccountAddress) (value high old : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (hlt : high.toNat < value.toNat)
    (hzero : UInt256.land old solcAddrMask = ⟨0⟩)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm
      (scratch_placeBidStore bidder value) placeBidFn.body
      (.returned { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value }
        (scratch_placeBidAfterBidder (scratch_placeBidAfterHigh evm value) bidder)
        (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  unfold placeBidFn
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
    [ .ite (.binary .le (.var "value") (.storage highestBidRef))
        [ .return [(.boolLit false)] ] [],
      .ite (.binary .ne (.storage highestBidderRef) zeroAddr)
        [ .assign .storage (pendingReturnsRef (.storage highestBidderRef))
            (u256 (.binary .add
              (.storage (pendingReturnsRef (.storage highestBidderRef)))
              (.storage highestBidRef))) ] [],
      .assign .storage highestBidRef (.var "value"),
      .assign .storage highestBidderRef (.var "bidder"),
      .return [(.boolLit true)] ]
    (.returned { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value }
      (scratch_placeBidAfterBidder (scratch_placeBidAfterHigh evm value) bidder)
      (some [(.bool true)]))
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := evm) ?_ ?_
  · exact ExecStmt.iteFalse
      (scratch_eval_placeBid_value_le_highestBid_false evm bidder value high hhigh hlt)
      ExecBlock.nil
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := evm) ?_ ?_
  · exact ExecStmt.iteFalse
      (scratch_eval_placeBid_highestBidder_ne_zero_false evm bidder value old hold hzero)
      ExecBlock.nil
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := scratch_placeBidAfterHigh evm value) ?_ ?_
  · exact ExecStmt.assign
      (hperm := Or.inr (by simpa [scratch_placeBidAfterHigh, scratch_placeBidAfterPending] using hperm))
      (evalExpr_reveal_var_int evm (scratch_placeBidStore bidder value) "value"
        (Int.ofNat value.toNat) (scratch_placeBidStore_value bidder value))
      (scratch_assign_placeBid_highestBid evm bidder value)
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := scratch_placeBidAfterBidder (scratch_placeBidAfterHigh evm value) bidder) ?_ ?_
  · exact ExecStmt.assign
      (hperm := Or.inr (by simpa [scratch_placeBidAfterHigh, scratch_placeBidAfterPending] using hperm))
      (evalExpr_reveal_var_value (scratch_placeBidAfterHigh evm value)
        (scratch_placeBidStore bidder value) "bidder" (.address bidder)
        (scratch_placeBidStore_bidder bidder value))
      (scratch_assign_placeBid_highestBidder (scratch_placeBidAfterHigh evm value) bidder value)
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

theorem scratch_blindAuctionPlaceBidBodyReturns_true_nonzero
    (evm : EVM.State) (bidder oldAddr : AccountAddress)
    (value high old pending : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)
    (hpending : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (pendingReturnsSlot (.address oldAddr)) = pending)
    (hlt : high.toNat < value.toNat)
    (hnonzero : UInt256.land old solcAddrMask ≠ ⟨0⟩)
    (hsum : pending.toNat + high.toNat < UInt256.size)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm
      (scratch_placeBidStore bidder value) placeBidFn.body
      (.returned { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value }
        (scratch_placeBidAfterBidder
          (scratch_placeBidAfterHigh
            (scratch_placeBidAfterPending evm oldAddr
              (UInt256.ofNat (pending.toNat + high.toNat))) value) bidder)
        (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  unfold placeBidFn
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
    [ .ite (.binary .le (.var "value") (.storage highestBidRef))
        [ .return [(.boolLit false)] ] [],
      .ite (.binary .ne (.storage highestBidderRef) zeroAddr)
        [ .assign .storage (pendingReturnsRef (.storage highestBidderRef))
            (u256 (.binary .add
              (.storage (pendingReturnsRef (.storage highestBidderRef)))
              (.storage highestBidRef))) ] [],
      .assign .storage highestBidRef (.var "value"),
      .assign .storage highestBidderRef (.var "bidder"),
      .return [(.boolLit true)] ]
    (.returned { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value }
      (scratch_placeBidAfterBidder
        (scratch_placeBidAfterHigh
          (scratch_placeBidAfterPending evm oldAddr
            (UInt256.ofNat (pending.toNat + high.toNat))) value) bidder)
      (some [(.bool true)]))
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := evm) ?_ ?_
  · exact ExecStmt.iteFalse
      (scratch_eval_placeBid_value_le_highestBid_false evm bidder value high hhigh hlt)
      ExecBlock.nil
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := scratch_placeBidAfterPending evm oldAddr
      (UInt256.ofNat (pending.toNat + high.toNat))) ?_ ?_
  · refine ExecStmt.iteTrue
      (scratch_eval_placeBid_highestBidder_ne_zero_true evm bidder value old hold hnonzero) ?_
    refine ExecBlock.consNormal
      (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
      (evm' := scratch_placeBidAfterPending evm oldAddr
        (UInt256.ofNat (pending.toNat + high.toNat))) ?_
      (ExecBlock.nil (cfg := blindAuctionConfig)
        (stele := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
        (evm := scratch_placeBidAfterPending evm oldAddr
          (UInt256.ofNat (pending.toNat + high.toNat))))
    exact ExecStmt.assign
      (hperm := Or.inr (by simpa [scratch_placeBidAfterHigh, scratch_placeBidAfterPending] using hperm))
      (scratch_eval_placeBid_pending_add evm bidder oldAddr value old high pending hhigh hold
        holdAddr hpending hsum)
      (scratch_assign_placeBid_pendingReturns evm bidder oldAddr value old pending high hold
        holdAddr hsum)
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := scratch_placeBidAfterHigh
      (scratch_placeBidAfterPending evm oldAddr
        (UInt256.ofNat (pending.toNat + high.toNat))) value) ?_ ?_
  · exact ExecStmt.assign
      (hperm := Or.inr (by simpa [scratch_placeBidAfterHigh, scratch_placeBidAfterPending] using hperm))
      (evalExpr_reveal_var_int (scratch_placeBidAfterPending evm oldAddr
          (UInt256.ofNat (pending.toNat + high.toNat)))
        (scratch_placeBidStore bidder value) "value" (Int.ofNat value.toNat)
        (scratch_placeBidStore_value bidder value))
      (scratch_assign_placeBid_highestBid
        (scratch_placeBidAfterPending evm oldAddr (UInt256.ofNat (pending.toNat + high.toNat)))
        bidder value)
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := scratch_placeBidAfterBidder
      (scratch_placeBidAfterHigh
        (scratch_placeBidAfterPending evm oldAddr
          (UInt256.ofNat (pending.toNat + high.toNat))) value) bidder) ?_ ?_
  · exact ExecStmt.assign
      (hperm := Or.inr (by simpa [scratch_placeBidAfterHigh, scratch_placeBidAfterPending] using hperm))
      (evalExpr_reveal_var_value
        (scratch_placeBidAfterHigh
          (scratch_placeBidAfterPending evm oldAddr
            (UInt256.ofNat (pending.toNat + high.toNat))) value)
        (scratch_placeBidStore bidder value) "bidder" (.address bidder)
        (scratch_placeBidStore_bidder bidder value))
      (scratch_assign_placeBid_highestBidder
        (scratch_placeBidAfterHigh
          (scratch_placeBidAfterPending evm oldAddr
            (UInt256.ofNat (pending.toNat + high.toNat))) value)
        bidder value)
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

theorem scratch_blindAuctionPlaceBidBodyStatic_true_zero
    (evm : EVM.State) (bidder : AccountAddress) (value high old : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (hlt : high.toNat < value.toNat)
    (hzero : UInt256.land old solcAddrMask = ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm
      (scratch_placeBidStore bidder value) placeBidFn.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold placeBidFn
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
    [ .ite (.binary .le (.var "value") (.storage highestBidRef))
        [ .return [(.boolLit false)] ] [],
      .ite (.binary .ne (.storage highestBidderRef) zeroAddr)
        [ .assign .storage (pendingReturnsRef (.storage highestBidderRef))
            (u256 (.binary .add
              (.storage (pendingReturnsRef (.storage highestBidderRef)))
              (.storage highestBidRef))) ] [],
      .assign .storage highestBidRef (.var "value"),
      .assign .storage highestBidderRef (.var "bidder"),
      .return [(.boolLit true)] ]
    .staticViolation
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := evm) ?_ ?_
  · exact ExecStmt.iteFalse
      (scratch_eval_placeBid_value_le_highestBid_false evm bidder value high hhigh hlt)
      ExecBlock.nil
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := evm) ?_ ?_
  · exact ExecStmt.iteFalse
      (scratch_eval_placeBid_highestBidder_ne_zero_false evm bidder value old hold hzero)
      ExecBlock.nil
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic
      (evalExpr_reveal_var_int evm (scratch_placeBidStore bidder value) "value"
        (Int.ofNat value.toNat) (scratch_placeBidStore_value bidder value))
      (scratch_assign_placeBid_highestBid evm bidder value) hperm)

theorem scratch_blindAuctionPlaceBidBodyStatic_true_nonzero
    (evm : EVM.State) (bidder oldAddr : AccountAddress)
    (value high old pending : UInt256)
    (hhigh : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩ = high)
    (hold : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩ = old)
    (holdAddr : oldAddr = AccountAddress.ofNat (UInt256.land old solcAddrMask).toNat)
    (hpending : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
        (pendingReturnsSlot (.address oldAddr)) = pending)
    (hlt : high.toNat < value.toNat)
    (hnonzero : UInt256.land old solcAddrMask ≠ ⟨0⟩)
    (hsum : pending.toNat + high.toNat < UInt256.size)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm
      (scratch_placeBidStore bidder value) placeBidFn.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold placeBidFn
  change ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value } evm
    [ .ite (.binary .le (.var "value") (.storage highestBidRef))
        [ .return [(.boolLit false)] ] [],
      .ite (.binary .ne (.storage highestBidderRef) zeroAddr)
        [ .assign .storage (pendingReturnsRef (.storage highestBidderRef))
            (u256 (.binary .add
              (.storage (pendingReturnsRef (.storage highestBidderRef)))
              (.storage highestBidRef))) ] [],
      .assign .storage highestBidRef (.var "value"),
      .assign .storage highestBidderRef (.var "bidder"),
      .return [(.boolLit true)] ]
    .staticViolation
  refine ExecBlock.consNormal
    (stele' := { contract := blindAuctionContract, locals := scratch_placeBidStore bidder value })
    (evm' := evm) ?_ ?_
  · exact ExecStmt.iteFalse
      (scratch_eval_placeBid_value_le_highestBid_false evm bidder value high hhigh hlt)
      ExecBlock.nil
  refine ExecBlock.consStatic ?_
  refine ExecStmt.iteTrue
    (scratch_eval_placeBid_highestBidder_ne_zero_true evm bidder value old hold hnonzero) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic
      (scratch_eval_placeBid_pending_add evm bidder oldAddr value old high pending hhigh hold
        holdAddr hpending hsum)
      (scratch_assign_placeBid_pendingReturns evm bidder oldAddr value old pending high hold
        holdAddr hsum) hperm)

/-! ### Scratch placeBid EVM-side routine -/

def scratch_placeBidHighestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨6⟩ ⟨0⟩)

def scratch_placeBidHighestBidderWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨5⟩ ⟨0⟩)

def scratch_placeBidStoreHighMap (σ : AccountMap) (I : ExecutionEnv) (value : UInt256) :
    AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨6⟩ value

def scratch_placeBidStoreBidderMap (σ : AccountMap) (I : ExecutionEnv) (bidder : UInt256) :
    AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨5⟩
    (Reasoning.Theory.setAddressOffset0Word
      (scratch_placeBidHighestBidderWord σ I) bidder)

open blindAuctionBlocks in
theorem scratch_RD_placeBid_false {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {k C : Nat} {value bidder ret : UInt256} {R : List UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1534⟩ (value :: bidder :: ret :: R)
      mem aw rdata σ k C)
    (hle : value.toNat ≤ (scratch_placeBidHighestBidWord σ I).toNat)
    (hret : (D_J blindAuctionBytecode 0).contains ret = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ret (⟨0⟩ :: R)
      mem aw rdata σ k' C' := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_1534_fallthrough (by rd_stack)
    (by exact ugt_zero hle) rd
  exact ⟨_, _, blindAuction_block_1654 (by rd_stack) hret
    (blindAuction_block_1545 (by rd_stack) r1)⟩


open blindAuctionBlocks in
theorem scratch_blindAuctionCheckedAddOk {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {acc : AccountMap}
    {k C : Nat} {a b ret : UInt256} {R : List UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    (rd : RD fork blindAuctionBytecode ee g s0 ⟨2045⟩ (a :: b :: ret :: R)
      mem aw rdata acc k C)
    (hfit : a.toNat + b.toNat < UInt256.size)
    (hret : (D_J blindAuctionBytecode 0).contains ret = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork blindAuctionBytecode ee g s0 ret ((b + a) :: R)
      mem aw rdata acc k' C' := by
  exact ⟨_, _, blindAuction_block_1654 (by rd_stack) hret
    (blindAuction_block_2045_taken (by rd_stack)
      (by rw [checkedAddNoOverflowGt a b hfit]; decide) rd)⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionCheckedSubOk {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {acc : AccountMap}
    {k C : Nat} {a b ret : UInt256} {R : List UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    (rd : RD fork blindAuctionBytecode ee g s0 ⟨2064⟩ (a :: b :: ret :: R)
      mem aw rdata acc k C)
    (hle : b.toNat ≤ a.toNat)
    (hret : (D_J blindAuctionBytecode 0).contains ret = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD fork blindAuctionBytecode ee g s0 ret (UInt256.sub a b :: R)
      mem aw rdata acc k' C' := by
  have hsubNat : (UInt256.sub a b).toNat = a.toNat - b.toNat := usub_toNat hle
  have hgt : UInt256.gt (UInt256.sub a b) a = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsubNat]; omega)
  exact ⟨_, _, blindAuction_block_1654 (by rd_stack) hret
    (blindAuction_block_2064_taken (by rd_stack) (by rw [hgt]; decide) rd)⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_refundAdd_toPlaceCond {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret fake value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1247⟩
      [secret, fake, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hfit : refund.toNat + deposit.toNat < UInt256.size) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, fake, value, slot, i, deposit + refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k' C' := by
  have hd : (σ.get? I.codeOwner).option ⟨0⟩
      (fun ac => ac.storage.getD (slot + UInt256.ofNat 1) ⟨0⟩) = deposit := hdeposit
  obtain ⟨_, _, r1⟩ := blindAuction_block_1247 (by rd_stack) rd
  simp only [rd_block, hd] at r1
  obtain ⟨_, _, r2⟩ := scratch_blindAuctionCheckedAddOk r1 hfit (by jump_dest) (by rd_stack)
  exact ⟨_, _, blindAuction_seg_1262_1265 (by rd_stack) r2⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_placeCond_fake_toZero {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨1⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k C) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1315⟩
      [secret, ⟨1⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata acc k' C' := by
  exact ⟨_, _, blindAuction_block_1282_taken (by rd_stack) (by decide)
    (blindAuction_seg_1265_1273_taken (by rd_stack) (by decide) rd)⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_placeCond_depositLt_toZero {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hlt : deposit.toNat < value.toNat) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1315⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k' C' := by
  have hd : (σ.get? I.codeOwner).option ⟨0⟩
      (fun ac => ac.storage.getD (UInt256.ofNat 1 + slot) ⟨0⟩) = deposit := by
    rw [u256_add_comm]; exact hdeposit
  obtain ⟨_, _, r1⟩ := blindAuction_block_1273 (by rd_stack)
    (blindAuction_seg_1265_1273_fallthrough (by rd_stack) (by decide) rd)
  exact ⟨_, _, blindAuction_block_1282_taken (by rd_stack)
    (by rw [hd, ult_one hlt]; decide) r1⟩

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_placeCond_place_toRoutine {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hge : value.toNat ≤ deposit.toNat) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1534⟩
      [value, UInt256.ofNat I.source.val, ⟨1297⟩, secret, ⟨0⟩, value, slot, i, refund,
        len, revealEnd, biddingEnd, secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen,
        valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k' C' := by
  have hd : (σ.get? I.codeOwner).option ⟨0⟩
      (fun ac => ac.storage.getD (UInt256.ofNat 1 + slot) ⟨0⟩) = deposit := by
    rw [u256_add_comm]; exact hdeposit
  obtain ⟨_, _, r1⟩ := blindAuction_block_1273 (by rd_stack)
    (blindAuction_seg_1265_1273_fallthrough (by rd_stack) (by decide) rd)
  exact ⟨_, _, blindAuction_block_1288 (by rd_stack)
    (blindAuction_block_1282_fallthrough (by rd_stack) (by rw [hd, ult_zero hge]; decide) r1)⟩

theorem scratch_blindAuctionRevealX_placeCond_fake_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨1⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata (sstoreAccountMap I.codeOwner σ slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, rd1315⟩ := scratch_blindAuctionRevealX_placeCond_fake_toZero rd
  exact scratch_blindAuctionRevealX_zeroBlinded_toNext rd1315

theorem scratch_blindAuctionRevealX_placeCond_depositLt_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hlt : deposit.toNat < value.toNat) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata (sstoreAccountMap I.codeOwner σ slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, rd1315⟩ :=
    scratch_blindAuctionRevealX_placeCond_depositLt_toZero rd hdeposit hlt
  exact scratch_blindAuctionRevealX_zeroBlinded_toNext rd1315

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_placeBidFalse_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1297⟩
      [⟨0⟩, secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata (sstoreAccountMap I.codeOwner σ slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  exact scratch_blindAuctionRevealX_zeroBlinded_toNext
    (blindAuction_block_1297_taken (by rd_stack) (by decide) rd)

open blindAuctionBlocks in
theorem scratch_blindAuctionRevealX_placeBidTrue_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1297⟩
      [⟨1⟩, secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hrefund : value.toNat ≤ refund.toNat)
    (hperm : I.perm = true) :
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) (UInt256.sub refund value) len revealEnd
        biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata (sstoreAccountMap I.codeOwner σ slot ⟨0⟩) k' C' := by
  have r1 := blindAuction_block_1303 (by rd_stack)
    (blindAuction_block_1297_fallthrough (by rd_stack) (by decide) rd)
  obtain ⟨_, _, r2⟩ := scratch_blindAuctionCheckedSubOk r1 hrefund (by jump_dest) (by rd_stack)
  exact permSplit_true hperm (scratch_blindAuctionRevealX_zeroBlinded_toNext
    (blindAuction_block_1312 (by rd_stack) r2))


open blindAuctionBlocks in
theorem scratch_RD_placeBid_true_zero {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {k C : Nat} {value bidder ret : UInt256} {R : List UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1534⟩ (value :: bidder :: ret :: R)
      mem aw rdata σ k C)
    (hlt : (scratch_placeBidHighestBidWord σ I).toNat < value.toNat)
    (hzero : UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask = ⟨0⟩)
    (hbidderCanon : bidder.toNat < EVM.addressModulus)
    (hret : (D_J blindAuctionBytecode 0).contains ret = true)
    (hov : R.length + 8 ≤ 1024) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ret (⟨1⟩ :: R)
      mem aw rdata
      (scratch_placeBidStoreBidderMap
        (scratch_placeBidStoreHighMap σ I value) I bidder) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_1534_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ugt_one hlt)) rd
  obtain ⟨_, _, r2⟩ := blindAuction_block_1551_taken (by rd_stack)
    (by rw [ba_addrMask, Reasoning.Theory.u256_land_comm]; exact ba_isZero_ne_zero hzero) r1
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, (blindAuction_seg_1618_1624 (by rd_stack) r2).sstoreStatic hpf
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 1618) rfl).drop 5 1624 rfl).head
      (by rd_stack)⟩
  obtain ⟨_, _, r3⟩ := blindAuction_block_1618 (by rd_stack) hperm r2
  rw [ba_addrMask, setAddressOffset0Word_comm _ _ hbidderCanon] at r3
  exact Or.inl ⟨hperm, _, _, blindAuction_block_1654 (by rd_stack) hret r3⟩

def scratch_placeBidPendingKeyMem (mem : ByteArray) (key : UInt256) : ByteArray :=
  (UInt256.toByteArray key).write 0 mem 0 32

def scratch_placeBidPendingHashMem (mem : ByteArray) (key : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨7⟩ : UInt256)).write 0
    (scratch_placeBidPendingKeyMem mem key) 32 32

theorem scratch_placeBidPendingKeyMem_size_ge32 (mem : ByteArray) (key : UInt256) :
    32 ≤ (scratch_placeBidPendingKeyMem mem key).size := by
  unfold scratch_placeBidPendingKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size]
  omega

theorem scratch_placeBidPendingHashMem_size_ge64 (mem : ByteArray) (key : UInt256) :
    64 ≤ (scratch_placeBidPendingHashMem mem key).size := by
  have hkeySize : 32 ≤ (scratch_placeBidPendingKeyMem mem key).size :=
    scratch_placeBidPendingKeyMem_size_ge32 mem key
  unfold scratch_placeBidPendingHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size])
      hkeySize,
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size]
  omega

theorem scratch_placeBidPendingKeyMem_read0_any (mem : ByteArray) (key : UInt256) :
    (scratch_placeBidPendingKeyMem mem key).readWithPadding 0 32 =
      UInt256.toByteArray key := by
  unfold scratch_placeBidPendingKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray key).size ≤ 32
    rw [toByteArray_size])

theorem scratch_placeBidPendingHashMem_read0_any (mem : ByteArray) (key : UInt256) :
    (scratch_placeBidPendingHashMem mem key).readWithPadding 0 32 =
      UInt256.toByteArray key := by
  unfold scratch_placeBidPendingHashMem
  rw [write32_read_below _ _ 32 0 (by rw [toByteArray_size])
      (scratch_placeBidPendingKeyMem_size_ge32 mem key) (by omega)]
  exact scratch_placeBidPendingKeyMem_read0_any mem key

theorem scratch_placeBidPendingHashMem_read32_any (mem : ByteArray) (key : UInt256) :
    (scratch_placeBidPendingHashMem mem key).readWithPadding 32 32 =
      UInt256.toByteArray (⟨7⟩ : UInt256) := by
  unfold scratch_placeBidPendingHashMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (scratch_placeBidPendingKeyMem_size_ge32 mem key)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray (⟨7⟩ : UInt256)).size ≤ 32
    rw [toByteArray_size])

theorem scratch_placeBidPendingHashMem_read0_64_any (mem : ByteArray) (key : UInt256) :
    (scratch_placeBidPendingHashMem mem key).readWithPadding 0 64 =
      UInt256.toByteArray key ++ UInt256.toByteArray (⟨7⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (scratch_placeBidPendingHashMem_size_ge64 mem key)]
  have hleft :
      (scratch_placeBidPendingHashMem mem key).extract 0 32 = UInt256.toByteArray key := by
    rw [← readWithPadding_eq_extract _ 0 (by
        exact le_trans (by norm_num : 32 ≤ 64)
          (scratch_placeBidPendingHashMem_size_ge64 mem key)),
      scratch_placeBidPendingHashMem_read0_any]
  have hright :
      (scratch_placeBidPendingHashMem mem key).extract 32 64 =
        UInt256.toByteArray (⟨7⟩ : UInt256) := by
    rw [← readWithPadding_eq_extract _ 32 (scratch_placeBidPendingHashMem_size_ge64 mem key),
      scratch_placeBidPendingHashMem_read32_any]
  rw [show (scratch_placeBidPendingHashMem mem key).extract 0 64 =
      (scratch_placeBidPendingHashMem mem key).extract 0 32 ++
        (scratch_placeBidPendingHashMem mem key).extract 32 64 by
      rw [ByteArray.extract_append_extract]
      norm_num]
  rw [hleft, hright]

theorem scratch_placeBidPendingKeccak_any (mem : ByteArray) (key : UInt256)
    (hcanon : key.toNat < EVM.addressModulus) :
    UInt256.ofNat
        (fromByteArrayBigEndian
          (KEC ((scratch_placeBidPendingHashMem mem key).readWithPadding 0 64))) =
      pendingReturnsSlot (.address (AccountAddress.ofNat key.toNat)) := by
  rw [scratch_placeBidPendingHashMem_read0_64_any mem key]
  unfold pendingReturnsSlot blindAuctionMappingSlot
  have hkey : keyValueToWord (.address (AccountAddress.ofNat key.toNat)) = key := by
    apply u256_inj
    unfold keyValueToWord AccountAddress.ofNat
    exact Nat.mod_eq_of_lt (by
      simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)
  rw [hkey]
  exact mappingSlot_single key ⟨7⟩

def scratch_placeBidPendingSlot (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  pendingReturnsSlot
    (.address (AccountAddress.ofNat
      (UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask).toNat))

def scratch_placeBidPendingWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD (scratch_placeBidPendingSlot σ I) ⟨0⟩)

def scratch_placeBidStorePendingMap (σ : AccountMap) (I : ExecutionEnv) (sum : UInt256) :
    AccountMap :=
  sstoreAccountMap I.codeOwner σ (scratch_placeBidPendingSlot σ I) sum

open blindAuctionBlocks in
theorem scratch_RD_placeBid_true_nonzero_anyMem {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {k C : Nat} {value bidder ret : UInt256} {R : List UInt256}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1534⟩ (value :: bidder :: ret :: R)
      mem aw rdata σ k C)
    (hlt : (scratch_placeBidHighestBidWord σ I).toNat < value.toNat)
    (hnonzero : UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask ≠ ⟨0⟩)
    (hbidderCanon : bidder.toNat < EVM.addressModulus)
    (hsum :
      (scratch_placeBidPendingWord σ I).toNat +
        (scratch_placeBidHighestBidWord σ I).toNat < UInt256.size)
    (hret : (D_J blindAuctionBytecode 0).contains ret = true)
    (hov : R.length + 16 ≤ 1024) :
    (I.perm = true ∧
    ∃ k' C',
      let aw1 := UInt256.ofNat (MachineState.M aw.toNat (⟨0⟩ : UInt256).toNat 32)
      let aw2 := UInt256.ofNat (MachineState.M aw1.toNat (⟨32⟩ : UInt256).toNat 32)
      let aw3 := UInt256.ofNat (MachineState.M aw2.toNat (⟨0⟩ : UInt256).toNat 64)
      RD fork blindAuctionBytecode I g s0 ret (⟨1⟩ :: R)
        (scratch_placeBidPendingHashMem mem
          (UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask))
        aw3 rdata
        (scratch_placeBidStoreBidderMap
          (scratch_placeBidStoreHighMap
            (scratch_placeBidStorePendingMap σ I
              (scratch_placeBidHighestBidWord σ I + scratch_placeBidPendingWord σ I)) I value) I
          bidder) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, r1⟩ := blindAuction_block_1534_taken (by rd_stack)
    (by exact ba_ne_zero_of_eq_one (ugt_one hlt)) rd
  obtain ⟨_, _, r2⟩ := blindAuction_block_1551_fallthrough (by rd_stack)
    (by rw [ba_addrMask, Reasoning.Theory.u256_land_comm]; exact isZero_eq_zero_of_ne hnonzero) r1
  obtain ⟨_, _, r3⟩ := blindAuction_block_1569 (by rd_stack) r2
  have hslot := scratch_placeBidPendingKeccak_any mem _
    (solcAddrMask_result_canonical (scratch_placeBidHighestBidderWord σ I))
  have hk : keccakWord ⟨0⟩ (UInt256.ofNat 64) ((UInt256.ofNat 7).toByteArray.write 0
      ((UInt256.land solcAddrMask (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun ac => ac.storage.getD (UInt256.ofNat 5) (⟨0⟩ : UInt256)))).toByteArray.write 0
        mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) =
      scratch_placeBidPendingSlot σ I := by
    rw [Reasoning.Theory.u256_land_comm]; exact hslot
  simp only [rd_block, ba_addrMask] at r3
  rw [hk, Reasoning.Theory.u256_land_comm solcAddrMask] at r3
  obtain ⟨_, _, r4⟩ := scratch_blindAuctionCheckedAddOk r3 (by exact hsum) (by jump_dest)
    (by rd_stack)
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, (blindAuction_seg_1612_1615 (by rd_stack) r4).sstoreStatic hpf
      ((Examples.BlindAuction.Bytecode.decodes_code (t := 1612) rfl).drop 3 1615 rfl).head
      (by rd_stack)⟩
  obtain ⟨_, _, r5⟩ := blindAuction_block_1612 (by rd_stack) hperm r4
  obtain ⟨_, _, r6⟩ := blindAuction_block_1618 (by rd_stack) hperm r5
  rw [ba_addrMask, setAddressOffset0Word_comm _ _ hbidderCanon] at r6
  exact Or.inl ⟨hperm, _, _, blindAuction_block_1654 (by rd_stack) hret r6⟩


theorem scratch_blindAuctionRevealX_placeCond_placeBid_false_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hdepositGe : value.toNat ≤ deposit.toNat)
    (hplaceFalse : value.toNat ≤ (scratch_placeBidHighestBidWord σ I).toNat) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) refund len revealEnd biddingEnd secretsLen
        secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata (sstoreAccountMap I.codeOwner σ slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, rd1534⟩ :=
    scratch_blindAuctionRevealX_placeCond_place_toRoutine rd hdeposit hdepositGe
  obtain ⟨_, _, rd1297⟩ :=
    scratch_RD_placeBid_false
      (value := value) (bidder := UInt256.ofNat I.source.val) (ret := ⟨1297⟩)
      (R := [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel])
      rd1534 hplaceFalse (by jump_dest) (by simp)
  exact scratch_blindAuctionRevealX_placeBidFalse_toNext rd1297

theorem scratch_blindAuctionRevealX_placeCond_placeBid_true_zero_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hdepositGe : value.toNat ≤ deposit.toNat)
    (hplaceTrue : (scratch_placeBidHighestBidWord σ I).toNat < value.toNat)
    (hhighestBidderZero :
      UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask = ⟨0⟩)
    (hrefund : value.toNat ≤ refund.toNat) :
    (I.perm = true ∧
    ∃ k' C', RD fork blindAuctionBytecode I g s0 ⟨1014⟩
      (scratch_revealEvmLoopStack (i + ⟨1⟩) (UInt256.sub refund value) len revealEnd
        biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
      mem aw rdata
      (sstoreAccountMap I.codeOwner
        (scratch_placeBidStoreBidderMap (scratch_placeBidStoreHighMap σ I value) I
          (UInt256.ofNat I.source.val)) slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, rd1534⟩ :=
    scratch_blindAuctionRevealX_placeCond_place_toRoutine rd hdeposit hdepositGe
  refine permSplit_bind (
    scratch_RD_placeBid_true_zero
      (value := value) (bidder := UInt256.ofNat I.source.val) (ret := ⟨1297⟩)
      (R := [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel])
      rd1534 hplaceTrue hhighestBidderZero (sourceWord_canonical I)
      (by jump_dest) (by simp)) fun hperm h1297 => ?_
  obtain ⟨_, _, rd1297⟩ := h1297
  exact scratch_blindAuctionRevealX_placeBidTrue_toNext rd1297 hrefund hperm

theorem scratch_blindAuctionRevealX_placeCond_placeBid_true_nonzero_toNext {I} {g : Sat256}
    {s0 : State} {k C : ℕ} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap}
    {secret value slot i refund len revealEnd biddingEnd secretsLen secretsEnd fakesLen
      fakesEnd valuesLen valuesEnd sel deposit : UInt256}
    (rd : RD fork blindAuctionBytecode I g s0 ⟨1265⟩
      [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd, secretsLen,
        secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel]
      mem aw rdata σ k C)
    (hdeposit :
      (σ.get? I.codeOwner).option ⟨0⟩
        (fun ac => ac.storage.getD (slot + ⟨1⟩) ⟨0⟩) = deposit)
    (hdepositGe : value.toNat ≤ deposit.toNat)
    (hplaceTrue : (scratch_placeBidHighestBidWord σ I).toNat < value.toNat)
    (hhighestBidderNonzero :
      UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask ≠ ⟨0⟩)
    (hsum :
      (scratch_placeBidPendingWord σ I).toNat +
        (scratch_placeBidHighestBidWord σ I).toNat < UInt256.size)
    (hrefund : value.toNat ≤ refund.toNat) :
    (I.perm = true ∧
    ∃ k' C',
      let aw1 := UInt256.ofNat (MachineState.M aw.toNat (⟨0⟩ : UInt256).toNat 32)
      let aw2 := UInt256.ofNat (MachineState.M aw1.toNat (⟨32⟩ : UInt256).toNat 32)
      let aw3 := UInt256.ofNat (MachineState.M aw2.toNat (⟨0⟩ : UInt256).toNat 64)
      RD fork blindAuctionBytecode I g s0 ⟨1014⟩
        (scratch_revealEvmLoopStack (i + ⟨1⟩) (UInt256.sub refund value) len revealEnd
          biddingEnd secretsLen secretsEnd fakesLen fakesEnd valuesLen valuesEnd sel)
        (scratch_placeBidPendingHashMem mem
          (UInt256.land (scratch_placeBidHighestBidderWord σ I) solcAddrMask))
        aw3 rdata
        (sstoreAccountMap I.codeOwner
          (scratch_placeBidStoreBidderMap
            (scratch_placeBidStoreHighMap
              (scratch_placeBidStorePendingMap σ I
                (scratch_placeBidHighestBidWord σ I + scratch_placeBidPendingWord σ I)) I value)
            I (UInt256.ofNat I.source.val)) slot ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g s0) := by
  obtain ⟨_, _, rd1534⟩ :=
    scratch_blindAuctionRevealX_placeCond_place_toRoutine rd hdeposit hdepositGe
  let aw1 := UInt256.ofNat (MachineState.M aw.toNat (⟨0⟩ : UInt256).toNat 32)
  let aw2 := UInt256.ofNat (MachineState.M aw1.toNat (⟨32⟩ : UInt256).toNat 32)
  let aw3 := UInt256.ofNat (MachineState.M aw2.toNat (⟨0⟩ : UInt256).toNat 64)
  refine permSplit_bind (
    scratch_RD_placeBid_true_nonzero_anyMem
      (value := value) (bidder := UInt256.ofNat I.source.val) (ret := ⟨1297⟩)
      (R := [secret, ⟨0⟩, value, slot, i, refund, len, revealEnd, biddingEnd,
        secretsLen, secretsEnd, fakesLen, fakesEnd, valuesLen, valuesEnd, ⟨276⟩, sel])
      rd1534 hplaceTrue hhighestBidderNonzero (sourceWord_canonical I)
      hsum (by jump_dest) (by simp)) fun hperm h1297 => ?_
  obtain ⟨_, _, rd1297⟩ := h1297
  obtain ⟨k', C', rd1014⟩ := scratch_blindAuctionRevealX_placeBidTrue_toNext rd1297 hrefund hperm
  exact ⟨k', C', by simpa [aw1, aw2, aw3] using rd1014⟩

/-! ### Scratch reveal nonempty loop source-side scaffolding -/


end BlindAuction
