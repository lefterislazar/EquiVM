import Examples.Ballot.Spec
import Reasoning.SteleBody
import Reasoning.Storage

/-!
# Ballot — the Stele storage kit

The storage references of the spec resolve to the slots the layout assigns
(`Spec.lean`): `voters[a].f` and a `Voter storage` alias's field `alias.f` to `voterBase a` plus the
field's word, `proposals[i].f` (after the bounds check against the length in slot 2) to
`proposalElemSlot i` plus the field's word.  The reads and writes the bodies make go through the
executing account's slot map (`ownStorage`).
-/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

set_option linter.unusedSectionVars false

/-- A frame of a Ballot body. -/
abbrev BF (L imms : Store) : Frame := { contract := ballotContract, locals := L, immutables := imms }

/-- `voters[k]`, evaluated. -/
abbrev voterER (k : KeyValue) : EvaledStorageRef := { base := "voters", steps := [.mindex k] }

/-- `voters[k].f`, evaluated. -/
abbrev voterFER (k : KeyValue) (f : Ident) : EvaledStorageRef :=
  { base := "voters", steps := [.mindex k, .field f] }

/-- `proposals[i].f`, evaluated. -/
abbrev propFER (i : KeyValue) (f : Ident) : EvaledStorageRef :=
  { base := "proposals", steps := [.aindex i, .field f] }

/-! ## Reads and writes through a resolved reference -/

theorem evalStorage_of {F : Frame} {evm : Evm fork Meter} {ref : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {v : Value}
    (hr : resolveStorageRef? ballotConfig F evm ref = .ok (er, .elem t))
    (hread : ballotConfig.storageBackend.read er (.elem t) (ownStorage evm) = .ok v) :
    evalExpr? ballotConfig F evm (.storage ref) = .ok v := by
  rw [evalExpr?]; simp only [hr, bind, EvalResult.bind, hread]

theorem evalStorage_revert {F : Frame} {evm : Evm fork Meter} {ref : StorageRef}
    (hr : resolveStorageRef? ballotConfig F evm ref = .revert) :
    evalExpr? ballotConfig F evm (.storage ref) = .revert := by
  rw [evalExpr?]; simp only [hr, bind, EvalResult.bind]

theorem assignStorage_of {F : Frame} {evm : Evm fork Meter} {ref : StorageRef}
    {er : EvaledStorageRef} {ty : StorageType} {v : Value} {s' : SlotMap}
    (hr : resolveStorageRef? ballotConfig F evm ref = .ok (er, ty))
    (hw : ballotConfig.storageBackend.write er ty v (ownStorage evm) = .ok s') :
    assignStorageRef? ballotConfig F evm .storage ref v = .ok (F, setOwnStorage evm s') := by
  simp only [assignStorageRef?, hr, hw, bind, EvalResult.bind, pure]

/-! ## Resolution -/

theorem resolve_voterRef {L imms : Store} {evm : Evm fork Meter} {e : Expr} {a : Address}
    (hL : L.get? "voters" = none)
    (he : evalExpr? ballotConfig (BF L imms) evm e = .ok (.address a)) :
    resolveStorageRef? ballotConfig (BF L imms) evm (voterRef e) =
      .ok (voterER (.address a), voterStructTy) :=
  resolveStorageRef?_ok hL
    (by simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, voterRef, he, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure])
    rfl

theorem resolve_voterF {L imms : Store} {evm : Evm fork Meter} {e : Expr} {a : Address}
    (hL : L.get? "voters" = none)
    (he : evalExpr? ballotConfig (BF L imms) evm e = .ok (.address a)) {f : Ident}
    {ty : StorageType} (hty : storageTypeAt? ballotStorageDecls (voterFER (.address a) f) = some ty) :
    resolveStorageRef? ballotConfig (BF L imms) evm (voterF e f) =
      .ok (voterFER (.address a) f, ty) :=
  resolveStorageRef?_ok hL
    (by simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, voterF, he, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure])
    hty

theorem resolve_aliasF {L imms : Store} {evm : Evm fork Meter} {name : Ident} {k : KeyValue}
    (hget : L.get? name = some (.storageRef (voterER k) voterStructTy)) {f : Ident}
    {ty : StorageType} (hty : storageTypeStep? voterStructTy (.field f) = some ty) :
    resolveStorageRef? ballotConfig (BF L imms) evm (aliasF name f) = .ok (voterFER k f, ty) := by
  unfold resolveStorageRef?
  simp only [aliasF, hget]
  simp [evalStorageRefFrom?, evalStorageRefStep, hty, EvalResult.bind, EvalResult.ofOption, bind,
    pure]

/-! ## Field types -/

theorem ty_weight : storageTypeStep? voterStructTy (.field "weight") = some (.elem (.int uint256Int)) :=
  rfl
theorem ty_voted : storageTypeStep? voterStructTy (.field "voted") = some (.elem .bool) := rfl
theorem ty_delegate : storageTypeStep? voterStructTy (.field "delegate") = some (.elem .address) :=
  rfl
theorem ty_vote : storageTypeStep? voterStructTy (.field "vote") = some (.elem (.int uint256Int)) :=
  rfl

theorem tyAt_weight (k : KeyValue) :
    storageTypeAt? ballotStorageDecls (voterFER k "weight") = some (.elem (.int uint256Int)) := rfl
theorem tyAt_voted (k : KeyValue) :
    storageTypeAt? ballotStorageDecls (voterFER k "voted") = some (.elem .bool) := rfl
theorem tyAt_delegate (k : KeyValue) :
    storageTypeAt? ballotStorageDecls (voterFER k "delegate") = some (.elem .address) := rfl
theorem tyAt_vote (k : KeyValue) :
    storageTypeAt? ballotStorageDecls (voterFER k "vote") = some (.elem (.int uint256Int)) := rfl
theorem tyAt_name (i : KeyValue) :
    storageTypeAt? ballotStorageDecls (propFER i "name") = some (.elem (.bytes ⟨31, by decide⟩)) :=
  rfl
theorem tyAt_voteCount (i : KeyValue) :
    storageTypeAt? ballotStorageDecls (propFER i "voteCount") = some (.elem (.int uint256Int)) :=
  rfl

/-! ## The slot map behind each field -/

/-- The slot holding `voted` (byte 0) and `delegate` (bytes 1–20). -/
abbrev packedSlot (k : KeyValue) : U256 := voterBase k + BitVec.ofNat 256 1

theorem read_weight (s : SlotMap) (k : KeyValue) :
    ballotConfig.storageBackend.read (voterFER k "weight") (.elem (.int uint256Int)) s =
      .ok (.int (Int.ofNat (s.load (voterBase k)).toNat)) := by
  rw [readStorage?_elem rfl (ballotStorageLayout_voterWeight k)]
  exact congrArg _ (storageLocLoad_uint256 s _)

theorem read_voted (s : SlotMap) (k : KeyValue) :
    ballotConfig.storageBackend.read (voterFER k "voted") (.elem .bool) s =
      .ok (wordToElem .bool (bitwiseAnd (s.load (packedSlot k)) (255 : U256))) := by
  rw [readStorage?_elem rfl (ballotStorageLayout_voterVoted k)]
  exact congrArg _ (storageLocLoad_bool_offset0' s _)

theorem read_delegate (s : SlotMap) (k : KeyValue) :
    ballotConfig.storageBackend.read (voterFER k "delegate") (.elem .address) s =
      .ok (.address (toAddressMasked
        (bitwiseAnd (div (s.load (packedSlot k)) (256 : U256)) solcAddrMask))) := by
  rw [readStorage?_elem rfl (ballotStorageLayout_voterDelegate k)]
  exact congrArg _ (storageLocLoad_address_offset1 s _)

theorem read_vote (s : SlotMap) (k : KeyValue) :
    ballotConfig.storageBackend.read (voterFER k "vote") (.elem (.int uint256Int)) s =
      .ok (.int (Int.ofNat (s.load (voterBase k + BitVec.ofNat 256 2)).toNat)) := by
  rw [readStorage?_elem rfl (ballotStorageLayout_voterVote k)]
  exact congrArg _ (storageLocLoad_uint256 s _)

theorem read_name (s : SlotMap) (i : KeyValue) :
    ballotConfig.storageBackend.read (propFER i "name") (.elem (.bytes ⟨31, by decide⟩)) s =
      .ok (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes (s.load (proposalElemSlot i))).toList)) := by
  rw [readStorage?_elem rfl (ballotStorageLayout_proposalName i)]
  exact congrArg _ (storageLocLoad_bytes32 s _)

theorem read_voteCount (s : SlotMap) (i : KeyValue) :
    ballotConfig.storageBackend.read (propFER i "voteCount") (.elem (.int uint256Int)) s =
      .ok (.int (Int.ofNat (s.load (proposalElemSlot i + BitVec.ofNat 256 1)).toNat)) := by
  rw [readStorage?_elem rfl (ballotStorageLayout_proposalVoteCount i)]
  exact congrArg _ (storageLocLoad_uint256 s _)

theorem write_weight (s : SlotMap) (k : KeyValue) (w : U256) :
    ballotConfig.storageBackend.write (voterFER k "weight") (.elem (.int uint256Int))
      (.int (Int.ofNat w.toNat)) s = .ok (s.store (voterBase k) w) :=
  solidityStorageBackend_write_elem _ _ _ _ _ _ _ (ballotStorageLayout_voterWeight k)
    (storageLocStore_uint256 s _ w)

theorem write_vote (s : SlotMap) (k : KeyValue) (w : U256) :
    ballotConfig.storageBackend.write (voterFER k "vote") (.elem (.int uint256Int))
      (.int (Int.ofNat w.toNat)) s = .ok (s.store (voterBase k + BitVec.ofNat 256 2) w) :=
  solidityStorageBackend_write_elem _ _ _ _ _ _ _ (ballotStorageLayout_voterVote k)
    (storageLocStore_uint256 s _ w)

theorem write_voteCount (s : SlotMap) (i : KeyValue) (w : U256) :
    ballotConfig.storageBackend.write (propFER i "voteCount") (.elem (.int uint256Int))
      (.int (Int.ofNat w.toNat)) s =
      .ok (s.store (proposalElemSlot i + BitVec.ofNat 256 1) w) :=
  solidityStorageBackend_write_elem _ _ _ _ _ _ _ (ballotStorageLayout_proposalVoteCount i)
    (storageLocStore_uint256 s _ w)

/-- `voted = true`: the low byte of the packed slot becomes 1. -/
abbrev votedTrueWord (old : U256) : U256 :=
  bitwiseOr (bitwiseAnd old (bitwiseNot (255 : U256))) (1 : U256)

theorem write_voted_true (s : SlotMap) (k : KeyValue) :
    ballotConfig.storageBackend.write (voterFER k "voted") (.elem .bool) (.bool true) s =
      .ok (s.store (packedSlot k) (votedTrueWord (s.load (packedSlot k)))) :=
  solidityStorageBackend_write_elem _ _ _ _ _ _ _ (ballotStorageLayout_voterVoted k)
    (storageLocStore_bool_true_offset0' s _)

/-- `delegate = w` after `voted = true`: the packed word the bytecode's single `SSTORE` writes. -/
abbrev packedDelegateWord (old w : U256) : U256 :=
  bitwiseOr (1 : U256)
    (bitwiseOr ((bitwiseAnd w solcAddrMask) * (256 : U256))
      (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) - (1 : U256))) old))

theorem write_delegate_after_voted (s : SlotMap) (k : KeyValue) (w : U256)
    (hcanon : w.toNat < 2 ^ 160) :
    ballotConfig.storageBackend.write (voterFER k "delegate") (.elem .address)
      (.address (toAddressMasked w))
      (s.store (packedSlot k) (votedTrueWord (s.load (packedSlot k)))) =
      .ok ((s.store (packedSlot k) (votedTrueWord (s.load (packedSlot k)))).store (packedSlot k)
        (packedDelegateWord (s.load (packedSlot k)) w)) :=
  solidityStorageBackend_write_elem _ _ _ _ _ _ _ (ballotStorageLayout_voterDelegate k)
    (storageLocStore_address_offset1_after_bool_true s _ w hcanon)

/-! ## Locals -/

theorem gi_same {L : Store} {k : Ident} {v : Value} : (L.insert k v).get? k = some v := by
  simp [Std.HashMap.get?_eq_getElem?]

theorem gi_other {L : Store} {k a : Ident} {v : Value} (h : k ≠ a) :
    (L.insert k v).get? a = L.get? a := by
  simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, h]

/-- Evaluate `get?` on a stack of `insert`s with literal keys. -/
macro "gis" : tactic => `(tactic|
  simp only [gi_same, gi_other, ne_eq, String.reduceEq, not_false_eq_true])

theorem evalVar {L imms : Store} {evm : Evm fork Meter} {name : Ident} {v : Value}
    (h : L.get? name = some v) :
    evalExpr? ballotConfig (BF L imms) evm (.var name) = .ok v := by
  simp only [evalExpr?, BF, h, EvalResult.ofOption]

theorem assignLocal {L imms : Store} {evm : Evm fork Meter} {name : Ident} {old v : Value}
    (h : L.get? name = some old) :
    assignStorageRef? ballotConfig (BF L imms) evm .localVar ({ base := name } : StorageRef) v =
      .ok (BF (L.insert name v) imms, evm) := by
  simp only [assignStorageRef?, BF, h, updateLocalPath?, bind, EvalResult.bind, pure]

/-! ## Expressions -/

theorem evalExpr_sender {F : Frame} {evm : Evm fork Meter} :
    evalExpr? ballotConfig F evm sender = .ok (.address evm.message.caller) := by
  simp [sender, evalExpr?, envValue, EvalResult.ofOption]

theorem evalExpr_chairperson {L imms : Store} {evm : Evm fork Meter}
    (hL : L.get? "chairperson" = none) :
    evalExpr? ballotConfig (BF L imms) evm (.storage chairpersonRef) =
      .ok (.address (toAddressMasked (bitwiseAnd ((ownStorage evm).load 0) solcAddrMask))) :=
  evalExpr_storage_scalar_value (layout := ballotStorageLayout)
    (er := { base := "chairperson", steps := [] }) (hbase := hL) (t := .address)
    (her := by simp [evalStorageRef, evalStorageRefSteps, chairpersonRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := ballotStorageLayout_chairperson)
    (storageLocLoad_address_offset0 (ownStorage evm) 0)

theorem evalExpr_not_boolWord {F : Frame} {evm : Evm fork Meter} {e : Expr} {w : U256}
    (h : evalExpr? ballotConfig F evm e = .ok (wordToElem .bool w)) :
    evalExpr? ballotConfig F evm (.unary .not e) = .ok (.bool (decide (w = 0))) := by
  rw [wordToElemBool] at h
  simp [evalExpr?, h, evalUnaryOp?, EvalResult.ofOption, EvalResult.bind, bind]

theorem evalExpr_eq_zero {F : Frame} {evm : Evm fork Meter} {e : Expr} {w : U256}
    (h : evalExpr? ballotConfig F evm e = .ok (.int (Int.ofNat w.toNat))) :
    evalExpr? ballotConfig F evm (.binary .eq e (.intLit 0)) = .ok (.bool (decide (w = 0))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide)]
  simp only [h, evalExpr?, bind, EvalResult.bind, pure, evalBinaryOp?]
  congr 2
  by_cases hw : w = 0
  · subst hw; rfl
  · have : w.toNat ≠ 0 := fun h0 => hw (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [valueInt_beq_false_of_ne (by simpa [Int.ofNat_eq_natCast] using this)]
    simpa using hw

theorem evalExpr_ne_zero {F : Frame} {evm : Evm fork Meter} {e : Expr} {w : U256}
    (h : evalExpr? ballotConfig F evm e = .ok (.int (Int.ofNat w.toNat))) :
    evalExpr? ballotConfig F evm (.binary .ne e (.intLit 0)) = .ok (.bool (decide (w ≠ 0))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide)]
  simp only [h, evalExpr?, bind, EvalResult.bind, pure, evalBinaryOp?]
  congr 2
  by_cases hw : w = 0
  · subst hw; rfl
  · have : w.toNat ≠ 0 := fun h0 => hw (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [valueInt_beq_false_of_ne (by simpa [Int.ofNat_eq_natCast] using this)]
    simpa using hw

theorem evalExpr_ge_one {F : Frame} {evm : Evm fork Meter} {e : Expr} {w : U256}
    (h : evalExpr? ballotConfig F evm e = .ok (.int (Int.ofNat w.toNat))) :
    evalExpr? ballotConfig F evm (.binary .ge e (.intLit 1)) = .ok (.bool (decide (w ≠ 0))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide)]
  simp only [h, evalExpr?, bind, EvalResult.bind, pure, evalBinaryOp?]
  congr 2
  have hz : w = 0 ↔ w.toNat = 0 :=
    ⟨fun h0 => by subst h0; rfl, fun h0 => BitVec.eq_of_toNat_eq (by simpa using h0)⟩
  apply decide_eq_decide.mpr
  constructor
  · intro h1 h0; rw [hz] at h0; simp only [Int.ofNat_eq_natCast] at h1; omega
  · intro h1; have : w.toNat ≠ 0 := fun h0 => h1 (hz.mpr h0)
    simp only [Int.ofNat_eq_natCast]; omega

/-- Stele's address equality is decidable equality of the addresses (as in
    `Reasoning/VyperDispatch.lean`). -/
theorem value_address_beq' (a b : Address) :
    (Value.address a == Value.address b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    rw [decide_eq_true rfl]
    exact beq_self_eq_true _
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr (fun e => h (Value.address.inj e))

theorem evalExpr_eq_addr {F : Frame} {evm : Evm fork Meter} {e₁ e₂ : Expr} {a b : Address}
    (h₁ : evalExpr? ballotConfig F evm e₁ = .ok (.address a))
    (h₂ : evalExpr? ballotConfig F evm e₂ = .ok (.address b)) :
    evalExpr? ballotConfig F evm (.binary .eq e₁ e₂) = .ok (.bool (decide (a = b))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide)]
  simp [h₁, h₂, bind, EvalResult.bind, evalBinaryOp?, value_address_beq']

theorem evalExpr_ne_addr {F : Frame} {evm : Evm fork Meter} {e₁ e₂ : Expr} {a b : Address}
    (h₁ : evalExpr? ballotConfig F evm e₁ = .ok (.address a))
    (h₂ : evalExpr? ballotConfig F evm e₂ = .ok (.address b)) :
    evalExpr? ballotConfig F evm (.binary .ne e₁ e₂) = .ok (.bool (decide (a ≠ b))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide)]
  simp [h₁, h₂, bind, EvalResult.bind, evalBinaryOp?, value_address_beq']

/-- An address equals a masked word iff its word does. -/
theorem addr_eq_masked_iff (a : Address) (w : U256) :
    a = toAddressMasked (bitwiseAnd w solcAddrMask) ↔ a.toU256 = bitwiseAnd w solcAddrMask := by
  constructor
  · intro h; rw [h]; exact toU256_toAddressMasked_of_canonical (solcAddrMask_result_canonical w)
  · intro h; rw [← toAddressMasked_toU256 a, h]

/-! ## `proposals[i]`: the bounds check -/

theorem proposals_length (s : SlotMap) :
    ballotConfig.storageBackend.length { base := "proposals", steps := [] }
      (.dynamicArray proposalStructTy) s = .ok (s.load 2).toNat := by
  have h : storageLocLoad s (solidityAnchorWordLoc 2#256) =
      .int (Int.ofNat (s.load 2#256).toNat) :=
    storageLocLoad_uint256 s _
  simp [ballotConfig, solidityStorageBackend, solidityStorageLength?, solidityDynamicLength?,
    solidityLengthLoc?, solidityAnchor?, ballotStorageLayout_proposals,
    EvalResult.ofOption, EvalResult.bind, bind, h]

theorem inBounds_ok (s : SlotMap) (w : U256) (h : w.toNat < (s.load 2).toNat) :
    arrayIndexInBounds? ballotConfig s ballotContract.storage "proposals" []
      (.int (Int.ofNat w.toNat)) = .ok () := by
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls,
    proposals_length]
  exact h

theorem inBounds_revert (s : SlotMap) (w : U256) (h : ¬ w.toNat < (s.load 2).toNat) :
    arrayIndexInBounds? ballotConfig s ballotContract.storage "proposals" []
      (.int (Int.ofNat w.toNat)) = .revert := by
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls,
    proposals_length]
  exact Nat.le_of_not_lt h

theorem resolve_proposalF {L imms : Store} {evm : Evm fork Meter} {e : Expr} {w : U256}
    (hL : L.get? "proposals" = none)
    (he : evalExpr? ballotConfig (BF L imms) evm e = .ok (.int (Int.ofNat w.toNat)))
    (hb : w.toNat < ((ownStorage evm).load 2).toNat) {f : Ident} {ty : StorageType}
    (hty : storageTypeAt? ballotStorageDecls (propFER (.int (Int.ofNat w.toNat)) f) = some ty) :
    resolveStorageRef? ballotConfig (BF L imms) evm (proposalF e f) =
      .ok (propFER (.int (Int.ofNat w.toNat)) f, ty) := by
  refine resolveStorageRef?_ok hL ?_ hty
  have hb' := inBounds_ok _ _ hb
  simp only [evalStorageRef, proposalF, evalStorageRefSteps, evalStorageRefStep, he, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hb']

theorem resolve_proposalF_revert {L imms : Store} {evm : Evm fork Meter} {e : Expr} {w : U256}
    (hL : L.get? "proposals" = none)
    (he : evalExpr? ballotConfig (BF L imms) evm e = .ok (.int (Int.ofNat w.toNat)))
    (hb : ¬ w.toNat < ((ownStorage evm).load 2).toNat) {f : Ident} :
    resolveStorageRef? ballotConfig (BF L imms) evm (proposalF e f) = .revert := by
  have hb' := inBounds_revert _ _ hb
  unfold resolveStorageRef?
  simp only [BF, hL, proposalF, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, he,
    valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hb']

/-- `proposals[i]`'s slot, as the bytecode computes it (`2·i + keccak(2)`). -/
theorem proposalElemSlot_eq (w : U256) :
    proposalElemSlot (.int (Int.ofNat w.toNat)) = (2 : U256) * w + proposalsDataBase := by
  rw [proposalElemSlot, keyValueToWord_uint256, BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
  rw [show (2 : U256).toNat = 2 from rfl]
  omega

end Ballot
