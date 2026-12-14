import Examples.Ballot.Common
import Examples.Ballot.SteleKit

/-! # Ballot — `vote(uint256)`

The bytecode run is 137 → the `uint256` decoder (1747) → 151 → 425 (`sender.weight != 0`) → 516
(`!sender.voted`) → 586 (`SSTORE` of `voted`, `SSTORE` of `vote`, then `proposal <
proposals.length`) → 633 (the `voteCount` slot) → the checked add (1835) → 662 (`SSTORE` of
`voteCount`) → 156 `STOP`, all generated block summaries.  The failed `require`s end in the
`Error(string)` tail (449, 530 → 507); an index past the end panics (626 → 1815), as does an
overflowing add (1835).

In a static call the first `SSTORE` (pc 602) halts.  The generator emits no static variant of block
586, so that path is hand-stepped (`ballot_static_586`, the summary's steps up to the `SSTORE`).

Both `SSTORE`s of block 586 run before the bounds check, so the bounds and the operands of the add
are read from the state after them, on both sides (`voteS2`). -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The `proposal` argument. -/
abbrev voteArgWord (cd : ByteArray) : U256 := calldataWord cd 4

abbrev voteKey (cd : ByteArray) : KeyValue := .int (Int.ofNat (voteArgWord cd).toNat)

abbrev voteStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "proposal" (.int (Int.ofNat (voteArgWord cd).toNat))

theorem ballotDecode_vote_ok {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4) :
    decodeCalldata (voteTransition.params.map Param.name)
      (transitionSignature voteTransition).paramTypes cd = some (voteStore cd) :=
  decodeCalldata_uint256_ok hsz36 hbig

theorem ballotDecode_vote_none_short {cd : ByteArray} (hshort : cd.size < 36) :
    decodeCalldata (voteTransition.params.map Param.name)
      (transitionSignature voteTransition).paramTypes cd = none :=
  decodeCalldata_uint256_none_short hshort

theorem ballotDecode_vote_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (voteTransition.params.map Param.name)
      (transitionSignature voteTransition).paramTypes cd = none :=
  decodeCalldata_uint256_none_huge hbig

section States

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The caller's `voters` key. -/
abbrev vSender (evm : Evm fork Meter) : KeyValue := .address evm.message.caller

/-- After `sender.voted = true`. -/
abbrev voteS1 (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (packedSlot (vSender evm))
    (votedTrueWord ((ownStorage evm).load (packedSlot (vSender evm)))))

/-- After `sender.vote = proposal`. -/
abbrev voteS2 (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (voteS1 evm) ((ownStorage (voteS1 evm)).store
    (voterBase (vSender evm) + BitVec.ofNat 256 2) (voteArgWord cd))

/-- `proposals[proposal].voteCount`'s slot. -/
abbrev voteCountSlot (cd : ByteArray) : U256 := proposalElemSlot (voteKey cd) + BitVec.ofNat 256 1

/-- The two addends, read after the two `SSTORE`s. -/
abbrev voteCnt (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage (voteS2 evm cd)).load (voteCountSlot cd)
abbrev voteW (evm : Evm fork Meter) (cd : ByteArray) : U256 :=
  (ownStorage (voteS2 evm cd)).load (voterBase (vSender evm))

/-- After `proposals[proposal].voteCount += sender.weight`. -/
abbrev voteS3 (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage (voteS2 evm cd) ((ownStorage (voteS2 evm cd)).store (voteCountSlot cd)
    (voteCnt evm cd + voteW evm cd))

end States

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

/-- The locals after `Voter storage sender = voters[msg.sender]`. -/
abbrev voteL1 (evm : Evm fork Meter) (cd : ByteArray) : Store :=
  (voteStore cd).insert "sender" (.storageRef (voterER (vSender evm)) voterStructTy)

theorem vote_hget (evm : Evm fork Meter) (cd : ByteArray) :
    (voteL1 evm cd).get? "sender" = some (.storageRef (voterER (vSender evm)) voterStructTy) := by
  simp

theorem evalExpr_vote_proposal (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (voteL1 evm cd) imms) evm' (.var "proposal") =
      .ok (.int (Int.ofNat (voteArgWord cd).toNat)) := by
  have : (voteL1 evm cd).get? "proposal" = some (.int (Int.ofNat (voteArgWord cd).toNat)) := by
    rw [Std.HashMap.get?_insert]; simp
  simp only [evalExpr?, BF, this, EvalResult.ofOption]

theorem evalExpr_vote_weight (evm evm' : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (voteL1 evm cd) imms) evm' (.storage (aliasF "sender" "weight")) =
      .ok (.int (Int.ofNat ((ownStorage evm').load (voterBase (vSender evm))).toNat)) :=
  evalStorage_of (resolve_aliasF (vote_hget evm cd) ty_weight) (read_weight _ _)

theorem evalExpr_vote_voted (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (voteL1 evm cd) imms) evm
        (.unary .not (.storage (aliasF "sender" "voted"))) =
      .ok (.bool (decide
        (bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0))) :=
  evalExpr_not_boolWord (evalStorage_of (resolve_aliasF (vote_hget evm cd) ty_voted)
    (read_voted _ _))

theorem vote_assignVoted (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? ballotConfig (BF (voteL1 evm cd) imms) evm .storage
        (aliasF "sender" "voted") (.bool true) = .ok (BF (voteL1 evm cd) imms, voteS1 evm) :=
  assignStorage_of (resolve_aliasF (vote_hget evm cd) ty_voted) (write_voted_true _ _)

theorem vote_assignVote (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? ballotConfig (BF (voteL1 evm cd) imms) (voteS1 evm) .storage
        (aliasF "sender" "vote") (.int (Int.ofNat (voteArgWord cd).toNat)) =
      .ok (BF (voteL1 evm cd) imms, voteS2 evm cd) :=
  assignStorage_of (resolve_aliasF (vote_hget evm cd) ty_vote) (write_vote _ _ _)

/-- The prefix up to the two field writes, all passing. -/
theorem voteRequires {evm : Evm fork Meter} {cd : ByteArray} {r : ExecResult fork Meter}
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hrest : ExecBlock fork ballotConfig (BF (voteL1 evm cd) imms) evm (voteTransition.body.drop 4)
      r) :
    ExecBlock fork ballotConfig (BF (voteStore cd) imms) evm voteTransition.body r :=
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_ne_zero (evalExpr_vote_weight evm evm cd), decide_eq_true hw])) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_vote_voted, decide_eq_true hv])) hrest

/-- The prefix through both field writes (non-static). -/
theorem voteWrites {evm : Evm fork Meter} {cd : ByteArray} {r : ExecResult fork Meter}
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hs : evm.message.isStatic = false)
    (hrest : ExecBlock fork ballotConfig (BF (voteL1 evm cd) imms) (voteS2 evm cd)
      (voteTransition.body.drop 6) r) :
    ExecBlock fork ballotConfig (BF (voteStore cd) imms) evm voteTransition.body r :=
  voteRequires hwv hw hv <|
  ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (by simp [evalExpr?]; rfl) (vote_assignVoted evm cd))
    <|
  ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_vote_proposal evm _ cd)
    (vote_assignVote evm cd)) hrest

theorem ballotVoteBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hs : evm.message.isStatic = false)
    (hb : (voteArgWord cd).toNat < ((ownStorage (voteS2 evm cd)).load 2).toNat)
    (hfit : (voteCnt evm cd).toNat + (voteW evm cd).toNat < 2 ^ 256) :
    ExecTransitionBody fork ballotConfig ballotContract evm (voteStore cd)
      voteTransition.body (.returned (BF (voteL1 evm cd) imms) (voteS3 evm cd) none) imms := by
  have hr := resolve_proposalF (imms := imms) (by simp) (evalExpr_vote_proposal evm (voteS2 evm cd) cd)
    hb (tyAt_voteCount _)
  have ha := evalStorage_of hr (read_voteCount _ _)
  exact ExecFuncBody.execBlockOK <| voteWrites hwv hw hv hs <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (checkedAddSourceOk ha (evalExpr_vote_weight evm _ cd) hfit)
      (assignStorage_of hr (write_voteCount _ _ _))) ExecBlock.nil

theorem ballotVoteBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (voteStore cd)
      voteTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <| voteRequires hwv hw hv <|
    ExecBlock.consStatic (ExecStmt.assignStatic (by simp [evalExpr?]; rfl) (vote_assignVoted evm cd) hs)

theorem ballotVoteBodyReverts_weight (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0)
    (hw : ¬ (ownStorage evm).load (voterBase (vSender evm)) ≠ 0) :
    ExecTransitionBody fork ballotConfig ballotContract evm (voteStore cd)
      voteTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
  ExecBlock.consRevert (ExecStmt.requireFalse
    (by rw [evalExpr_ne_zero (evalExpr_vote_weight evm evm cd), decide_eq_false hw]))

theorem ballotVoteBodyReverts_voted (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : ¬ bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0) :
    ExecTransitionBody fork ballotConfig ballotContract evm (voteStore cd)
      voteTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consNormal (ExecStmt.letStorage (resolve_voterRef (by simp) evalExpr_sender)) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_ne_zero (evalExpr_vote_weight evm evm cd), decide_eq_true hw])) <|
  ExecBlock.consRevert (ExecStmt.requireFalse (by rw [evalExpr_vote_voted, decide_eq_false hv]))

theorem ballotVoteBodyReverts_oob (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hs : evm.message.isStatic = false)
    (hb : ¬ (voteArgWord cd).toNat < ((ownStorage (voteS2 evm cd)).load 2).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm (voteStore cd)
      voteTransition.body .reverted imms := by
  have hr := resolve_proposalF_revert (imms := imms) (f := "voteCount") (by simp)
    (evalExpr_vote_proposal evm (voteS2 evm cd) cd) hb
  have ha := evalStorage_revert hr
  refine ExecFuncBody.execBlockRevert <| voteWrites hwv hw hv hs <|
    ExecBlock.consRevert (ExecStmt.assignExprRevert ?_)
  simp only [u256, evalExpr?, ha, bind, EvalResult.bind]

theorem ballotVoteBodyReverts_overflow (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0)
    (hw : (ownStorage evm).load (voterBase (vSender evm)) ≠ 0)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (vSender evm))) (255 : U256) = 0)
    (hs : evm.message.isStatic = false)
    (hb : (voteArgWord cd).toNat < ((ownStorage (voteS2 evm cd)).load 2).toNat)
    (hover : 2 ^ 256 ≤ (voteCnt evm cd).toNat + (voteW evm cd).toNat) :
    ExecTransitionBody fork ballotConfig ballotContract evm (voteStore cd)
      voteTransition.body .reverted imms := by
  have hr := resolve_proposalF (imms := imms) (by simp) (evalExpr_vote_proposal evm (voteS2 evm cd) cd)
    hb (tyAt_voteCount _)
  have ha := evalStorage_of hr (read_voteCount _ _)
  exact ExecFuncBody.execBlockRevert <| voteWrites hwv hw hv hs <|
    ExecBlock.consRevert (ExecStmt.assignExprRevert
      (checkedAddSourceOverflow ha (evalExpr_vote_weight evm _ cd) hover))

end Stele

/-! ## The bytecode runs -/

/-- Static mode: block 586's first `SSTORE` (pc 602) halts.  The steps of `ballot_block_586_taken`
    up to that `SSTORE`, which then halts instead of writing. -/
theorem ballot_static_586 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat}
    {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256}
    {R : List U256} (hstack : R.length + 7 ≤ 1024) (hs : msg.isStatic = true)
    (h : RD fork ballotBytecode msg g e0 586 (x0 :: x1 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 586) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (255 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.not d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.or d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head
  have d14 := d13.next 1 rfl
  exact r14.sstoreStatic d14.head hs

theorem zero_sub_ne {x : U256} (h : x ≠ 0) : (0 : U256) - x ≠ 0 := by
  intro h'; apply h; bv_omega

theorem zero_sub_eq {x : U256} (h : ¬ x ≠ 0) : (0 : U256) - x = 0 := by
  rw [not_not.mp h]; rfl

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

omit hF in
/-- The caller's `voters` slot, as the bytecode hashes it. -/
theorem vote_keccak :
    keccak (wordBytes msg.caller.toU256 ++ wordBytes 1) =
      voterBase (vSender (startFrame msg state substate g)) := rfl

theorem ballotVoteX_decoded (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hreach : AtEntry fork msg state substate g 137) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 425
      (voteArgWord msg.data :: 156 :: [solcSelectorWord msg]) solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, h151⟩ := decUintOk hF (ballot_block_137 hF (by rd_ov) h)
    (lenCheckOk msg hsz36 hbig hsize) (by jump_dest) (by simp)
  exact ⟨_, ballot_block_151 hF (by rd_ov) h151⟩

/-- The hash memory of `voters[msg.sender]`. -/
abbrev voteMem (msg : Message fork) : ByteArray :=
  writeWord (writeWord solcFreePtrMem 0 msg.caller.toU256) 32 1

theorem ballotVoteX_weightRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : ¬ (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hreach : AtEntry fork msg state substate g 137) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotVoteX_decoded hF hsz36 hbig hsize hreach
  rw [storage_initState_load] at hw
  obtain ⟨_, -, h1⟩ := ballot_block_425_fallthrough hF (by rd_ov)
    (hashHolds memOk_solcFreePtrMem _ _) (hashSize _ _)
    (by rw [vote_keccak (state := state) (substate := substate) (g := g)]; exact zero_sub_eq hw) h
  have m1 : MemOk (voteMem msg) := by mem_ok
  have h2 := ballot_block_449 hF (m451 := 128) (by rd_ov) m1.2 h1
  exact errRevert hF (by simp only [ballot_block_449_memory]; mem_ok) h2 (by simp)

/-- `sender.weight != 0`: at the voted check (pc 516). -/
theorem ballotVoteX_afterWeight (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hreach : AtEntry fork msg state substate g 137) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 516
      (voterBase (vSender (startFrame msg state substate g)) :: voteArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) (voteMem msg) .empty state C := by
  obtain ⟨_, h⟩ := ballotVoteX_decoded hF hsz36 hbig hsize hreach
  rw [storage_initState_load] at hw
  obtain ⟨_, -, h1⟩ := ballot_block_425_taken hF (by rd_ov)
    (hashHolds memOk_solcFreePtrMem _ _) (hashSize _ _)
    (by rw [vote_keccak (state := state) (substate := substate) (g := g)]; exact zero_sub_ne hw) h
  simp only [ballot_block_425_taken_stack, ballot_block_425_taken_memory,
    vote_keccak (state := state) (substate := substate) (g := g)] at h1
  exact ⟨_, h1⟩

theorem ballotVoteX_votedRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : ¬ bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hreach : AtEntry fork msg state substate g 137) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotVoteX_afterWeight hF hsz36 hbig hsize hw hreach
  rw [storage_initState_load] at hv
  obtain ⟨_, -, h1⟩ := ballot_block_516_fallthrough hF (by rd_ov)
    (by rw [u256_land_comm]; exact isZero_eq_zero_of_ne hv) h
  have m1 : MemOk (voteMem msg) := by mem_ok
  have h2 := ballot_block_530 hF (m532 := 128) (by rd_ov) m1.2 h1
  exact errRevert hF (by simp only [ballot_block_530_memory]; mem_ok) h2 (by simp)

/-- `!sender.voted`: at the two field writes (pc 586). -/
theorem ballotVoteX_afterVoted (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hreach : AtEntry fork msg state substate g 137) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 586
      (voterBase (vSender (startFrame msg state substate g)) :: voteArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) (voteMem msg) .empty state C := by
  obtain ⟨_, h⟩ := ballotVoteX_afterWeight hF hsz36 hbig hsize hw hreach
  rw [storage_initState_load] at hv
  obtain ⟨_, -, h1⟩ := ballot_block_516_taken hF (by rd_ov)
    (by rw [u256_land_comm]; show isZero (bitwiseAnd (solcSlotWord state msg
      (packedSlot (vSender (startFrame msg state substate g)))) 255) ≠ 0; rw [hv]; decide) h
  exact ⟨_, h1⟩

theorem ballotVoteX_static (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 137) :
    RDstatic fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotVoteX_afterVoted hF hsz36 hbig hsize hw hv hreach
  ballot_static_586 hF (by rd_ov) hs h

/-- The state after block 586's two `SSTORE`s, as the Stele writes give it. -/
abbrev voteSt2 (msg : Message fork) (state : TransactionState) (substate : Substate) (g : Nat) :
    TransactionState :=
  sstoreState (sstoreState state msg.currentTarget
      (U256.toBeBytes (packedSlot (vSender (startFrame msg state substate g))))
      (votedTrueWord ((ownStorage (startFrame msg state substate g)).load
        (packedSlot (vSender (startFrame msg state substate g))))))
    msg.currentTarget
    (U256.toBeBytes (voterBase (vSender (startFrame msg state substate g)) + BitVec.ofNat 256 2))
    (voteArgWord msg.data)

omit hF in
theorem vote_st2_eq :
    sstoreState (sstoreState state msg.currentTarget
        (U256.toBeBytes ((1 : U256) + voterBase (vSender (startFrame msg state substate g))))
        (bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256))
          (state.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) +
            voterBase (vSender (startFrame msg state substate g))))))))
      msg.currentTarget
      (U256.toBeBytes (voterBase (vSender (startFrame msg state substate g)) + (2 : U256)))
      (voteArgWord msg.data) = voteSt2 msg state substate g := by
  have e1 : (1 : U256) + voterBase (vSender (startFrame msg state substate g)) =
      packedSlot (vSender (startFrame msg state substate g)) := BitVec.add_comm _ _
  have e2 : bitwiseOr (1 : U256) (bitwiseAnd (bitwiseNot (255 : U256))
      (state.getStorage msg.currentTarget
        (U256.toBeBytes (packedSlot (vSender (startFrame msg state substate g)))))) =
      votedTrueWord ((ownStorage (startFrame msg state substate g)).load
        (packedSlot (vSender (startFrame msg state substate g)))) := by
    rw [storage_initState_load]
    simp only [votedTrueWord, solcSlotWord, bitwiseOr, bitwiseAnd]
    rw [BitVec.or_comm, BitVec.and_comm]
  have e3 : voterBase (vSender (startFrame msg state substate g)) + (2 : U256) =
      voterBase (vSender (startFrame msg state substate g)) + BitVec.ofNat 256 2 := rfl
  rw [e1, e2, e3]

omit hF in
theorem vote_st2_equiv :
    EVM.StateEquiv (voteSt2 msg state substate g)
      (voteS2 (startFrame msg state substate g) msg.data).state :=
  storeEquiv (E := voteS1 (startFrame msg state substate g))
    (storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _) _ _

omit hF in
theorem vote_st2_load (k : U256) :
    (voteSt2 msg state substate g).getStorage msg.currentTarget (U256.toBeBytes k) =
      (ownStorage (voteS2 (startFrame msg state substate g) msg.data)).load k :=
  loadEquiv vote_st2_equiv k

/-- After the writes: at the bounds check's two exits. -/
theorem ballotVoteX_oob (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hs : msg.isStatic = false)
    (hb : ¬ (voteArgWord msg.data).toNat <
      ((ownStorage (voteS2 (startFrame msg state substate g) msg.data)).load 2).toNat)
    (hreach : AtEntry fork msg state substate g 137) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotVoteX_afterVoted hF hsz36 hbig hsize hw hv hreach
  rw [← vote_st2_load] at hb
  obtain ⟨_, -, h1⟩ := ballot_block_586_fallthrough hF (by rd_ov) hs
    (by rw [vote_st2_eq]; exact ult_zero (Nat.le_of_not_lt hb)) h
  exact ballot_block_1815 hF (by rd_ov) (ballot_block_626 hF (by rd_ov) h1)

/-- In range: at the checked add (pc 1835). -/
theorem ballotVoteX_atAdd (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hs : msg.isStatic = false)
    (hb : (voteArgWord msg.data).toNat <
      ((ownStorage (voteS2 (startFrame msg state substate g) msg.data)).load 2).toNat)
    (hreach : AtEntry fork msg state substate g 137) :
    ∃ C mem, RD fork ballotBytecode msg g (startFrame msg state substate g) 1835
      (voteCnt (startFrame msg state substate g) msg.data ::
        voteW (startFrame msg state substate g) msg.data :: 662 :: 0 :: voteCountSlot msg.data ::
        voteW (startFrame msg state substate g) msg.data ::
        voterBase (vSender (startFrame msg state substate g)) :: voteArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) mem .empty (voteSt2 msg state substate g) C := by
  obtain ⟨_, h⟩ := ballotVoteX_afterVoted hF hsz36 hbig hsize hw hv hreach
  rw [← vote_st2_load] at hb
  obtain ⟨_, -, h1⟩ := ballot_block_586_taken hF (by rd_ov) hs
    (by rw [vote_st2_eq]; exact ult_one hb ▸ by decide) h
  simp only [ballot_block_586_taken_stack, vote_st2_eq] at h1
  have m1 : MemOk (voteMem msg) := by mem_ok
  obtain ⟨_, -, h2⟩ := ballot_block_633 hF (by rd_ov) (holds_writeWord m1.1 0 2)
    (size_wordBytes _) h1
  have hslot : (1 : U256) + ((2 : U256) * voteArgWord msg.data + keccak (wordBytes 2)) =
      voteCountSlot msg.data := by
    rw [voteCountSlot, proposalElemSlot_eq, BitVec.add_comm]; rfl
  simp only [ballot_block_633_stack, hslot, vote_st2_load] at h2
  exact ⟨_, _, h2⟩

theorem ballotVoteX_overflow (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hs : msg.isStatic = false)
    (hb : (voteArgWord msg.data).toNat <
      ((ownStorage (voteS2 (startFrame msg state substate g) msg.data)).load 2).toNat)
    (hover : 2 ^ 256 ≤ (voteCnt (startFrame msg state substate g) msg.data).toNat +
      (voteW (startFrame msg state substate g) msg.data).toNat)
    (hreach : AtEntry fork msg state substate g 137) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, _, h⟩ := ballotVoteX_atAdd hF hsz36 hbig hsize hw hv hs hb hreach
  checkedAddRevert hF h (by omega) (by simp)

theorem ballotVoteX_success (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hs : msg.isStatic = false)
    (hb : (voteArgWord msg.data).toNat <
      ((ownStorage (voteS2 (startFrame msg state substate g) msg.data)).load 2).toNat)
    (hfit : (voteCnt (startFrame msg state substate g) msg.data).toNat +
      (voteW (startFrame msg state substate g) msg.data).toNat < 2 ^ 256)
    (hreach : AtEntry fork msg state substate g 137) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState (voteSt2 msg state substate g) msg.currentTarget
        (U256.toBeBytes (voteCountSlot msg.data))
        (voteCnt (startFrame msg state substate g) msg.data +
          voteW (startFrame msg state substate g) msg.data)) .empty := by
  obtain ⟨_, _, h⟩ := ballotVoteX_atAdd hF hsz36 hbig hsize hw hv hs hb hreach
  obtain ⟨_, h1⟩ := checkedAdd hF h (by omega) (by jump_dest) (by simp)
  obtain ⟨_, -, h2⟩ := ballot_block_662 hF hs (by jump_dest) h1
  rw [BitVec.add_comm (voteW _ _)] at h2
  exact ballot_block_156 hF h2

end Runs

/-! ## Refinement -/

theorem ballotDispatch_vote {cd : ByteArray} (hsel : (voteSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some voteTransition := by
  have hcd : cd.extract 0 4 = voteSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

/-- `vote(uint256)` refines its transition. -/
theorem ballotVoteBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg voteSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachVote hF (state := state) (substate := substate) hcode held
    hwv hsize hsel
  have hsz4 := selIs_size rfl hsel
  have hd := ballotDispatch_vote hsel
  by_cases hsz36 : 36 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · have hdec := ballotDecode_vote_ok hsz36 hbig
      by_cases hw : (ownStorage (startFrame msg state substate g)).load
          (voterBase (vSender (startFrame msg state substate g))) ≠ 0
      · by_cases hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
            (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0
        · cases hs : msg.isStatic
          · by_cases hb : (voteArgWord msg.data).toNat <
                ((ownStorage (voteS2 (startFrame msg state substate g) msg.data)).load 2).toNat
            · by_cases hfit : (voteCnt (startFrame msg state substate g) msg.data).toNat +
                  (voteW (startFrame msg state substate g) msg.data).toNat < 2 ^ 256
              · exact (ballotVoteX_success hF hsz36 hbig hsize hw hv hs hb hfit
                  hreach).reEquivExecutionGen hd hdec
                  (ballotVoteBodyReturns (imms := ∅) _ msg.data hwv hw hv hs hb hfit)
                  (storeEquiv (E := voteS2 (startFrame msg state substate g) msg.data)
                    vote_st2_equiv _ _)
                  voidReturnEquiv
              · exact (ballotVoteX_overflow hF hsz36 hbig hsize hw hv hs hb (by omega)
                  hreach).reEquivExecutionRevert hd hdec
                  (ballotVoteBodyReverts_overflow (imms := ∅) _ msg.data hwv hw hv hs hb
                    (by omega))
            · exact (ballotVoteX_oob hF hsz36 hbig hsize hw hv hs hb
                hreach).reEquivExecutionRevert hd hdec
                (ballotVoteBodyReverts_oob (imms := ∅) _ msg.data hwv hw hv hs hb)
          · exact (ballotVoteX_static hF hsz36 hbig hsize hw hv hs hreach).reEquivStaticHalt hd
              hdec (ballotVoteBodyStatic (imms := ∅) _ msg.data hwv hw hv hs)
        · exact (ballotVoteX_votedRevert hF hsz36 hbig hsize hw hv
            hreach).reEquivExecutionRevert hd hdec
            (ballotVoteBodyReverts_voted (imms := ∅) _ msg.data hwv hw hv)
      · exact (ballotVoteX_weightRevert hF hsz36 hbig hsize hw hreach).reEquivExecutionRevert hd
          hdec (ballotVoteBodyReverts_weight (imms := ∅) _ msg.data hwv hw)
    · exact (let ⟨_, h⟩ := hreach
        decUintShort hF (ballot_block_137 hF (by rd_ov) h) (lenCheckHuge msg (by omega) hsize)
          (by simp)).reEquivDecodingFailed hd (ballotDecode_vote_none_huge (by omega))
  · exact (let ⟨_, h⟩ := hreach
      decUintShort hF (ballot_block_137 hF (by rd_ov) h) (lenCheckShort msg hsz4 (by omega) hsize)
        (by simp)).reEquivDecodingFailed hd (ballotDecode_vote_none_short (by omega))

end Ballot
