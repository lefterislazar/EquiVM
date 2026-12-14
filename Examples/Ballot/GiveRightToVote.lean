import Examples.Ballot.Common
import Examples.Ballot.SteleKit

/-! # Ballot — `giveRightToVote(address)`

The bytecode run is 286 → the `address` decoder (1770) → 300 → 1425 (`msg.sender == chairperson`)
→ 1531 (`!voters[voter].voted`) → 1639 (`voters[voter].weight == 0`) → 1672 (`SSTORE` of the
weight) → 156 `STOP`, all generated block summaries; the failed `require`s end in the
`Error(string)` tail (1443, 1568 → 507) or a plain `REVERT` (1669).

In a static call the `SSTORE` at 1698 halts.  The generator emits no static variant of block 1672,
so that path is hand-stepped (`ballot_static_1672`, the summary's steps up to the `SSTORE`). -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Arguments and the Stele body -/

/-- The raw ABI word of the `voter` argument. -/
abbrev grArgWord (cd : ByteArray) : U256 := calldataWord cd 4

abbrev grKey (cd : ByteArray) : KeyValue := .address (toAddressMasked (grArgWord cd))

abbrev grStore (cd : ByteArray) : Store :=
  (∅ : Store).insert "voter" (.address (toAddressMasked (grArgWord cd)))

/-- `msg.sender == chairperson`, on a slot map. -/
abbrev grChairOk (s : SlotMap) (caller : Address) : Prop :=
  caller = toAddressMasked (bitwiseAnd (s.load 0) solcAddrMask)

/-- After `voters[voter].weight = 1`. -/
abbrev grAfter {Meter : Type} (evm : Evm fork Meter) (cd : ByteArray) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store (voterBase (grKey cd)) 1)

theorem ballotDecode_giveRightToVote_ok {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (grArgWord cd).toNat < 2 ^ 160) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes cd = some (grStore cd) := by
  show decodeCalldata ["voter"] [.elem .address] cd = _
  rw [decodeCalldata_address_ok hsz36 hbig (addressModulus_eq ▸ hcanon),
    toBE_twenty_eq_toAddressMasked]

theorem ballotDecode_giveRightToVote_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 36) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes cd = none :=
  decodeCalldata_address_none_short hsz4 hshort

theorem ballotDecode_giveRightToVote_none_noncanon {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (grArgWord cd).toNat < 2 ^ 160) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes cd = none :=
  decodeCalldata_address_none_noncanon hsz36 hbig (addressModulus_eq ▸ hnc)

theorem ballotDecode_giveRightToVote_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (giveRightToVoteTransition.params.map Param.name)
      (transitionSignature giveRightToVoteTransition).paramTypes cd = none :=
  decodeCalldata_address_none_huge hbig

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {imms : Store}

theorem evalExpr_giveRight_voter (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (grStore cd) imms) evm (.var "voter") =
      .ok (.address (toAddressMasked (grArgWord cd))) := by
  simp [evalExpr?, EvalResult.ofOption]

theorem evalExpr_giveRight_chair (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (grStore cd) imms) evm
        (.binary .eq sender (.storage chairpersonRef)) =
      .ok (.bool (decide (grChairOk (ownStorage evm) evm.message.caller))) :=
  evalExpr_eq_addr evalExpr_sender (evalExpr_chairperson (by simp))

theorem evalExpr_giveRight_notVoted (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (grStore cd) imms) evm
        (.unary .not (.storage (voterF (.var "voter") "voted"))) =
      .ok (.bool (decide
        (bitwiseAnd ((ownStorage evm).load (packedSlot (grKey cd))) (255 : U256) = 0))) :=
  evalExpr_not_boolWord (evalStorage_of
    (resolve_voterF (by simp) (evalExpr_giveRight_voter evm cd) (tyAt_voted _)) (read_voted _ _))

theorem evalExpr_giveRight_weightZero (evm : Evm fork Meter) (cd : ByteArray) :
    evalExpr? ballotConfig (BF (grStore cd) imms) evm
        (.binary .eq (.storage (voterF (.var "voter") "weight")) (.intLit 0)) =
      .ok (.bool (decide ((ownStorage evm).load (voterBase (grKey cd)) = 0))) :=
  evalExpr_eq_zero (evalStorage_of
    (resolve_voterF (by simp) (evalExpr_giveRight_voter evm cd) (tyAt_weight _)) (read_weight _ _))

theorem giveRightAssign (evm : Evm fork Meter) (cd : ByteArray) :
    assignStorageRef? ballotConfig (BF (grStore cd) imms) evm .storage
        (voterF (.var "voter") "weight") (.int (Int.ofNat (1 : U256).toNat)) =
      .ok (BF (grStore cd) imms, grAfter evm cd) :=
  assignStorage_of (resolve_voterF (by simp) (evalExpr_giveRight_voter evm cd) (tyAt_weight _))
    (write_weight _ _ 1)

theorem evalExpr_one (F : Frame) (evm : Evm fork Meter) :
    evalExpr? ballotConfig F evm (.intLit 1) = .ok (.int (Int.ofNat (1 : U256).toNat)) := by
  simp [evalExpr?]; rfl

/-- The prefix of `require`s, all passing. -/
theorem giveRightRequires {evm : Evm fork Meter} {cd : ByteArray} {r : ExecResult fork Meter}
    (hwv : evm.message.value = 0) (hc : grChairOk (ownStorage evm) evm.message.caller)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (grKey cd))) (255 : U256) = 0)
    (hw : (ownStorage evm).load (voterBase (grKey cd)) = 0)
    (hrest : ExecBlock fork ballotConfig (BF (grStore cd) imms) evm
      [.assign .storage (voterF (.var "voter") "weight") (.intLit 1)] r) :
    ExecBlock fork ballotConfig (BF (grStore cd) imms) evm giveRightToVoteTransition.body r :=
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_giveRight_chair, decide_eq_true hc])) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_giveRight_notVoted, decide_eq_true hv])) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_giveRight_weightZero, decide_eq_true hw])) hrest

theorem ballotGiveRightToVoteBodyReturns (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hc : grChairOk (ownStorage evm) evm.message.caller)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (grKey cd))) (255 : U256) = 0)
    (hw : (ownStorage evm).load (voterBase (grKey cd)) = 0) (hs : evm.message.isStatic = false) :
    ExecTransitionBody fork ballotConfig ballotContract evm (grStore cd)
      giveRightToVoteTransition.body (.returned (BF (grStore cd) imms) (grAfter evm cd) none)
      imms :=
  ExecFuncBody.execBlockOK <| giveRightRequires hwv hc hv hw <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs) (evalExpr_one _ evm) (giveRightAssign evm cd))
      ExecBlock.nil

theorem ballotGiveRightToVoteBodyStatic (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hc : grChairOk (ownStorage evm) evm.message.caller)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (grKey cd))) (255 : U256) = 0)
    (hw : (ownStorage evm).load (voterBase (grKey cd)) = 0) (hs : evm.message.isStatic = true) :
    ExecTransitionBody fork ballotConfig ballotContract evm (grStore cd)
      giveRightToVoteTransition.body .staticViolation imms :=
  ExecFuncBody.execBlockStatic <| giveRightRequires hwv hc hv hw <|
    ExecBlock.consStatic (ExecStmt.assignStatic (evalExpr_one _ evm) (giveRightAssign evm cd) hs)

theorem ballotGiveRightToVoteBodyReverts_chair (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hc : ¬ grChairOk (ownStorage evm) evm.message.caller) :
    ExecTransitionBody fork ballotConfig ballotContract evm (grStore cd)
      giveRightToVoteTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consRevert (ExecStmt.requireFalse
    (by rw [evalExpr_giveRight_chair, decide_eq_false hc]))

theorem ballotGiveRightToVoteBodyReverts_voted (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hc : grChairOk (ownStorage evm) evm.message.caller)
    (hv : ¬ bitwiseAnd ((ownStorage evm).load (packedSlot (grKey cd))) (255 : U256) = 0) :
    ExecTransitionBody fork ballotConfig ballotContract evm (grStore cd)
      giveRightToVoteTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_giveRight_chair, decide_eq_true hc])) <|
  ExecBlock.consRevert (ExecStmt.requireFalse
    (by rw [evalExpr_giveRight_notVoted, decide_eq_false hv]))

theorem ballotGiveRightToVoteBodyReverts_weight (evm : Evm fork Meter) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hc : grChairOk (ownStorage evm) evm.message.caller)
    (hv : bitwiseAnd ((ownStorage evm).load (packedSlot (grKey cd))) (255 : U256) = 0)
    (hw : ¬ (ownStorage evm).load (voterBase (grKey cd)) = 0) :
    ExecTransitionBody fork ballotConfig ballotContract evm (grStore cd)
      giveRightToVoteTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
  ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_giveRight_chair, decide_eq_true hc])) <|
  ExecBlock.consNormal (ExecStmt.requireTrue
    (by rw [evalExpr_giveRight_notVoted, decide_eq_true hv])) <|
  ExecBlock.consRevert (ExecStmt.requireFalse
    (by rw [evalExpr_giveRight_weightZero, decide_eq_false hw]))

end Stele

/-! ## The bytecode runs -/

/-- Static mode: block 1672's `SSTORE` (pc 1698) halts.  The steps of `ballot_block_1672` up to
    the `SSTORE`, which then halts instead of writing. -/
theorem ballot_static_1672 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat}
    {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 : U256}
    {R : List U256} {kb1697 : ByteArray}
    (hstack : R.length + 5 ≤ 1024)
    (hk1697 : Holds (writeWord (writeWord mem (0 : U256) (bitwiseAnd ((bitwiseShl (160 : U256)
      (1 : U256)) - (1 : U256)) x0)) (32 : U256) (1 : U256)) 0 kb1697)
    (hks1697 : kb1697.size = 64)
    (hs : msg.isStatic = true)
    (h : RD fork ballotBytecode msg g e0 1672 (x0 :: x1 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1672) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (1 : U256) d2.head d2.data (by rd_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (160 : U256) d3.head d3.data (by rd_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by rd_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by rd_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.mstoreW d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (1 : U256) d11.head d11.data (by rd_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (32 : U256) d12.head d12.data (by rd_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by rd_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head
  have d15 := d14.next 1 rfl
  have r16 := r15.mstoreW d15.head
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (64 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap1 d17.head
  have d18 := d17.next 1 rfl
  have r19 := r18.swap2 d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.keccakHolds d19.head hk1697 hks1697 rfl
  have d20 := d19.next 1 rfl
  exact r20.sstoreStatic d20.head hs

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

theorem ballotGiveRightToVoteX_toDecoder (hreach : AtEntry fork msg state substate g 286) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 1770
      (4 :: BitVec.ofNat 256 msg.data.size :: 300 :: 156 :: [solcSelectorWord msg])
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := hreach
  ⟨_, ballot_block_286 hF (by rd_ov) h⟩

/-- Decoded `voter`: at the chairperson check (pc 1425). -/
theorem ballotGiveRightToVoteX_decoded (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 286) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 1425
      (grArgWord msg.data :: 156 :: [solcSelectorWord msg]) solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_toDecoder hF hreach
  obtain ⟨_, h300⟩ := decAddrOk hF h (lenCheckOk msg hsz36 hbig hsize) hcanon (by jump_dest)
    (by simp)
  exact ⟨_, ballot_block_300 hF (by rd_ov) h300⟩

omit hF in
theorem giveRight_keccak {cd : ByteArray} (hcanon : (grArgWord cd).toNat < 2 ^ 160) :
    keccak (wordBytes (grArgWord cd) ++ wordBytes 1) = voterBase (grKey cd) := by
  simp only [voterBase, mapSlot, keyValueToWord, addrWord hcanon]

omit hF in
theorem giveRight_chairWord {s : SlotMap} {a : Address} :
    grChairOk s a ↔ a.toU256 = bitwiseAnd (s.load 0) solcAddrMask :=
  addr_eq_masked_iff _ _

/-- The hash memory of `voters[voter]`. -/
abbrev grMem (cd : ByteArray) : ByteArray :=
  writeWord (writeWord solcFreePtrMem 0 (grArgWord cd)) 32 1

/-- The chairperson check passes: at the voted check (pc 1531). -/
theorem ballotGiveRightToVoteX_afterChair (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hreach : AtEntry fork msg state substate g 286) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 1531
      (grArgWord msg.data :: 156 :: [solcSelectorWord msg]) solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_decoded hF hsz36 hbig hsize hcanon hreach
  rw [giveRight_chairWord, storage_initState_load] at hc
  obtain ⟨_, -, h1⟩ := ballot_block_1425_taken hF (by rd_ov)
    (by rw [solcAddrMask_build', u256_land_comm solcAddrMask, ← hc, uInt256_eq_self]; decide) h
  exact ⟨_, h1⟩

theorem ballotGiveRightToVoteX_chairRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : ¬ grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hreach : AtEntry fork msg state substate g 286) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_decoded hF hsz36 hbig hsize hcanon hreach
  rw [giveRight_chairWord, storage_initState_load] at hc
  obtain ⟨_, -, h1⟩ := ballot_block_1425_fallthrough hF (by rd_ov)
    (by
      rw [solcAddrMask_build', u256_land_comm solcAddrMask]
      exact uInt256_eq_zero_of_ne fun h1 => hc (uInt256_eq_one_eq h1)) h
  have h2 := ballot_block_1443 hF (m1445 := 128) (by rd_ov) memOk_solcFreePtrMem.2 h1
  exact errRevert hF (by simp only [ballot_block_1443_memory]; mem_ok) h2 (by simp)

/-- The voted check passes: at the weight check (pc 1639). -/
theorem ballotGiveRightToVoteX_afterNotVoted (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (grKey msg.data))) (255 : U256) = 0)
    (hreach : AtEntry fork msg state substate g 286) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 1639
      (grArgWord msg.data :: 156 :: [solcSelectorWord msg]) (grMem msg.data) .empty state C := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_afterChair hF hsz36 hbig hsize hcanon hc hreach
  rw [storage_initState_load] at hv
  obtain ⟨_, -, h1⟩ := ballot_block_1531_taken hF (by rd_ov)
    (by rw [maskR hcanon]; exact hashHolds memOk_solcFreePtrMem _ _) (hashSize _ _)
    (by
      rw [giveRight_keccak hcanon, u256_land_comm]
      show isZero (bitwiseAnd (solcSlotWord state msg (packedSlot (grKey msg.data))) 255) ≠ 0
      rw [hv]; decide) h
  simp only [ballot_block_1531_taken_memory, maskR hcanon] at h1
  exact ⟨_, h1⟩

theorem ballotGiveRightToVoteX_votedRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hv : ¬ bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (grKey msg.data))) (255 : U256) = 0)
    (hreach : AtEntry fork msg state substate g 286) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_afterChair hF hsz36 hbig hsize hcanon hc hreach
  rw [storage_initState_load] at hv
  obtain ⟨_, -, h1⟩ := ballot_block_1531_fallthrough hF (by rd_ov)
    (by rw [maskR hcanon]; exact hashHolds memOk_solcFreePtrMem _ _) (hashSize _ _)
    (by
      rw [giveRight_keccak hcanon, u256_land_comm]
      exact isZero_eq_zero_of_ne hv) h
  simp only [ballot_block_1531_fallthrough_memory, maskR hcanon] at h1
  have m1 : MemOk (grMem msg.data) := by mem_ok
  have h2 := ballot_block_1568 hF (m1570 := 128) (by rd_ov) m1.2 h1
  exact errRevert hF (by simp only [ballot_block_1568_memory]; mem_ok) h2 (by simp)

/-- At the `SSTORE` block (pc 1672). -/
theorem ballotGiveRightToVoteX_at1672 (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (grKey msg.data))) (255 : U256) = 0)
    (hw : (ownStorage (startFrame msg state substate g)).load (voterBase (grKey msg.data)) = 0)
    (hreach : AtEntry fork msg state substate g 286) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 1672
      (grArgWord msg.data :: 156 :: [solcSelectorWord msg])
      (writeWord (writeWord (grMem msg.data) 0 (grArgWord msg.data)) 32 1) .empty state C := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_afterNotVoted hF hsz36 hbig hsize hcanon hc hv hreach
  rw [storage_initState_load] at hw
  have m1 : MemOk (grMem msg.data) := by mem_ok
  obtain ⟨_, -, h1⟩ := ballot_block_1639_taken hF (by rd_ov)
    (by rw [maskR hcanon]; exact hashHolds m1 _ _) (hashSize _ _)
    (by
      rw [giveRight_keccak hcanon]
      show isZero (solcSlotWord state msg (voterBase (grKey msg.data))) ≠ 0
      rw [hw]; decide) h
  simp only [ballot_block_1639_taken_memory, maskR hcanon] at h1
  exact ⟨_, h1⟩

theorem ballotGiveRightToVoteX_weightRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (grKey msg.data))) (255 : U256) = 0)
    (hw : ¬ (ownStorage (startFrame msg state substate g)).load (voterBase (grKey msg.data)) = 0)
    (hreach : AtEntry fork msg state substate g 286) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_afterNotVoted hF hsz36 hbig hsize hcanon hc hv hreach
  rw [storage_initState_load] at hw
  have m1 : MemOk (grMem msg.data) := by mem_ok
  obtain ⟨_, -, h1⟩ := ballot_block_1639_fallthrough hF (by rd_ov)
    (by rw [maskR hcanon]; exact hashHolds m1 _ _) (hashSize _ _)
    (by rw [giveRight_keccak hcanon]; exact isZero_eq_zero_of_ne hw) h
  exact ballot_block_1669 hF (by rd_ov) h1

/-- All checks pass, non-static: the weight is stored and the call stops. -/
theorem ballotGiveRightToVoteX_success (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (grKey msg.data))) (255 : U256) = 0)
    (hw : (ownStorage (startFrame msg state substate g)).load (voterBase (grKey msg.data)) = 0)
    (hs : msg.isStatic = false) (hreach : AtEntry fork msg state substate g 286) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState state msg.currentTarget (U256.toBeBytes (voterBase (grKey msg.data))) 1)
      .empty := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_at1672 hF hsz36 hbig hsize hcanon hc hv hw hreach
  have m1 : MemOk (writeWord (writeWord (grMem msg.data) 0 (grArgWord msg.data)) 32 1) := by mem_ok
  obtain ⟨_, -, h1⟩ := ballot_block_1672 hF (by rd_ov)
    (by rw [maskL hcanon]; exact hashHolds m1 _ _) (hashSize _ _) hs (by jump_dest) h
  rw [giveRight_keccak hcanon] at h1
  exact ballot_block_156 hF h1

theorem ballotGiveRightToVoteX_static (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (grArgWord msg.data).toNat < 2 ^ 160)
    (hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (grKey msg.data))) (255 : U256) = 0)
    (hw : (ownStorage (startFrame msg state substate g)).load (voterBase (grKey msg.data)) = 0)
    (hs : msg.isStatic = true) (hreach : AtEntry fork msg state substate g 286) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotGiveRightToVoteX_at1672 hF hsz36 hbig hsize hcanon hc hv hw hreach
  have m1 : MemOk (writeWord (writeWord (grMem msg.data) 0 (grArgWord msg.data)) 32 1) := by mem_ok
  exact ballot_static_1672 hF (by rd_ov) (by rw [maskL hcanon]; exact hashHolds m1 _ _)
    (hashSize _ _) hs h

theorem ballotGiveRightToVoteX_shortarg (hsz4 : 4 ≤ msg.data.size) (hshort : msg.data.size < 36)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 286) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotGiveRightToVoteX_toDecoder hF hreach
  decAddrShort hF h (lenCheckShort msg hsz4 hshort hsize) (by simp)

theorem ballotGiveRightToVoteX_hugearg (hbig : 2 ^ 255 + 4 ≤ msg.data.size)
    (hsize : msg.data.size < 2 ^ 256) (hreach : AtEntry fork msg state substate g 286) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotGiveRightToVoteX_toDecoder hF hreach
  decAddrShort hF h (lenCheckHuge msg hbig hsize) (by simp)

theorem ballotGiveRightToVoteX_noncanon (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hnc : ¬ (grArgWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 286) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := ballotGiveRightToVoteX_toDecoder hF hreach
  decAddrNoncanon hF h (lenCheckOk msg hsz36 hbig hsize) hnc (by simp)

end Runs

/-! ## Refinement -/

theorem ballotDispatch_giveRightToVote {cd : ByteArray}
    (hsel : (giveRightToVoteSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some giveRightToVoteTransition := by
  have hcd : cd.extract 0 4 = giveRightToVoteSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

/-- `giveRightToVote(address)` refines its transition. -/
theorem ballotGiveRightToVoteBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256)
    (hsel : selIs msg giveRightToVoteSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachGiveRightToVote hF (state := state) (substate := substate) hcode held
    hwv hsize hsel
  have hsz4 := selIs_size rfl hsel
  have hd := ballotDispatch_giveRightToVote hsel
  by_cases hsz36 : 36 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon : (grArgWord msg.data).toNat < 2 ^ 160
      · have hdec := ballotDecode_giveRightToVote_ok hsz36 hbig hcanon
        by_cases hc : grChairOk (ownStorage (startFrame msg state substate g)) msg.caller
        · by_cases hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
              (packedSlot (grKey msg.data))) (255 : U256) = 0
          · by_cases hw : (ownStorage (startFrame msg state substate g)).load
                (voterBase (grKey msg.data)) = 0
            · cases hs : msg.isStatic
              · exact (ballotGiveRightToVoteX_success hF hsz36 hbig hsize hcanon hc hv hw hs
                  hreach).reEquivExecutionGen hd hdec
                  (ballotGiveRightToVoteBodyReturns (imms := ∅) _ msg.data hwv hc hv hw hs)
                  (storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _)
                  voidReturnEquiv
              · exact (ballotGiveRightToVoteX_static hF hsz36 hbig hsize hcanon hc hv hw hs
                  hreach).reEquivStaticHalt hd hdec
                  (ballotGiveRightToVoteBodyStatic (imms := ∅) _ msg.data hwv hc hv hw hs)
            · exact (ballotGiveRightToVoteX_weightRevert hF hsz36 hbig hsize hcanon hc hv hw
                hreach).reEquivExecutionRevert hd hdec
                (ballotGiveRightToVoteBodyReverts_weight (imms := ∅) _ msg.data hwv hc hv hw)
          · exact (ballotGiveRightToVoteX_votedRevert hF hsz36 hbig hsize hcanon hc hv
              hreach).reEquivExecutionRevert hd hdec
              (ballotGiveRightToVoteBodyReverts_voted (imms := ∅) _ msg.data hwv hc hv)
        · exact (ballotGiveRightToVoteX_chairRevert hF hsz36 hbig hsize hcanon hc
            hreach).reEquivExecutionRevert hd hdec
            (ballotGiveRightToVoteBodyReverts_chair (imms := ∅) _ msg.data hwv hc)
      · exact (ballotGiveRightToVoteX_noncanon hF hsz36 hbig hsize hcanon
          hreach).reEquivDecodingFailed hd (ballotDecode_giveRightToVote_none_noncanon hsz36 hbig
          hcanon)
    · exact (ballotGiveRightToVoteX_hugearg hF (by omega) hsize hreach).reEquivDecodingFailed hd
        (ballotDecode_giveRightToVote_none_huge (by omega))
  · exact (ballotGiveRightToVoteX_shortarg hF hsz4 (by omega) hsize hreach).reEquivDecodingFailed
      hd (ballotDecode_giveRightToVote_none_short hsz4 (by omega))

end Ballot
