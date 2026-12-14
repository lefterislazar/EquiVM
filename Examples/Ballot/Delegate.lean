import Examples.Ballot.DelegateStele

/-! # Ballot — `delegate(address)`, the bytecode runs and the refinement

The bytecode run is 245 → the `address` decoder (1770) → 259 → 715 (`sender.weight != 0`) → 810
(`!sender.voted`) → 884 (`to != msg.sender`) → the loop at 972 → 1134 (`delegate_.weight >= 1`) →
1174 (the packed `SSTORE` of `voted` and `delegate`, then `delegate_.voted`) → 1285 / 1222–1245 (the
checked add, 1835) → 1304 / 1274 (`SSTORE`) → 1310 → 156 `STOP`, all generated block summaries.

The loop body (972 → 1013 → 1129 → 972) costs at least 12 gas a pass (block 1129 alone), so a
chain that never reaches `address(0)` or the caller runs out of gas, where
the refinement is unconstrained (`ballotDelegateAfterRequires`).

In a static call the packed `SSTORE` (pc 1210) halts.  The generator emits no static variant of
block 1174, so that path is hand-stepped (`ballot_static_1174`, the summary's steps up to the
`SSTORE`). -/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.Ballot.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Decoding -/

theorem ballotDecode_delegate_ok {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hcanon : (dArgWord cd).toNat < 2 ^ 160) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes cd = some (dStore cd) := by
  show decodeCalldata ["to"] [.elem .address] cd = _
  rw [decodeCalldata_address_ok hsz36 hbig (addressModulus_eq ▸ hcanon),
    toBE_twenty_eq_toAddressMasked]

theorem ballotDecode_delegate_none_short {cd : ByteArray}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 36) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes cd = none :=
  decodeCalldata_address_none_short hsz4 hshort

theorem ballotDecode_delegate_none_noncanon {cd : ByteArray}
    (hsz36 : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4)
    (hnc : ¬ (dArgWord cd).toNat < 2 ^ 160) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes cd = none :=
  decodeCalldata_address_none_noncanon hsz36 hbig (addressModulus_eq ▸ hnc)

theorem ballotDecode_delegate_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes cd = none :=
  decodeCalldata_address_none_huge hbig

/-! ## Hand-stepped static halt -/

/-- Static mode: block 1174's packed `SSTORE` (pc 1210) halts.  The steps of
    `ballot_block_1174_taken` up to that `SSTORE`, which then halts instead of writing. -/
theorem ballot_static_1174 (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat}
    {e0 : Evm fork Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat} {x0 x1 x2 : U256}
    {R : List U256} (hstack : R.length + 10 ≤ 1024) (hs : msg.isStatic = true)
    (h : RD fork ballotBytecode msg g e0 1174 (x0 :: x1 :: x2 :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  have r0 := h
  have d0 := Examples.Ballot.Bytecode.decodes_code hF (t := 1174) rfl
  have r1 := r0.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (1 : U256) d1.head d1.data (by rd_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by rd_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by rd_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by rd_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨C1, hC1, r7⟩ := r6.sload d6.head (by rd_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (1 : U256) d7.head d7.data (by rd_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (1 : U256) d8.head d8.data (by rd_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (168 : U256) d9.head d9.data (by rd_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head
  have d12 := d11.next 1 rfl
  have r13 := r12.not d12.head
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (256 : U256) d14.head d14.data (by rd_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.push1 (1 : U256) d15.head d15.data (by rd_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (1 : U256) d16.head d16.data (by rd_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (160 : U256) d17.head d17.data (by rd_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shl d18.head
  have d19 := d18.next 1 rfl
  have r20 := r19.sub d19.head
  have d20 := d19.next 1 rfl
  have r21 := r20.dup8 d20.head (by rd_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.and d21.head
  have d22 := d21.next 1 rfl
  have r23 := r22.mul d22.head
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by rd_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.or d25.head
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head
  have d27 := d26.next 1 rfl
  exact r27.sstoreStatic d27.head hs

/-! ## The bytecode runs -/

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

omit hF in
theorem dkeccak {t : U256} (ht : t.toNat < 2 ^ 160) :
    keccak (wordBytes t ++ wordBytes 1) = voterBase (dKey t) := by
  simp only [voterBase, mapSlot, keyValueToWord, addrWord ht]

omit hF in
theorem sub_ne_zero' {a b : U256} (h : a ≠ b) : a - b ≠ 0 := by
  intro h'; apply h; bv_omega

omit hF in
theorem sub_eq_zero' {a b : U256} (h : a = b) : a - b = 0 := by
  rw [h]; bv_omega

/-- The decoded `to`: at the weight check (pc 715). -/
theorem ballotDelegateX_decoded (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hreach : AtEntry fork msg state substate g 245) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 715
      (dArgWord msg.data :: 156 :: [solcSelectorWord msg]) solcFreePtrMem .empty state C := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, h1⟩ := decAddrOk hF (ballot_block_245 hF (by rd_ov) h)
    (lenCheckOk msg hsz36 hbig hsize) hcanon (by jump_dest) (by simp)
  exact ⟨_, ballot_block_259 hF (by rd_ov) h1⟩

theorem ballotDelegateX_weightRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : ¬ (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hreach : AtEntry fork msg state substate g 245) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotDelegateX_decoded hF hsz36 hbig hsize hcanon hreach
  rw [storage_initState_load] at hw
  obtain ⟨_, -, h1⟩ := ballot_block_715_fallthrough hF (by rd_ov)
    (hashHolds memOk_solcFreePtrMem _ _) (hashSize _ _)
    (by rw [vote_keccak (state := state) (substate := substate) (g := g)]; exact zero_sub_eq hw) h
  have m1 : MemOk (voteMem msg) := by mem_ok
  have h2 := ballot_block_739 hF (m741 := 128) (by rd_ov) m1.2 h1
  exact errRevert hF (by simp only [ballot_block_739_memory]; mem_ok) h2 (by simp)

theorem ballotDelegateX_afterWeight (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hreach : AtEntry fork msg state substate g 245) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 810
      (voterBase (vSender (startFrame msg state substate g)) :: dArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) (voteMem msg) .empty state C := by
  obtain ⟨_, h⟩ := ballotDelegateX_decoded hF hsz36 hbig hsize hcanon hreach
  rw [storage_initState_load] at hw
  obtain ⟨_, -, h1⟩ := ballot_block_715_taken hF (by rd_ov)
    (hashHolds memOk_solcFreePtrMem _ _) (hashSize _ _)
    (by rw [vote_keccak (state := state) (substate := substate) (g := g)]; exact zero_sub_ne hw) h
  simp only [ballot_block_715_taken_stack, ballot_block_715_taken_memory,
    vote_keccak (state := state) (substate := substate) (g := g)] at h1
  exact ⟨_, h1⟩

theorem ballotDelegateX_votedRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : ¬ bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hreach : AtEntry fork msg state substate g 245) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotDelegateX_afterWeight hF hsz36 hbig hsize hcanon hw hreach
  rw [storage_initState_load] at hv
  obtain ⟨_, -, h1⟩ := ballot_block_810_fallthrough hF (by rd_ov)
    (by rw [u256_land_comm]; exact isZero_eq_zero_of_ne hv) h
  have m1 : MemOk (voteMem msg) := by mem_ok
  have h2 := ballot_block_824 hF (m826 := 128) (by rd_ov) m1.2 h1
  exact errRevert hF (by simp only [ballot_block_824_memory]; mem_ok) h2 (by simp)

theorem ballotDelegateX_afterVoted (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hreach : AtEntry fork msg state substate g 245) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 884
      (voterBase (vSender (startFrame msg state substate g)) :: dArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) (voteMem msg) .empty state C := by
  obtain ⟨_, h⟩ := ballotDelegateX_afterWeight hF hsz36 hbig hsize hcanon hw hreach
  rw [storage_initState_load] at hv
  obtain ⟨_, -, h1⟩ := ballot_block_810_taken hF (by rd_ov)
    (by rw [u256_land_comm]; show isZero (bitwiseAnd (solcSlotWord state msg
      (packedSlot (vSender (startFrame msg state substate g)))) 255) ≠ 0; rw [hv]; decide) h
  exact ⟨_, h1⟩

theorem ballotDelegateX_selfRevert (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hne : dArgWord msg.data = msg.caller.toU256)
    (hreach : AtEntry fork msg state substate g 245) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h⟩ := ballotDelegateX_afterVoted hF hsz36 hbig hsize hcanon hw hv hreach
  have h1 := ballot_block_884_fallthrough hF (by rd_ov)
    (by rw [maskR hcanon]; exact sub_eq_zero' hne) h
  have m1 : MemOk (voteMem msg) := by mem_ok
  have h2 := ballot_block_901 hF (m903 := 128) (by rd_ov) m1.2 h1
  exact errRevert hF (by simp only [ballot_block_901_memory]; mem_ok) h2 (by simp)

/-- All `require`s before the loop pass: at the loop header (pc 972). -/
theorem ballotDelegateX_atLoop (hsz36 : 36 ≤ msg.data.size)
    (hbig : msg.data.size < 2 ^ 255 + 4) (hsize : msg.data.size < 2 ^ 256)
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hne : dArgWord msg.data ≠ msg.caller.toU256)
    (hreach : AtEntry fork msg state substate g 245) :
    ∃ C, RD fork ballotBytecode msg g (startFrame msg state substate g) 972
      (voterBase (vSender (startFrame msg state substate g)) :: dArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) (voteMem msg) .empty state C := by
  obtain ⟨_, h⟩ := ballotDelegateX_afterVoted hF hsz36 hbig hsize hcanon hw hv hreach
  exact ⟨_, ballot_block_884_taken hF (by rd_ov)
    (by rw [maskR hcanon]; exact sub_ne_zero' hne) h⟩

/-! ### The loop -/

omit hF in
/-- The masked delegate word the loop reads, on the initial state. -/
theorem dnext_eq {t : U256} (ht : t.toNat < 2 ^ 160) :
    bitwiseAnd (div (state.getStorage msg.currentTarget (U256.toBeBytes
        (keccak (wordBytes (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) t) ++
          wordBytes 1) + (1 : U256)))) (256 : U256))
        ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) =
      dnext (ownStorage (startFrame msg state substate g)) t := by
  rw [maskL ht, dkeccak ht, wp_load, solcAddrMask_build']
  rfl

/-- One pass of the loop, whose `to` neither ends the walk nor is the caller. -/
theorem dLoopStep {sb t : U256} {R : List U256} {mem : ByteArray} {C : Nat}
    (hov : R.length + 10 ≤ 1024) (hm : MemOk mem) (ht : t.toNat < 2 ^ 160)
    (hns : ¬ dstop (ownStorage (startFrame msg state substate g)) msg.caller t)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 972 (sb :: t :: R) mem
      .empty state C) :
    ∃ mem' C', C + 12 ≤ C' ∧ MemOk mem' ∧ RD fork ballotBytecode msg g
      (startFrame msg state substate g) 972
      (sb :: dnext (ownStorage (startFrame msg state substate g)) t :: R) mem' .empty state C' := by
  simp only [not_or] at hns
  obtain ⟨_, hC1, h1⟩ := ballot_block_972_fallthrough hF (by rd_ov)
    (hashHolds hm _ _) (hashSize _ _)
    (by rw [dnext_eq ht]; exact isZero_eq_zero_of_ne hns.1) h
  simp only [ballot_block_972_fallthrough_memory] at h1
  have hm1 : MemOk (writeWord (writeWord mem 0 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) -
      (1 : U256)) t)) 32 1) := hm.hash _ _
  obtain ⟨_, hC2, h2⟩ := ballot_block_1013_taken hF (by rd_ov)
    (hashHolds hm1 _ _) (hashSize _ _)
    (by rw [u256_land_comm _ (div _ _), dnext_eq ht]; exact sub_ne_zero' hns.2) h1
  simp only [ballot_block_1013_taken_stack, ballot_block_1013_taken_memory] at h2
  rw [u256_land_comm _ (div _ _), dnext_eq ht] at h2
  exact ⟨_, _, by omega, hm1.hash _ _, ballot_block_1129 hF (by rd_ov) h2⟩

/-- `n` passes of the loop. -/
theorem dLoopIter {sb t : U256} {R : List U256} (hov : R.length + 10 ≤ 1024)
    (ht : t.toNat < 2 ^ 160) :
    ∀ (n : Nat) {mem : ByteArray} {C : Nat}, MemOk mem →
      (∀ j < n, ¬ dstop (ownStorage (startFrame msg state substate g)) msg.caller
        (diter (ownStorage (startFrame msg state substate g)) t j)) →
      RD fork ballotBytecode msg g (startFrame msg state substate g) 972 (sb :: t :: R) mem
        .empty state C →
      ∃ mem' C', C + 12 * n ≤ C' ∧ MemOk mem' ∧ RD fork ballotBytecode msg g
        (startFrame msg state substate g) 972
        (sb :: diter (ownStorage (startFrame msg state substate g)) t n :: R) mem' .empty state C'
  | 0, _, _, hm, _, h => ⟨_, _, by omega, hm, h⟩
  | n + 1, _, _, hm, hpre, h => by
    obtain ⟨m1, C1, hC1, hm1, h1⟩ := dLoopIter hov ht n hm (fun j hj => hpre j (by omega)) h
    obtain ⟨m2, C2, hC2, hm2, h2⟩ := dLoopStep hF hov hm1 (diter_canon _ ht n)
      (hpre n (by omega)) h1
    refine ⟨m2, C2, by omega, hm2, ?_⟩
    rw [diter, Function.iterate_succ_apply']
    exact h2

/-- The walk reaches the caller: the loop's `require` reverts (1058 → 507). -/
theorem dLoopRevert {sb t : U256} {R : List U256} {mem : ByteArray} {C : Nat}
    (hov : R.length + 10 ≤ 1024) (hm : MemOk mem) (ht : t.toNat < 2 ^ 160)
    (hnz : dnext (ownStorage (startFrame msg state substate g)) t ≠ 0)
    (hc : dnext (ownStorage (startFrame msg state substate g)) t = msg.caller.toU256)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 972 (sb :: t :: R) mem
      .empty state C) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, -, h1⟩ := ballot_block_972_fallthrough hF (by rd_ov)
    (hashHolds hm _ _) (hashSize _ _)
    (by rw [dnext_eq ht]; exact isZero_eq_zero_of_ne hnz) h
  simp only [ballot_block_972_fallthrough_memory] at h1
  have hm1 : MemOk (writeWord (writeWord mem 0 (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) -
      (1 : U256)) t)) 32 1) := hm.hash _ _
  obtain ⟨_, -, h2⟩ := ballot_block_1013_fallthrough hF (by rd_ov)
    (hashHolds hm1 _ _) (hashSize _ _)
    (by rw [u256_land_comm _ (div _ _), dnext_eq ht]; exact sub_eq_zero' hc) h1
  simp only [ballot_block_1013_fallthrough_memory] at h2
  have hm2 := hm1.hash (bitwiseAnd ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) t) 1
  have h3 := ballot_block_1058 hF (m1060 := 128) (by rd_ov) hm2.2 h2
  exact errRevert hF ((((hm2.writeWord (a := 128) _ (by decide)).writeWord _ (by decide)).writeWord
    _ (by decide)).writeWord _ (by decide)) h3
    (by simp only [ballot_block_1013_fallthrough_stack, List.length_cons]; omega)

/-- The walk ends at `address(0)`: the loop exits to pc 1134. -/
theorem dLoopExit {sb t : U256} {R : List U256} {mem : ByteArray} {C : Nat}
    (hov : R.length + 10 ≤ 1024) (hm : MemOk mem) (ht : t.toNat < 2 ^ 160)
    (hz : dnext (ownStorage (startFrame msg state substate g)) t = 0)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 972 (sb :: t :: R) mem
      .empty state C) :
    ∃ mem' C', MemOk mem' ∧ RD fork ballotBytecode msg g (startFrame msg state substate g) 1134
      (sb :: t :: R) mem' .empty state C' := by
  obtain ⟨_, -, h1⟩ := ballot_block_972_taken hF (by rd_ov)
    (hashHolds hm _ _) (hashSize _ _)
    (by rw [dnext_eq ht, hz]; decide) h
  exact ⟨_, _, hm.hash _ _, h1⟩

/-! ### After the loop -/

omit hF in
theorem dDelegateWeight_eq {t : U256} (ht : t.toNat < 2 ^ 160) :
    state.getStorage msg.currentTarget (U256.toBeBytes (keccak
        (wordBytes (bitwiseAnd t ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256))) ++
          wordBytes 1))) =
      (ownStorage (startFrame msg state substate g)).load (voterBase (dKey t)) := by
  rw [maskR ht, dkeccak ht, wp_load]

theorem dTailWeightRevertX {sb t : U256} {R : List U256} {mem : ByteArray} {C : Nat}
    (hov : R.length + 10 ≤ 1024) (hm : MemOk mem) (ht : t.toNat < 2 ^ 160)
    (hw : ¬ (ownStorage (startFrame msg state substate g)).load (voterBase (dKey t)) ≠ 0)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 1134 (sb :: t :: R) mem
      .empty state C) :
    RDrev fork msg (startFrame msg state substate g) := by
  obtain ⟨_, -, h1⟩ := ballot_block_1134_fallthrough hF (by rd_ov)
    (hashHolds hm _ _) (hashSize _ _)
    (by rw [dDelegateWeight_eq ht, not_not.mp hw]; decide) h
  exact ballot_block_1171 hF (by simp only [ballot_block_1134_fallthrough_stack]; rd_ov) h1

theorem dTailAt1174 {sb t : U256} {R : List U256} {mem : ByteArray} {C : Nat}
    (hov : R.length + 10 ≤ 1024) (hm : MemOk mem) (ht : t.toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load (voterBase (dKey t)) ≠ 0)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 1134 (sb :: t :: R) mem
      .empty state C) :
    ∃ mem' C', MemOk mem' ∧ RD fork ballotBytecode msg g (startFrame msg state substate g) 1174
      (voterBase (dKey t) :: sb :: t :: R) mem' .empty state C' := by
  have hw' : (1 : U256).toNat ≤
      ((ownStorage (startFrame msg state substate g)).load (voterBase (dKey t))).toNat := by
    have : ((ownStorage (startFrame msg state substate g)).load (voterBase (dKey t))).toNat ≠ 0 :=
      fun h0 => hw (BitVec.eq_of_toNat_eq (by simpa using h0))
    show 1 ≤ _; omega
  obtain ⟨_, -, h1⟩ := ballot_block_1134_taken hF (by rd_ov)
    (hashHolds hm _ _) (hashSize _ _)
    (by rw [dDelegateWeight_eq ht, ugt_zero hw']; decide) h
  simp only [ballot_block_1134_taken_stack, ballot_block_1134_taken_memory, maskR ht,
    dkeccak ht] at h1
  exact ⟨_, _, hm.hash _ _, h1⟩

/-- The state after the packed `SSTORE` of block 1174, as the Stele writes give it. -/
abbrev dSt1 (msg : Message fork) (state : TransactionState) (substate : Substate) (g : Nat)
    (t : U256) : TransactionState :=
  sstoreState state msg.currentTarget
    (U256.toBeBytes (packedSlot (vSender (startFrame msg state substate g))))
    (packedDelegateWord ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) t)

omit hF in
theorem dSt1_eq (t : U256) :
    sstoreState state msg.currentTarget
      (U256.toBeBytes ((1 : U256) + voterBase (vSender (startFrame msg state substate g))))
      (bitwiseOr (1 : U256) (bitwiseOr ((bitwiseAnd t ((bitwiseShl (160 : U256) (1 : U256)) -
        (1 : U256))) * (256 : U256)) (bitwiseAnd (bitwiseNot ((bitwiseShl (168 : U256) (1 : U256)) -
          (1 : U256))) (state.getStorage msg.currentTarget (U256.toBeBytes ((1 : U256) +
            voterBase (vSender (startFrame msg state substate g)))))))) =
      dSt1 msg state substate g t := by
  have e1 : (1 : U256) + voterBase (vSender (startFrame msg state substate g)) =
      packedSlot (vSender (startFrame msg state substate g)) := BitVec.add_comm _ _
  rw [e1, wp_load, solcAddrMask_build']

omit hF in
theorem dSt1_equiv (t : U256) :
    EVM.StateEquiv (dSt1 msg state substate g t) (dS2 (startFrame msg state substate g) t).state :=
  (storeEquiv (E := startFrame msg state substate g) (EVM.StateEquiv.refl _) _ _).trans
    (setOwnStorage_setOwnStorage _ _ _).symm.state

omit hF in
theorem dSt1_load (t k : U256) :
    (dSt1 msg state substate g t).getStorage msg.currentTarget (U256.toBeBytes k) =
      dS2load (startFrame msg state substate g) t k :=
  loadEquiv (dSt1_equiv t) k

theorem dTail1174 {t : U256} {R : List U256} {mem : ByteArray} {C : Nat}
    (hov : R.length + 10 ≤ 1024) (hs : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 1174
      (voterBase (dKey t) :: voterBase (vSender (startFrame msg state substate g)) :: t :: R) mem
      .empty state C) :
    (dDVoted (startFrame msg state substate g) t → ∃ C', RD fork ballotBytecode msg g
      (startFrame msg state substate g) 1222
      (voterBase (dKey t) :: voterBase (vSender (startFrame msg state substate g)) :: t :: R) mem
      .empty (dSt1 msg state substate g t) C') ∧
    (¬ dDVoted (startFrame msg state substate g) t → ∃ C', RD fork ballotBytecode msg g
      (startFrame msg state substate g) 1285
      (voterBase (dKey t) :: voterBase (vSender (startFrame msg state substate g)) :: t :: R) mem
      .empty (dSt1 msg state substate g t) C') := by
  constructor
  · intro hd
    obtain ⟨_, -, h1⟩ := ballot_block_1174_fallthrough hF (by rd_ov) hs
      (by rw [dSt1_eq, dSt1_load, u256_land_comm]; exact isZero_eq_zero_of_ne hd) h
    rw [dSt1_eq] at h1
    exact ⟨_, h1⟩
  · intro hd
    obtain ⟨_, -, h1⟩ := ballot_block_1174_taken hF (by rd_ov) hs
      (by
        rw [dSt1_eq, dSt1_load, u256_land_comm]
        show isZero (bitwiseAnd (dS2load (startFrame msg state substate g) t
          (packedSlot (dKey t))) 255) ≠ 0
        rw [not_not.mp hd]; decide) h
    rw [dSt1_eq] at h1
    exact ⟨_, h1⟩

/-- Delegate has not voted: its weight grows (1285 → 1835 → 1304 → 1310 → 156). -/
theorem dTailWeight {t : U256} {mem : ByteArray} {C : Nat}
    (hs : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 1285
      (voterBase (dKey t) :: voterBase (vSender (startFrame msg state substate g)) :: t :: 156 ::
        [solcSelectorWord msg]) mem .empty (dSt1 msg state substate g t) C) :
    ((dWD (startFrame msg state substate g) t).toNat +
        (dWS (startFrame msg state substate g) t).toNat < 2 ^ 256 →
      RDret fork msg (startFrame msg state substate g)
        (sstoreState (dSt1 msg state substate g t) msg.currentTarget
          (U256.toBeBytes (voterBase (dKey t)))
          (dWD (startFrame msg state substate g) t + dWS (startFrame msg state substate g) t))
        .empty) ∧
    (2 ^ 256 ≤ (dWD (startFrame msg state substate g) t).toNat +
        (dWS (startFrame msg state substate g) t).toNat →
      RDrev fork msg (startFrame msg state substate g)) := by
  obtain ⟨_, -, h1⟩ := ballot_block_1285 hF (by rd_ov) h
  simp only [ballot_block_1285_stack, dSt1_load] at h1
  constructor
  · intro hfit
    obtain ⟨_, h2⟩ := checkedAdd hF h1 (by unfold dWD dWS at hfit; omega) (by jump_dest) (by simp)
    obtain ⟨_, -, h3⟩ := ballot_block_1304 hF hs h2
    have h4 := ballot_block_1310 hF (by jump_dest) h3
    rw [BitVec.add_comm (dWS _ _)] at h4
    exact ballot_block_156 hF h4
  · intro hover
    exact checkedAddRevert hF h1 (by unfold dWD dWS at hover; omega) (by simp)

/-- Delegate already voted: the vote's count grows (1222 → 1245 → 1835 → 1274 → 1310 → 156). -/
theorem dTailVoted {t : U256} {mem : ByteArray} {C : Nat} (hm : MemOk mem)
    (hs : msg.isStatic = false)
    (h : RD fork ballotBytecode msg g (startFrame msg state substate g) 1222
      (voterBase (dKey t) :: voterBase (vSender (startFrame msg state substate g)) :: t :: 156 ::
        [solcSelectorWord msg]) mem .empty (dSt1 msg state substate g t) C) :
    (¬ (dVote (startFrame msg state substate g) t).toNat <
        (dS2load (startFrame msg state substate g) t 2).toNat →
      RDrev fork msg (startFrame msg state substate g)) ∧
    ((dVote (startFrame msg state substate g) t).toNat <
        (dS2load (startFrame msg state substate g) t 2).toNat →
      ((dVc (startFrame msg state substate g) t).toNat +
          (dWS (startFrame msg state substate g) t).toNat < 2 ^ 256 →
        RDret fork msg (startFrame msg state substate g)
          (sstoreState (dSt1 msg state substate g t) msg.currentTarget
            (U256.toBeBytes (dVcSlot (startFrame msg state substate g) t))
            (dVc (startFrame msg state substate g) t + dWS (startFrame msg state substate g) t))
          .empty) ∧
      (2 ^ 256 ≤ (dVc (startFrame msg state substate g) t).toNat +
          (dWS (startFrame msg state substate g) t).toNat →
        RDrev fork msg (startFrame msg state substate g))) := by
  have e2 : (2 : U256) + voterBase (dKey t) = voterBase (dKey t) + BitVec.ofNat 256 2 :=
    BitVec.add_comm _ _
  constructor
  · intro hb
    obtain ⟨_, -, h1⟩ := ballot_block_1222_fallthrough hF (by rd_ov)
      (by rw [e2, dSt1_load, dSt1_load]; exact ult_zero (Nat.le_of_not_lt hb)) h
    exact ballot_block_1815 hF (by rd_ov) (ballot_block_1238 hF (by rd_ov) h1)
  · intro hb
    obtain ⟨_, -, h1⟩ := ballot_block_1222_taken hF (by rd_ov)
      (by rw [e2, dSt1_load, dSt1_load, ult_one hb]; decide) h
    simp only [ballot_block_1222_taken_stack, e2, dSt1_load] at h1
    obtain ⟨_, -, h2⟩ := ballot_block_1245 hF (by rd_ov) (holds_writeWord hm.1 0 2)
      (size_wordBytes _) h1
    have hslot : (1 : U256) + ((2 : U256) * dVote (startFrame msg state substate g) t +
        keccak (wordBytes 2)) = dVcSlot (startFrame msg state substate g) t := by
      rw [dVcSlot, proposalElemSlot_eq, BitVec.add_comm]; rfl
    simp only [ballot_block_1245_stack, hslot, dSt1_load] at h2
    constructor
    · intro hfit
      obtain ⟨_, h3⟩ := checkedAdd hF h2 (by unfold dVc dWS at hfit; omega) (by jump_dest) (by simp)
      obtain ⟨_, -, h4⟩ := ballot_block_1274 hF (by rd_ov) hs h3
      have h5 := ballot_block_1310 hF (by jump_dest) h4
      rw [BitVec.add_comm (dWS _ _)] at h5
      exact ballot_block_156 hF h5
    · intro hover
      exact checkedAddRevert hF h2 (by unfold dVc dWS at hover; omega) (by simp)

end Runs

/-! ## Refinement -/

theorem ballotDispatch_delegate {cd : ByteArray} (hsel : (delegateSel == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some delegateTransition := by
  have hcd : cd.extract 0 4 = delegateSel := (byteArray_eq_of_beq hsel).symm
  rw [ballotDispatch_eq, hcd]; decide +kernel

/-- After the `require`s before the loop: the loop and the tail, every outcome. -/
theorem ballotDelegateAfterRequires (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hwv : msg.value = 0)
    (hd : dispatchMsg ballotContract msg.data = some delegateTransition)
    (hdec : decodeCalldata (delegateTransition.params.map Param.name)
      (transitionSignature delegateTransition).paramTypes msg.data = some (dStore msg.data))
    (hcanon : (dArgWord msg.data).toNat < 2 ^ 160)
    (hw : (ownStorage (startFrame msg state substate g)).load
      (voterBase (vSender (startFrame msg state substate g))) ≠ 0)
    (hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
      (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0)
    (hne : dArgWord msg.data ≠ msg.caller.toU256)
    {C0 : Nat}
    (h0 : RD fork ballotBytecode msg g (startFrame msg state substate g) 972
      (voterBase (vSender (startFrame msg state substate g)) :: dArgWord msg.data :: 156 ::
        [solcSelectorWord msg]) (voteMem msg) .empty state C0) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  classical
  have hm0 : MemOk (voteMem msg) := by mem_ok
  by_cases hex : ∃ n, dstop (ownStorage (startFrame msg state substate g)) msg.caller
      (diter (ownStorage (startFrame msg state substate g)) (dArgWord msg.data) n)
  · -- the walk stops: at the first stop
    let n := Nat.find hex
    have hstop := Nat.find_spec hex
    have hpre : ∀ j < n, ¬ dstop (ownStorage (startFrame msg state substate g)) msg.caller
        (diter (ownStorage (startFrame msg state substate g)) (dArgWord msg.data) j) :=
      fun j hj => Nat.find_min hex hj
    obtain ⟨m1, _, -, hm1, h1⟩ := dLoopIter hF (by simp) hcanon n hm0 hpre h0
    have htc := diter_canon (ownStorage (startFrame msg state substate g)) hcanon n
    by_cases hz : dnext (ownStorage (startFrame msg state substate g))
        (diter (ownStorage (startFrame msg state substate g)) (dArgWord msg.data) n) = 0
    · obtain ⟨L, hL, hk⟩ := dBodyExit (imms := ∅) (evm := startFrame msg state substate g)
        (cd := msg.data) hwv hw hv hcanon hne n hpre hz
      obtain ⟨m2, _, hm2, h2⟩ := dLoopExit hF (by simp) hm1 htc hz h1
      by_cases hwD : (ownStorage (startFrame msg state substate g)).load
          (voterBase (dKey (diter (ownStorage (startFrame msg state substate g))
            (dArgWord msg.data) n))) ≠ 0
      · obtain ⟨m3, _, hm3, h3⟩ := dTailAt1174 hF (by simp) hm2 htc hwD h2
        cases hs : msg.isStatic
        · obtain ⟨hA, hB⟩ := dTail1174 hF (by simp) hs h3
          by_cases hdv : dDVoted (startFrame msg state substate g)
              (diter (ownStorage (startFrame msg state substate g)) (dArgWord msg.data) n)
          · obtain ⟨_, h4⟩ := hA hdv
            obtain ⟨hoob, hin⟩ := dTailVoted hF hm3 hs h4
            by_cases hb : (dVote (startFrame msg state substate g) (diter (ownStorage
                (startFrame msg state substate g)) (dArgWord msg.data) n)).toNat <
                (dS2load (startFrame msg state substate g) (diter (ownStorage
                  (startFrame msg state substate g)) (dArgWord msg.data) n) 2).toNat
            · obtain ⟨hok, hover⟩ := hin hb
              by_cases hfit : (dVc (startFrame msg state substate g) (diter (ownStorage
                  (startFrame msg state substate g)) (dArgWord msg.data) n)).toNat +
                  (dWS (startFrame msg state substate g) (diter (ownStorage
                    (startFrame msg state substate g)) (dArgWord msg.data) n)).toNat < 2 ^ 256
              · exact (hok hfit).reEquivExecutionGen hd hdec
                  (ExecFuncBody.execBlockOK (hk _ (dTailWrites hL hwD hs
                    (dBranchVoted hL hs hdv hb hfit))))
                  (storeEquiv (E := dS2 (startFrame msg state substate g) _) (dSt1_equiv _) _ _)
                  voidReturnEquiv
              · exact (hover (by omega)).reEquivExecutionRevert hd hdec
                  (ExecFuncBody.execBlockRevert (hk _ (dTailWrites hL hwD hs
                    (dBranchVotedOverflow hL hdv hb (by omega)))))
            · exact (hoob hb).reEquivExecutionRevert hd hdec
                (ExecFuncBody.execBlockRevert (hk _ (dTailWrites hL hwD hs
                  (dBranchVotedOob hL hdv hb))))
          · obtain ⟨_, h4⟩ := hB hdv
            obtain ⟨hok, hover⟩ := dTailWeight hF hs h4
            by_cases hfit : (dWD (startFrame msg state substate g) (diter (ownStorage
                (startFrame msg state substate g)) (dArgWord msg.data) n)).toNat +
                (dWS (startFrame msg state substate g) (diter (ownStorage
                  (startFrame msg state substate g)) (dArgWord msg.data) n)).toNat < 2 ^ 256
            · exact (hok hfit).reEquivExecutionGen hd hdec
                (ExecFuncBody.execBlockOK (hk _ (dTailWrites hL hwD hs
                  (dBranchWeight hL hs hdv hfit))))
                (storeEquiv (E := dS2 (startFrame msg state substate g) _) (dSt1_equiv _) _ _)
                voidReturnEquiv
            · exact (hover (by omega)).reEquivExecutionRevert hd hdec
                (ExecFuncBody.execBlockRevert (hk _ (dTailWrites hL hwD hs
                  (dBranchWeightOverflow hL hdv (by omega)))))
        · exact (ballot_static_1174 hF (by simp) hs h3).reEquivStaticHalt hd hdec
            (ExecFuncBody.execBlockStatic (hk _ (dTailStatic hL hwD hs)))
      · exact (dTailWeightRevertX hF (by simp) hm2 htc hwD h2).reEquivExecutionRevert hd hdec
          (ExecFuncBody.execBlockRevert (hk _ (dTailWeightRevert hL hwD)))
    · have hc : dnext (ownStorage (startFrame msg state substate g))
          (diter (ownStorage (startFrame msg state substate g)) (dArgWord msg.data) n) =
          msg.caller.toU256 := hstop.resolve_left hz
      exact (dLoopRevert hF (by simp) hm1 htc hz hc h1).reEquivExecutionRevert hd hdec
        (ExecFuncBody.execBlockRevert (dBodyLoopRevert (imms := ∅)
          (evm := startFrame msg state substate g) hwv hw hv hcanon hne n hpre hstop hz))
  · -- the walk never stops: every pass costs gas, so the run runs out of it
    have hpre : ∀ j < g + 1, ¬ dstop (ownStorage (startFrame msg state substate g)) msg.caller
        (diter (ownStorage (startFrame msg state substate g)) (dArgWord msg.data) j) :=
      fun j _ hj => hex ⟨j, hj⟩
    obtain ⟨_, _, hC, -, h1⟩ := dLoopIter hF (by simp) hcanon (g + 1) hm0 hpre h0
    have hu := RD.oog_of_cost_gt h1 (by omega)
    exact RDend.reEquivElim (P := fun _ => False) (Or.inl hu) (fun _ _ h => h.elim)

/-- `delegate(address)` refines its transition. -/
theorem ballotDelegateBody (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    {held : GasMeter.gasHeld g ≤ msg.gas} (hcode : msg.code = ballotBytecode)
    (hwv : msg.value = 0) (hsize : msg.data.size < 2 ^ 256) (hsel : selIs msg delegateSel) :
    runtimeRefinementFor fork ballotConfig ballotContract msg state substate g held := by
  have hreach := ballotReachDelegate hF (state := state) (substate := substate) hcode held
    hwv hsize hsel
  have hsz4 := selIs_size rfl hsel
  have hd := ballotDispatch_delegate hsel
  by_cases hsz36 : 36 ≤ msg.data.size
  · by_cases hbig : msg.data.size < 2 ^ 255 + 4
    · by_cases hcanon : (dArgWord msg.data).toNat < 2 ^ 160
      · have hdec := ballotDecode_delegate_ok hsz36 hbig hcanon
        by_cases hw : (ownStorage (startFrame msg state substate g)).load
            (voterBase (vSender (startFrame msg state substate g))) ≠ 0
        · by_cases hv : bitwiseAnd ((ownStorage (startFrame msg state substate g)).load
              (packedSlot (vSender (startFrame msg state substate g)))) (255 : U256) = 0
          · by_cases hne : dArgWord msg.data = msg.caller.toU256
            · exact (ballotDelegateX_selfRevert hF hsz36 hbig hsize hcanon hw hv hne
                hreach).reEquivExecutionRevert hd hdec
                (ExecFuncBody.execBlockRevert (dPrefixRevert_self (imms := ∅) hwv hw hv hcanon hne))
            · obtain ⟨_, h0⟩ := ballotDelegateX_atLoop hF hsz36 hbig hsize hcanon hw hv hne hreach
              exact ballotDelegateAfterRequires hF hwv hd hdec hcanon hw hv hne h0
          · exact (ballotDelegateX_votedRevert hF hsz36 hbig hsize hcanon hw hv
              hreach).reEquivExecutionRevert hd hdec
              (ExecFuncBody.execBlockRevert (dPrefixRevert_voted (imms := ∅) hwv hw hv))
        · exact (ballotDelegateX_weightRevert hF hsz36 hbig hsize hcanon hw
            hreach).reEquivExecutionRevert hd hdec
            (ExecFuncBody.execBlockRevert (dPrefixRevert_weight (imms := ∅) hwv hw))
      · exact (let ⟨_, h⟩ := hreach
          decAddrNoncanon hF (ballot_block_245 hF (by rd_ov) h) (lenCheckOk msg hsz36 hbig hsize)
            hcanon (by simp)).reEquivDecodingFailed hd
          (ballotDecode_delegate_none_noncanon hsz36 hbig hcanon)
    · exact (let ⟨_, h⟩ := hreach
        decAddrShort hF (ballot_block_245 hF (by rd_ov) h) (lenCheckHuge msg (by omega) hsize)
          (by simp)).reEquivDecodingFailed hd (ballotDecode_delegate_none_huge (by omega))
  · exact (let ⟨_, h⟩ := hreach
      decAddrShort hF (ballot_block_245 hF (by rd_ov) h) (lenCheckShort msg hsz4 (by omega) hsize)
        (by simp)).reEquivDecodingFailed hd (ballotDecode_delegate_none_short hsz4 (by omega))

end Ballot
