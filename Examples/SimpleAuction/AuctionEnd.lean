import Reasoning.WordArithmetic
import Examples.SimpleAuction.Storage
import Reasoning.SteleBody
import Reasoning.ExternalCall

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace SimpleAuction

/-! ## `auctionEnd()` local bridge facts -/

def auctionEndTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.block.time

def auctionEndAuctionEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def auctionEndBeneficiaryRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def auctionEndBeneficiaryWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWord σ I) solcAddrMask

def auctionEndHighestBidderRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def auctionEndWinnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndHighestBidderRawWord σ I) solcAddrMask

def auctionEndHighestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨3⟩ ⟨0⟩)

def auctionEndEndedRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨5⟩ ⟨0⟩)

def auctionEndEndedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndEndedRawWord σ I) ⟨255⟩

def auctionEndSetEndedWord (old : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot ⟨255⟩)) ⟨1⟩

def auctionEndAfterEndedMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨5⟩ (auctionEndSetEndedWord (auctionEndEndedRawWord σ I))

def auctionEndEventMemWinner (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndWinnerWord σ I)).write 0 solcFreePtrMem 128 32

def auctionEndEventMem (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndHighestBidWord σ I)).write 0
    (auctionEndEventMemWinner σ I) 160 32

theorem auctionEndEventMemWinner_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMemWinner σ I).size = 160 := by
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_size (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).size = 192 := by
  unfold auctionEndEventMem
  rw [toByteArray_write_eq _ _ 160 (by rw [auctionEndEventMemWinner_size])
      (by rw [auctionEndEventMemWinner_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, auctionEndEventMemWinner_size,
    zeroes_ofNat_size _ (by norm_num), toByteArray_size]

theorem auctionEndEventMem_read64 (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold auctionEndEventMem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
    (by rw [auctionEndEventMemWinner_size]) (by omega)]
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_read64 (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_mload64 (σ : AccountMap) (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (auctionEndEventMem σ I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((auctionEndEventMem σ I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [auctionEndEventMem_size]; decide)
    (auctionEndEventMem_read64 σ I)

theorem simpleAuctionAuctionEndSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem simpleAuctionDispatch_auctionEnd {cd : ByteArray}
    (hsel : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some auctionEndTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, withdrawTransition])
    (post := [beneficiaryGetter, auctionEndTimeGetter, highestBidderGetter, highestBidGetter])
    rfl rfl ?_ (by rw [selectorOf, simpleAuctionAuctionEndSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, simpleAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionWithdrawSelectorBytes, hcd]; decide

theorem simpleAuctionDecode_auctionEnd {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (auctionEndTransition.params.map Param.name)
      (transitionSignature auctionEndTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem simpleAuctionAuctionEndBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm locals
      auctionEndTransition.body .reverted := by
  exact bodyReverts_nonPayable h

/-! ## `auctionEnd()` EVM traces

The traces chain the generated block summaries (`RuntimeBlocks_00*.lean`); the `CALL` at pc 742
is a block boundary and is stepped with the `RD.callValue*` lemmas. -/

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEnd_nonpayable {σ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := hreach
  exact simpleAuction_block_132 (by rd_stack)
    (simpleAuction_block_124_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEndToBody {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨555⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := hreach
  exact ⟨_, _, simpleAuction_block_135 (by rd_stack)
    (simpleAuction_block_124_taken (by rd_stack) (by rw [hwv]; decide) r0)⟩

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEnd_timeRevert {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndTimestampWord I).toNat < (auctionEndAuctionEndWord σ I).toNat) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_auctionEndToBody hwv hreach
  obtain ⟨_, _, r1⟩ := simpleAuction_block_555_fallthrough (by rd_stack)
    (by
      show UInt256.isZero (UInt256.lt (auctionEndTimestampWord I) (auctionEndAuctionEndWord σ I))
        = _
      rw [ult_one htime]; decide) r0
  exact simpleAuction_block_566 (by rd_stack) r1

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEnd_afterTime {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨590⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_auctionEndToBody hwv hreach
  exact simpleAuction_block_555_taken (by rd_stack)
    (by
      show UInt256.isZero (UInt256.lt (auctionEndTimestampWord I) (auctionEndAuctionEndWord σ I))
        ≠ _
      rw [ult_zero htime]; decide) r0

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEnd_endedRevert {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I ≠ ⟨0⟩) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_auctionEnd_afterTime hwv hreach htime
  obtain ⟨_, _, r1⟩ := simpleAuction_block_590_fallthrough (by rd_stack)
    (by
      show UInt256.isZero (UInt256.land ⟨255⟩ (auctionEndEndedRawWord σ I)) = _
      rw [u256_land_comm]; exact isZero_eq_zero_of_ne hended) r0
  exact simpleAuction_block_602 (by rd_stack) r1

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEnd_afterNotEnded {σ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨626⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_auctionEnd_afterTime hwv hreach htime
  exact simpleAuction_block_590_taken (by rd_stack)
    (by
      show UInt256.isZero (UInt256.land ⟨255⟩ (auctionEndEndedRawWord σ I)) ≠ _
      rw [u256_land_comm]
      show UInt256.isZero (auctionEndEndedWord σ I) ≠ _
      rw [hended]; decide) r0

/-- In a static call `auctionEnd()` halts at the `ended` write (`SSTORE` at pc 639), stepped with
    the decodes of the disassembly. -/
theorem simpleAuctionX_auctionEnd_static {σ A I} {g : Sat256}
    (hpf : I.perm = false) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    RDstatic fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_auctionEnd_afterNotEnded hwv hreach htime hended
  have d0 := Examples.SimpleAuction.Bytecode.decodes_code (t := 626) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 5) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 255) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  exact r10.sstoreStatic hpf d10.head (by evm_ov)

/-- The `ended` word written by `auctionEnd()`, in the generated summaries' form. -/
theorem auctionEndAfterEndedMap_eq (σ : AccountMap) (I : ExecutionEnv) :
    sstoreAccountMap I.codeOwner σ (UInt256.ofNat 5) (UInt256.lor (UInt256.ofNat 1)
      (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (auctionEndEndedRawWord σ I)))
      = auctionEndAfterEndedMap σ I := by
  rw [u256_land_comm, u256_lor_comm]; rfl

open simpleAuctionBlocks in
theorem simpleAuctionX_auctionEnd_toCall {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ gasArg k C, RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨742⟩
      [gasArg, auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6)
      ByteArray.empty (auctionEndAfterEndedMap σ I) k C := by
  obtain ⟨_, _, r0⟩ := simpleAuctionX_auctionEnd_afterNotEnded hwv hreach htime hended
  obtain ⟨_, _, r1⟩ := simpleAuction_block_626 (by rd_stack) hperm r0
  have r2 := simpleAuction_block_738 (by rd_stack) r1
  simp only [rd_block, memLoad64_solcFreePtrMem, sa_addrMask] at r2
  erw [auctionEndAfterEndedMap_eq] at r2
  erw [show memLoad (UInt256.ofNat 64) (auctionEndEventMem (auctionEndAfterEndedMap σ I) I)
    = ⟨128⟩ from auctionEndEventMem_mload64 _ I] at r2
  exact ⟨_, _, _, r2.saCast rfl rfl (by decide) rfl⟩

open simpleAuctionBlocks in
/-- After the beneficiary `CALL` (pc 743): copy the return data (if any) into fresh memory and
    reach the `require(success)` test at pc 793. -/
theorem simpleAuctionX_auctionEnd_afterCallRD {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {z a b c d : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (rd : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 743) (z :: a :: b :: c :: d :: R)
      mem aw o acc k C)
    (hov : R.length + 8 ≤ 1024) (hosz : o.size < UInt256.size) :
    ∃ y0 y1 mem' aw' k' C', RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 793)
      (y0 :: y1 :: z :: d :: R) mem' aw' o acc k' C' := by
  have hsz : (UInt256.ofNat o.size).toNat = o.size := UInt256.toNat_ofNat_of_lt hosz
  by_cases ho : o.size = 0
  · have r1 := simpleAuction_block_743_taken (by rd_stack) (by rw [ho]; decide) rd
    exact ⟨_, _, _, _, _, _, simpleAuction_block_788 (by rd_stack) r1⟩
  · have hne : UInt256.ofNat o.size ≠ ⟨0⟩ := fun h => ho (by rw [← hsz, h]; rfl)
    have r1 := simpleAuction_block_743_fallthrough (by rd_stack) (u256_eq_of_ne hne) rd
    exact ⟨_, _, _, _, _, _, simpleAuction_block_756 (by rd_stack)
      (by rw [hsz]; exact Nat.le_of_eq (Nat.zero_add _)) r1⟩

open simpleAuctionBlocks in
/-- A failed beneficiary `CALL` fails `require(success)` and reverts. -/
theorem simpleAuctionX_auctionEnd_requireRevert {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {a b c d : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (rd : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 743)
      (⟨0⟩ :: a :: b :: c :: d :: R) mem aw o acc k C)
    (hov : R.length + 8 ≤ 1024) (hosz : o.size < UInt256.size) :
    RDrev fork simpleAuctionBytecode g s0 := by
  obtain ⟨_, _, _, _, _, _, r1⟩ := simpleAuctionX_auctionEnd_afterCallRD rd hov hosz
  exact simpleAuction_block_803 (by rd_stack)
    (simpleAuction_block_793_fallthrough (by rd_stack) rfl r1)

open simpleAuctionBlocks in
/-- A successful beneficiary `CALL` passes `require(success)` and stops (pc 122). -/
theorem simpleAuctionX_auctionEnd_requireReturn {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {a b c d : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {o : ByteArray} {acc : AccountMap}
    (rd : RD fork simpleAuctionBytecode ee g s0 (UInt256.ofNat 743)
      (⟨1⟩ :: a :: b :: c :: d :: ⟨122⟩ :: R) mem aw o acc k C)
    (hov : R.length + 9 ≤ 1024) (hosz : o.size < UInt256.size) :
    RDret fork simpleAuctionBytecode g s0 acc ByteArray.empty := by
  obtain ⟨_, _, _, _, _, _, r1⟩ := simpleAuctionX_auctionEnd_afterCallRD rd (by simp; omega) hosz
  exact simpleAuction_block_122 (by rd_stack) (simpleAuction_block_806 (by rd_stack) (by jump_dest)
    (simpleAuction_block_793_taken (by rd_stack) (by decide) r1))

theorem simpleAuctionX_auctionEnd_callMade {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (auctionEndAfterEndedMap σ I) A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
          (toExecute fork (auctionEndAfterEndedMap σ I)
            (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
          callGas
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          ByteArray.empty (I.depth + 1) I.block I.tx I.perm)
      ∧ RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨743⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩,
            auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
            auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
            ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
          (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6) o
          σ' k C := by
  obtain ⟨gasArg, _, _, rd742⟩ := simpleAuctionX_auctionEnd_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd743₀, _hosz⟩ :=
    rd742.callValueMade ((Examples.SimpleAuction.Bytecode.decodes_code (t := 626) rfl).drop 68 742 rfl).head hperm hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : (auctionEndEventMem (auctionEndAfterEndedMap σ I) I).readWithPadding
      (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ (g'' : UInt256) (A' : Substate),
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (auctionEndAfterEndedMap σ I) A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
        (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
        (toExecute fork (auctionEndAfterEndedMap σ I)
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
        callGas
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        ByteArray.empty (I.depth + 1) I.block I.tx I.perm := by
    rcases hΘ with ⟨g'', A', hΘeq⟩
    refine ⟨g'', A', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 6).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 6) := by
    decide
  refine ⟨σ', z, o, A_in, callGas, k', C', hΘ', ?_⟩
  rw [hmin, byteArray_write_len_zero, haw] at rd743₀
  simpa [initState] using! rd743₀

theorem simpleAuctionX_auctionEnd_callDepthRevert {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hdepth : I.depth = 1024) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨gasArg, _, _, rd742⟩ := simpleAuctionX_auctionEnd_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd743⟩ := rd742.callValueDepthLimit hperm
    ((Examples.SimpleAuction.Bytecode.decodes_code (t := 626) rfl).drop 68 742 rfl).head hdepth (by evm_ov)
  exact simpleAuctionX_auctionEnd_requireRevert rd743 (by simp) (by decide)

theorem simpleAuctionX_auctionEnd_callInsufficientRevert {σ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : ¬ auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) := by
  obtain ⟨gasArg, _, _, rd742⟩ := simpleAuctionX_auctionEnd_toCall
    (σ := σ) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd743⟩ :=
    RD.callValueInsufficientBalance rd742 hperm
      ((Examples.SimpleAuction.Bytecode.decodes_code (t := 626) rfl).drop 68 742 rfl).head hbalance hdepth (by evm_ov)
  exact simpleAuctionX_auctionEnd_requireRevert rd743 (by simp) (by decide)

/-! ## `auctionEnd()` Stele-side source execution helpers -/

def auctionEndAfterEndedState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨5⟩
    (auctionEndSetEndedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩))

def auctionEndBeneficiaryRawWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩

def auctionEndBeneficiaryWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWordState evm) solcAddrMask

def auctionEndHighestBidWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩

def auctionEndEndedRawWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩

def auctionEndEndedWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (auctionEndEndedRawWordState evm) ⟨255⟩

def auctionEndCallStore (success : Bool) (out : ByteArray) : Store :=
  ((∅ : Store).insert "success" (.bool success)).insert "_data" (.bytes out)


theorem auctionEndCallStore_success_get (success : Bool) (out : ByteArray) :
    (auctionEndCallStore success out)["success"]? = some (.bool success) := by
  change (auctionEndCallStore success out).get? "success" = some (.bool success)
  unfold auctionEndCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem evalExpr_auctionEnd_auctionEndTime (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage auctionEndTimeRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm auctionEndTimeRef =
      .ok { base := "auctionEndTime", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, auctionEndTimeRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "auctionEndTime", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_auctionEndTime)]
  erw [storageLocLoad_uint256]

theorem evalExpr_auctionEnd_beneficiary (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage beneficiaryRef) =
        .ok (.address (AccountAddress.ofNat (auctionEndBeneficiaryWordState evm).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm beneficiaryRef =
      .ok { base := "beneficiary", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "beneficiary", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_beneficiary)]
  erw [storageLocLoad_address_offset0]
  rfl

theorem evalExpr_auctionEnd_highestBid (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage highestBidRef) =
        .ok (.int (Int.ofNat (auctionEndHighestBidWordState evm).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm highestBidRef =
      .ok { base := "highestBid", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "highestBid", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_highestBid)]
  erw [storageLocLoad_uint256]
  rfl

theorem evalExpr_auctionEnd_ended_false (evm : EVM.State)
    (hzero : auctionEndEndedWordState evm = ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage endedRef) = .ok (.bool false) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm endedRef =
      .ok { base := "ended", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "ended", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_ended)]
  simpa [auctionEndEndedWordState, auctionEndEndedRawWordState] using!
    storageLocLoad_bool_offset0_false evm ⟨5⟩ hzero

theorem evalExpr_auctionEnd_ended_true (evm : EVM.State)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage endedRef) = .ok (.bool true) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm endedRef =
      .ok { base := "ended", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "ended", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_ended)]
  simpa [auctionEndEndedWordState, auctionEndEndedRawWordState] using!
    storageLocLoad_bool_offset0_true evm ⟨5⟩ hnz

theorem evalExpr_auctionEnd_time_true (evm : EVM.State)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .ge now (.storage auctionEndTimeRef)) = .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_auctionEndTime, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_time_false (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .ge now (.storage auctionEndTimeRef)) = .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_auctionEndTime, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_not_ended_true (evm : EVM.State)
    (hzero : auctionEndEndedWordState evm = ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.unary .not (.storage endedRef)) = .ok (.bool true) := by
  rw [evalExpr?]
  rw [evalExpr_auctionEnd_ended_false evm hzero]
  rfl

theorem evalExpr_auctionEnd_not_ended_false (evm : EVM.State)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.unary .not (.storage endedRef)) = .ok (.bool false) := by
  rw [evalExpr?]
  rw [evalExpr_auctionEnd_ended_true evm hnz]
  rfl

theorem evalExpr_auctionEnd_emptyBytes (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem evalExpr_auctionEnd_success (evm : EVM.State) (success : Bool) (out : ByteArray) :
    evalExpr? simpleAuctionConfig
      { contract := simpleAuctionContract, locals := auctionEndCallStore success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, auctionEndCallStore_success_get]

theorem auctionEndAssignEnded (evm : EVM.State) :
    assignStorageRef? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      .storage endedRef (.bool true) =
        .ok ({ contract := simpleAuctionContract, locals := ∅ }, auctionEndAfterEndedState evm) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := boolSt)
      (hbase := by simp)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
      (hty := by decide)
      (hloc := simpleAuctionConfig_storage_ended)
  erw [storageLocStore_bool_true_offset0]
  rfl

theorem simpleAuctionAuctionEndBodyReverts_time (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (UInt256.ofNat evm.executionEnv.block.time).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_time_false evm htime))

theorem simpleAuctionAuctionEndBodyReverts_ended (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_auctionEnd_not_ended_false evm hnz))

theorem simpleAuctionAuctionEndBodyReverts_callFailure
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hcall :
      callViaEVM fork (auctionEndAfterEndedState evm)
        (EVM.address
          (AccountAddress.ofNat
            (auctionEndBeneficiaryWordState (auctionEndAfterEndedState evm)).toNat))
        (Int.ofNat (auctionEndHighestBidWordState (auctionEndAfterEndedState evm)).toNat)
        ByteArray.empty (false, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure
      (hperm := Or.inr (by simpa [auctionEndAfterEndedState] using hperm))
      (evalExpr_auctionEnd_beneficiary (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_highestBid (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_emptyBytes (auctionEndAfterEndedState evm)) hcall) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_success evm' false out))

/-- Static mode: the body halts at the `ended` write. -/
theorem simpleAuctionAuctionEndBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm) hperm)

theorem simpleAuctionAuctionEndBodyReturns_callSuccess
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.block.time).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hcall :
      callViaEVM fork (auctionEndAfterEndedState evm)
        (EVM.address
          (AccountAddress.ofNat
            (auctionEndBeneficiaryWordState (auctionEndAfterEndedState evm)).toNat))
        (Int.ofNat (auctionEndHighestBidWordState (auctionEndAfterEndedState evm)).toNat)
        ByteArray.empty (true, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ auctionEndTransition.body
      (.returned { contract := simpleAuctionContract, locals := auctionEndCallStore true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallSuccess
      (hperm := Or.inr (by simpa [auctionEndAfterEndedState] using hperm))
      (evalExpr_auctionEnd_beneficiary (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_highestBid (auctionEndAfterEndedState evm))
      (evalExpr_auctionEnd_emptyBytes (auctionEndAfterEndedState evm)) hcall) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_success evm' true out)) ?_
  exact ExecBlock.nil

theorem auctionEndAfterEndedState_accountMap (evm : EVM.State) :
    (auctionEndAfterEndedState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨5⟩
        (auctionEndSetEndedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩)) := by
  simp [auctionEndAfterEndedState, storageStore_accountMap]

theorem auctionEndAfterEndedState_executionEnv (evm : EVM.State) :
    (auctionEndAfterEndedState evm).executionEnv = evm.executionEnv := by
  simp [auctionEndAfterEndedState, storageStore_executionEnv]

theorem auctionEndAfterEndedState_substate (evm : EVM.State) :
    (auctionEndAfterEndedState evm).substate = evm.substate := by
  unfold auctionEndAfterEndedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem auctionEndAfterEndedState_accountMap_init {σ A I} {g : Sat256} :
    (auctionEndAfterEndedState (initState σ g A I)).accountMap =
      auctionEndAfterEndedMap σ I := by
  simp [auctionEndAfterEndedState_accountMap, auctionEndAfterEndedMap,
    auctionEndEndedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage]

theorem auctionEndBeneficiaryWordState_afterEnded_init {σ A I} {g : Sat256} :
    auctionEndBeneficiaryWordState
      (auctionEndAfterEndedState (initState σ g A I)) =
      auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I := by
  unfold auctionEndBeneficiaryWordState auctionEndBeneficiaryRawWordState
    auctionEndBeneficiaryWord auctionEndBeneficiaryRawWord
  unfold Stele.EVM.storageLoad State.lookupAccount Account.lookupStorage
  rw [auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  simp [initState]

theorem auctionEndHighestBidWordState_afterEnded_init {σ A I} {g : Sat256} :
    auctionEndHighestBidWordState
      (auctionEndAfterEndedState (initState σ g A I)) =
      auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
  unfold auctionEndHighestBidWordState auctionEndHighestBidWord
  unfold Stele.EVM.storageLoad State.lookupAccount Account.lookupStorage
  rw [auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  simp [initState]

theorem auctionEndAfterEndedState_balance_init {σ A I} {g : Sat256} :
    (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) =
      ((auctionEndAfterEndedState (initState σ g A I)).accountMap.get?
        (auctionEndAfterEndedState (initState σ g A I)).executionEnv.codeOwner
          |>.elim ⟨0⟩ (·.balance)) := by
  rw [auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  rfl

theorem simpleAuctionX_auctionEnd_afterCall_revert {σ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨743⟩
      [⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6) o
      acc k C)
    (hosz : o.size < UInt256.size) :
    RDrev fork simpleAuctionBytecode g (initState σ g A I) :=
  simpleAuctionX_auctionEnd_requireRevert rd (by simp) hosz

theorem simpleAuctionX_auctionEnd_afterCall_return {σ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD fork simpleAuctionBytecode I g (initState σ g A I) ⟨743⟩
      [⟨1⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6) o
      acc k C)
    (hosz : o.size < UInt256.size) :
    RDret fork simpleAuctionBytecode g (initState σ g A I) acc ByteArray.empty :=
  simpleAuctionX_auctionEnd_requireReturn rd (by simp) hosz

theorem simpleAuctionAuctionEndBody {σ A I}
    {g : UInt256}
    (hcode : I.code = simpleAuctionBytecode)
    (hsel : selIs I ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨124⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
 :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract
      σ g A I := by
  have hsel' : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) ==
      I.calldata.extract 0 4) = true := by
    simpa [selIs] using hsel
  have hsz := simpleAuctionAuctionEndSelector_size hsel'
  have hd := simpleAuctionDispatch_auctionEnd (cd := I.calldata) hsel'
  have hdec := simpleAuctionDecode_auctionEnd (I := I) hsz
  let evm := initState σ (Sat256.ofUInt256 g) A I
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases htimeBad :
        (auctionEndTimestampWord I).toNat < (auctionEndAuctionEndWord σ I).toNat
    · have hbody :
          ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
            auctionEndTransition.body .reverted :=
        simpleAuctionAuctionEndBodyReverts_time evm
          (by simpa [evm, initState] using hwv)
          (by
            simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
              Stele.EVM.storageLoad, State.lookupAccount] using! htimeBad)
      exact (simpleAuctionX_auctionEnd_timeRevert (g := Sat256.ofUInt256 g) hwv hreach
          htimeBad)
        |>.reEquivExecutionRevert hcode hd hdec hbody
    · have htimeLe :
          (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat := by
        omega
      by_cases hendedZero : auctionEndEndedWord σ I = ⟨0⟩
      · have hendedSState : auctionEndEndedWordState evm = ⟨0⟩ := by
          simpa [evm, initState, auctionEndEndedWordState, auctionEndEndedRawWordState,
            auctionEndEndedWord, Stele.EVM.storageLoad, State.lookupAccount] using! hendedZero
        by_cases hperm : I.perm = true
        swap
        · -- static mode: both sides halt at the `ended` write
          have hpf : I.perm = false := by simpa using hperm
          have hbody := simpleAuctionAuctionEndBodyStatic (fork := fork) evm
            (by simpa [evm, initState] using hwv)
            (by
              simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using! htimeLe)
            hendedSState
            (by simp only [evm, initState]; exact hpf)
          exact (simpleAuctionX_auctionEnd_static (g := Sat256.ofUInt256 g) hpf hwv hreach
              htimeLe hendedZero)
            |>.reEquivStaticHalt hcode hd hdec hbody
        let evmAfter := auctionEndAfterEndedState evm
        by_cases hdepthEq : I.depth = 1024
        · let evmSFail : EVM.State :=
            { evmAfter with
              substate := (Ethereum.EVM.callSubstate fork evmAfter.accountMap
                (EVM.address
                  (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                    evmAfter.substate) }
          have hcall :
              callViaEVM fork evmAfter
                (EVM.address
                  (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                (Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat)
                ByteArray.empty (false, evmSFail, ByteArray.empty) := by
            apply callViaEVM.callNotMade
            · rfl
            · rfl
            · rintro ⟨_, hdepthNe⟩
              exact hdepthNe (by
                simpa [evmAfter, evm, initState, auctionEndAfterEndedState_executionEnv]
                  using hdepthEq)
          have hbody :
              ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                auctionEndTransition.body .reverted :=
            simpleAuctionAuctionEndBodyReverts_callFailure (hperm := hperm) evm evmSFail ByteArray.empty
              (by simpa [evm, initState] using hwv)
              (by
                simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using! htimeLe)
              hendedSState
              (by simpa [evmAfter] using hcall)
          exact (simpleAuctionX_auctionEnd_callDepthRevert (g := Sat256.ofUInt256 g) hperm
              hwv hreach htimeLe hendedZero hdepthEq)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hdepthLt : I.depth.val < 1024 := by
            have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
            have hneVal : I.depth.val ≠ 1024 := by
              intro hv
              apply hdepthEq
              exact Fin.ext hv
            omega
          by_cases hbalance : (
                auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
                  ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
                    (fun x => x.balance))
          · obtain ⟨σ', z, out, A_in, callGas, kCall, CCall, hTheta, rd743⟩ :=
              simpleAuctionX_auctionEnd_callMade (g := Sat256.ofUInt256 g) hperm hwv
                hreach htimeLe hendedZero hbalance hdepthLt
            obtain ⟨g'', A', hThetaEq⟩ := hTheta
            let targetE : EVM.Address :=
              AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                evmAfter.accountMap evmAfter.executionEnv)
            let valueE : ℤ :=
              Int.ofNat (auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv).toNat
            let evmECall : EVM.State :=
              { evmAfter with accountMap := σ', substate := A' }
            have hBenefE :
                auctionEndBeneficiaryWordState evmAfter =
                  auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmAfter, evm] using
                (auctionEndBeneficiaryWordState_afterEnded_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hHighE :
                auctionEndHighestBidWordState evmAfter =
                  auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmAfter, evm] using
                (auctionEndHighestBidWordState_afterEnded_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hAfterMapE :
                evmAfter.accountMap = auctionEndAfterEndedMap σ I := by
              simpa [evmAfter, evm] using
                (auctionEndAfterEndedState_accountMap_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hAfterEnvE : evmAfter.executionEnv = I := by
              simpa [evmAfter, evm] using!
                (auctionEndAfterEndedState_executionEnv
                  (initState σ (Sat256.ofUInt256 g) A I))
            have hBalE :
                (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩
                    (·.balance)) =
                  (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) := by
              simpa [evmAfter, evm] using
                (auctionEndAfterEndedState_balance_init
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g))
            have hcallE :
                callViaEVM fork evmAfter targetE valueE ByteArray.empty (z, evmECall, out) := by
              refine callViaEVM.callMade
                (valueWord := auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv)
                (σ' := σ') (g' := g'') (A' := A')
                ?_ ?_ ?_ ?_ ?_
              · exact (wordOfInt_ofNat_toNat
                  (auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv)).symm
              · refine ⟨callGas, A_in, ?_⟩
                rw [hAfterEnvE, hAfterMapE]
                simpa [targetE, hperm, accountAddress_roundtrip, hAfterMapE, hAfterEnvE,
                  initState] using hThetaEq
              · simp [evmECall]
              · simpa [hAfterMapE, hAfterEnvE, hBalE] using hbalance
              · intro hd
                exact hdepthEq (by
                  simpa [evmAfter, evm, initState, auctionEndAfterEndedState_executionEnv] using hd)
            have houtsz : out.size < UInt256.size := by
              have hsizeΘ := Theta_returnData_size_lt (fork := fork)
                (auctionEndAfterEndedMap σ I) A_in
                (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
                (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                  (auctionEndAfterEndedMap σ I) I))
                (toExecute fork (auctionEndAfterEndedMap σ I)
                  (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                    (auctionEndAfterEndedMap σ I) I)))
                callGas
                (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
                (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
                ByteArray.empty (I.depth + 1) I.block I.tx I.perm
                (by simp [UInt256.size])
              rw [← hThetaEq] at hsizeΘ
              exact hsizeΘ
            let evmSCall : EVM.State := evmECall
            have hBenefTarget :
                auctionEndBeneficiaryWord evmAfter.accountMap evmAfter.executionEnv =
                  auctionEndBeneficiaryWordState evmAfter := by
              simpa [hAfterMapE, hAfterEnvE] using hBenefE.symm
            have hTargetEq :
                targetE =
                  EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat) := by
              calc
                targetE =
                    AccountAddress.ofUInt256 (auctionEndBeneficiaryWordState evmAfter) := by
                  simp [targetE, hBenefTarget]
                _ = AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat := by
                  simpa [auctionEndBeneficiaryWordState] using
                    (accountAddress_masked_ofNat_toNat
                      (auctionEndBeneficiaryRawWordState evmAfter)).symm
                _ = EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat) := by
                  exact (evm_address_of_address_toNat
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat)).symm
            have hValueTarget :
                auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv =
                  auctionEndHighestBidWordState evmAfter := by
              simpa [hAfterMapE, hAfterEnvE] using hHighE.symm
            have hValueEq :
                valueE = Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat := by
              simpa [valueE, hValueTarget]
            have hcallS :
                callViaEVM fork evmAfter
                  (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                  (Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat)
                  ByteArray.empty (z, evmSCall, out) := by
              simpa [evmSCall, hTargetEq, hValueEq] using hcallE
            cases z
            · have hbody :
                  ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                    auctionEndTransition.body .reverted :=
                simpleAuctionAuctionEndBodyReverts_callFailure (hperm := hperm) evm evmSCall out
                  (by simpa [evm, initState] using hwv)
                  (by
                    simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                      Stele.EVM.storageLoad, State.lookupAccount] using! htimeLe)
                  hendedSState
                  (by simpa [evmAfter] using hcallS)
              have hrev : RDrev fork simpleAuctionBytecode (Sat256.ofUInt256 g)
                  (initState σ (Sat256.ofUInt256 g) A I) :=
                simpleAuctionX_auctionEnd_afterCall_revert
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g)
                  (rd := by simpa using rd743) houtsz
              exact hrev.reEquivExecutionRevert hcode hd hdec hbody
            · have hbody :
                  ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                    auctionEndTransition.body
                    (.returned { contract := simpleAuctionContract, locals := auctionEndCallStore true out }
                      evmSCall none) :=
                simpleAuctionAuctionEndBodyReturns_callSuccess (hperm := hperm) evm evmSCall out
                  (by simpa [evm, initState] using hwv)
                  (by
                    simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                      Stele.EVM.storageLoad, State.lookupAccount] using! htimeLe)
                  hendedSState
                  (by simpa [evmAfter] using hcallS)
              have hret : RDret fork simpleAuctionBytecode (Sat256.ofUInt256 g)
                  (initState σ (Sat256.ofUInt256 g) A I)
                  σ' ByteArray.empty :=
                simpleAuctionX_auctionEnd_afterCall_return
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g)
                  (rd := by simpa using rd743) houtsz
              exact hret.reEquivExecutionGen hcode hd hdec hbody
                (by rfl)
                (returnEquiv.fallthrough rfl rfl (by
                  simp [auctionEndTransition, encodeReturnValues?, encodeABIValues?,
                    encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
          · let evmSFail : EVM.State :=
              { evmAfter with
                substate := (Ethereum.EVM.callSubstate fork
                  evmAfter.accountMap (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                      evmAfter.substate) }
            have hHighE :
                auctionEndHighestBidWordState evmAfter =
                  auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmAfter, evm] using
                (auctionEndHighestBidWordState_afterEnded_init
                  (σ := σ) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hBalE :
                ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
                    (fun x => x.balance) =
                  (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) := by
              simpa [evmAfter, evm] using
                (auctionEndAfterEndedState_balance_init
                  (σ := σ) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g))
            have hcall :
                callViaEVM fork evmAfter
                  (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                  (Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat)
                  ByteArray.empty (false, evmSFail, ByteArray.empty) := by
              apply callViaEVM.callNotMade
              · rfl
              · rfl
              · rintro ⟨hvalueBal, _⟩
                have hvalueBal' :
                    auctionEndHighestBidWordState evmAfter ≤
                      (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                        ⟨0⟩ (·.balance)) := by
                  rw [wordOfInt_ofNat_toNat] at hvalueBal
                  exact hvalueBal
                have hvalueBalE :
                    auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
                      (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                        ⟨0⟩ (·.balance)) := by
                  simpa only [hHighE] using hvalueBal'
                exact hbalance (by simpa only [hBalE] using hvalueBalE)
            have hbody :
                ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                  auctionEndTransition.body .reverted :=
              simpleAuctionAuctionEndBodyReverts_callFailure (hperm := hperm) evm evmSFail ByteArray.empty
                (by simpa [evm, initState] using hwv)
                (by
                  simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                    Stele.EVM.storageLoad, State.lookupAccount] using! htimeLe)
                hendedSState
                (by simpa [evmAfter] using hcall)
            exact (simpleAuctionX_auctionEnd_callInsufficientRevert (g := Sat256.ofUInt256 g)
                hperm hwv hreach htimeLe hendedZero hbalance hdepthLt)
              |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hbody :
            ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
              auctionEndTransition.body .reverted :=
          simpleAuctionAuctionEndBodyReverts_ended evm
            (by simpa [evm, initState] using hwv)
            (by
              simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using! htimeLe)
            (by
              simpa [evm, initState, auctionEndEndedWordState, auctionEndEndedRawWordState,
                auctionEndEndedWord, Stele.EVM.storageLoad, State.lookupAccount] using! hendedZero)
        exact (simpleAuctionX_auctionEnd_endedRevert (g := Sat256.ofUInt256 g) hwv hreach
            htimeLe hendedZero)
          |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hbody :
        ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
          auctionEndTransition.body .reverted :=
      simpleAuctionAuctionEndBodyReverts_nonpayable
        (by simpa [evm, initState] using hwv)
    exact (simpleAuctionX_auctionEnd_nonpayable (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end SimpleAuction
