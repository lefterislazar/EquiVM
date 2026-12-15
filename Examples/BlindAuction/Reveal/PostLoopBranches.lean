import Examples.BlindAuction.Reveal.Body
import Lean.Elab.Tactic.AsAuxLemma

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open blindAuctionBlocks

set_option maxRecDepth 2000000
set_option maxHeartbeats 10000000
namespace BlindAuction

section Branches

variable {σ : AccountMap} {A : Substate}
variable {I : ExecutionEnv} {g : UInt256}
variable {callargs : Store} {values fakes secrets : List Value}
variable {loopLen secretsLenWord fakesLenWord valuesLenWord : UInt256}
variable {aDone : RevealLoopCursor} {LDone : Store}
variable {evmStele evmDone : EVM.State}
variable {gasArg : UInt256} {k1349 C1349 : ℕ}

variable (hcode : I.code = blindAuctionBytecode)
variable (hd : dispatchMsg blindAuctionContract I.calldata = some revealTransition)
variable (hdec :
  decodeCalldata (revealTransition.params.map Param.name)
    (transitionSignature revealTransition).paramTypes I.calldata = some callargs)
variable (hstore :
  callargs =
    (((∅ : Store).insert "values" (.array values)).insert "fakes" (.array fakes)).insert
      "secrets" (.array secrets))
variable (hpv : I.perm = true ∨ aDone.refund = ⟨0⟩)
variable (hevmStele : evmStele = initState σ (Sat256.ofUInt256 g) A I)
variable (hwvStele : evmStele.executionEnv.weiValue = ⟨0⟩)
variable (hafterBody :
  (Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner ⟨1⟩).toNat <
    (UInt256.ofNat evmStele.executionEnv.block.time).toNat)
variable (hbeforeBody :
  (UInt256.ofNat evmStele.executionEnv.block.time).toNat <
    (Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner ⟨2⟩).toNat)
variable (hbiddingAbsent : callargs.get? biddingEndRef.base = none)
variable (hrevealAbsent : callargs.get? revealEndRef.base = none)
variable (hvaluesGet : callargs.get? "values" = some (.array values))
variable (hfakesGet : callargs.get? "fakes" = some (.array fakes))
variable (hsecretsGet : callargs.get? "secrets" = some (.array secrets))
variable (hlenBodyLoop :
  Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner
    (bidsBase (.address evmStele.executionEnv.source)) = loopLen)
variable (hvaluesLenLoop : values.length = loopLen.toNat)
variable (hfakesLenLoop : fakes.length = loopLen.toNat)
variable (hsecretsLenLoop : secrets.length = loopLen.toNat)
variable (hrefundDone :
  LDone.get? "refund" = some (.int (Int.ofNat aDone.refund.toNat)))
variable (henvDone : evmDone.executionEnv = I)
variable (hloop :
  ExecForLoop fork blindAuctionConfig
    { contract := blindAuctionContract,
      locals := scratch_revealLoopStore callargs loopLen ⟨0⟩ ⟨0⟩ } evmStele
    (.binary .lt (.var "i") (.var "length")) scratch_revealLoopPostStmts
    scratch_revealLoopBodyStmts
    (.ok { contract := blindAuctionContract, locals := LDone } evmDone))
variable (rd1349 :
  RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
    (initState σ (Sat256.ofUInt256 g) A I) ⟨1349⟩
    [gasArg, revealScratchSenderWord I, aDone.refund, aDone.fp, ⟨0⟩, aDone.fp, ⟨0⟩,
      aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩, aDone.refund, loopLen,
      revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
      secretsLenWord, ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩,
      fakesLenWord, ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩,
      valuesLenWord, ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩,
      blindAuctionSelWord I]
    aDone.mem aDone.aw ByteArray.empty aDone.acc k1349 C1349)
variable (hawCall : UInt256.ofNat
  (MachineState.M
    (MachineState.M aDone.aw.toNat aDone.fp.toNat
      (⟨0⟩ : UInt256).toNat)
    aDone.fp.toNat (⟨0⟩ : UInt256).toNat) = aDone.aw)

include hcode hd hdec hstore hpv hevmStele hwvStele hafterBody hbeforeBody
  hbiddingAbsent hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop
  hvaluesLenLoop hfakesLenLoop hsecretsLenLoop hrefundDone henvDone hloop rd1349
  hawCall

set_option maxHeartbeats 10000000 in
theorem scratch_blindAuctionReveal_postLoop_callDepth_fromCall
    (hdepthEq : I.depth = 1024) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  obtain ⟨k1350, C1350, rd1350₀⟩ :=
    RD.callValueDepthLimitEmptyInOutOr rd1349 hpv ba_decode1349 hdepthEq (by simp)
  have hawCall' :
      UInt256.ofNat
        (MachineState.M (MachineState.M aDone.aw.toNat aDone.fp.toNat 0) aDone.fp.toNat 0) =
          aDone.aw := by
    simpa using hawCall
  have hpc : (⟨1349⟩ : UInt256) + ⟨1⟩ = ⟨1350⟩ := by
    decide
  have rd1350 : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
      [⟨0⟩, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩, aDone.refund,
        loopLen, revealScratchRevealEndWord σ I,
        revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      aDone.mem aDone.aw ByteArray.empty aDone.acc k1350 C1350 := by
    simpa [revealScratchSenderWord, hpc, hawCall'] using rd1350₀
  let evmSFail : EVM.State :=
    { evmDone with
      substate := (Ethereum.EVM.callSubstate fork evmDone.accountMap
        (EVM.address evmDone.executionEnv.source) evmDone.substate) }
  have hcallS :
      callViaEVM fork evmDone (EVM.address evmDone.executionEnv.source)
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (false, evmSFail, ByteArray.empty) := by
    apply callViaEVM.callNotMade
    · rfl
    · rfl
    · rintro ⟨_, hdepthNe⟩
      exact hdepthNe (by simpa [henvDone] using hdepthEq)
  have hbody :
      ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmStele
        callargs revealTransition.body .reverted := by
    exact scratch_blindAuctionRevealBodyReverts_callFailure_fromLoopOfLocals (hperm := by simpa only [wordOfInt_ofNat_toNat, henvDone, or_comm] using hpv)
      evmStele evmDone evmSFail callargs LDone values fakes secrets
      loopLen aDone.refund ByteArray.empty
      hwvStele hafterBody hbeforeBody hbiddingAbsent hrevealAbsent
      (by rw [hstore]; simp) hvaluesGet hfakesGet hsecretsGet
      hlenBodyLoop hvaluesLenLoop hfakesLenLoop hsecretsLenLoop
      hrefundDone hloop hcallS
  obtain ⟨k1405, C1405, rd1405⟩ : ∃ k' C',
      RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
        (initState σ (Sat256.ofUInt256 g) A I) ⟨1405⟩
        [⟨0⟩, aDone.refund, loopLen, revealScratchRevealEndWord σ I,
          revealScratchBiddingEndWord σ I, secretsLenWord,
          ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
          ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
          ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
        aDone.mem aDone.aw ByteArray.empty aDone.acc k' C' := by
    exact ⟨_, _, blindAuction_seg_1400_1405 (by rd_stack) (blindAuction_block_1395 (by rd_stack)
      (blindAuction_block_1350_taken (by rd_stack) (by decide) rd1350))⟩
  have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
    exact blindAuction_block_1410 (by rd_stack)
      (blindAuction_seg_1405_1410_fallthrough (by rd_stack) rfl rd1405)
  exact hrev.reEquivExecutionRevert hcode hd hdec (by
    rw [hevmStele] at hbody
    exact hbody)

set_option maxHeartbeats 10000000 in
theorem scratch_blindAuctionReveal_postLoop_callInsufficient_fromCall
    (hsubDone : evmDone.substate = A)
    (haccountsDone : aDone.acc = evmDone.accountMap)
    (hdepthLt : I.depth.val < 1024)
    (hbalance :
      ¬ aDone.refund ≤ (aDone.acc.get? I.codeOwner |>.elim ⟨0⟩ (·.balance))) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  obtain ⟨k1350, C1350, rd1350₀⟩ :=
    RD.callValueInsufficientBalanceEmptyInOutOr rd1349 hpv ba_decode1349 hbalance hdepthLt
      (by simp)
  have hawCall' :
      UInt256.ofNat
        (MachineState.M (MachineState.M aDone.aw.toNat aDone.fp.toNat 0) aDone.fp.toNat 0) =
          aDone.aw := by
    simpa using hawCall
  have hpc : (⟨1349⟩ : UInt256) + ⟨1⟩ = ⟨1350⟩ := by
    decide
  have rd1350 : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
      [⟨0⟩, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩, aDone.refund,
        loopLen, revealScratchRevealEndWord σ I,
        revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      aDone.mem aDone.aw ByteArray.empty aDone.acc k1350 C1350 := by
    simpa [revealScratchSenderWord, hpc, hawCall'] using rd1350₀
  let evmEDone : EVM.State :=
    { evmDone with accountMap := aDone.acc }
  have hevmEDone : evmEDone = evmDone := by
    cases evmDone <;> simp_all [evmEDone]
  have hAddressId (a : AccountAddress) : EVM.address a = a := by
    apply Fin.ext
    simp [EVM.address, EVM.uintN]
    exact Nat.mod_eq_of_lt a.isLt
  have hTargetEq :
      AccountAddress.ofUInt256 (revealScratchSenderWord I) =
        EVM.address evmDone.executionEnv.source := by
    calc
      AccountAddress.ofUInt256 (revealScratchSenderWord I) = I.source := by
        simpa [revealScratchSenderWord] using accountAddress_roundtrip I.source
      _ = EVM.address evmDone.executionEnv.source := by
        simp [henvDone, hAddressId]
  let evmEFail : EVM.State :=
    { evmEDone with
      substate := (Ethereum.EVM.callSubstate fork evmEDone.accountMap
        (AccountAddress.ofUInt256 (revealScratchSenderWord I)) evmEDone.substate) }
  have hcallE :
      callViaEVM fork evmEDone
        (AccountAddress.ofUInt256 (revealScratchSenderWord I))
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (false, evmEFail, ByteArray.empty) := by
    apply callViaEVM.callNotMade
    · rfl
    · rfl
    · rintro ⟨hvalueBal, _⟩
      rw [wordOfInt_ofNat_toNat] at hvalueBal
      exact hbalance (by simpa [evmEDone, haccountsDone, henvDone] using hvalueBal)
  let evmSFail : EVM.State := evmEFail
  have hcallS :
      callViaEVM fork evmDone (EVM.address evmDone.executionEnv.source)
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (false, evmSFail, ByteArray.empty) := by
    rw [hevmEDone] at hcallE
    simpa [evmSFail, hTargetEq] using hcallE
  have hbody :
      ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmStele
        callargs revealTransition.body .reverted := by
    exact
      scratch_blindAuctionRevealBodyReverts_callFailure_fromLoopOfLocals (hperm := by simpa only [wordOfInt_ofNat_toNat, henvDone, or_comm] using hpv)
        evmStele evmDone evmSFail callargs LDone values fakes secrets
        loopLen aDone.refund ByteArray.empty
        hwvStele hafterBody hbeforeBody hbiddingAbsent hrevealAbsent
        (by rw [hstore]; simp) hvaluesGet hfakesGet hsecretsGet
        hlenBodyLoop hvaluesLenLoop hfakesLenLoop hsecretsLenLoop
        hrefundDone hloop hcallS
  obtain ⟨k1405, C1405, rd1405⟩ : ∃ k' C',
      RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
        (initState σ (Sat256.ofUInt256 g) A I) ⟨1405⟩
        [⟨0⟩, aDone.refund, loopLen, revealScratchRevealEndWord σ I,
          revealScratchBiddingEndWord σ I, secretsLenWord,
          ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
          ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
          ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
        aDone.mem aDone.aw ByteArray.empty aDone.acc k' C' := by
    exact ⟨_, _, blindAuction_seg_1400_1405 (by rd_stack) (blindAuction_block_1395 (by rd_stack)
      (blindAuction_block_1350_taken (by rd_stack) (by decide) rd1350))⟩
  have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
    exact blindAuction_block_1410 (by rd_stack)
      (blindAuction_seg_1405_1410_fallthrough (by rd_stack) rfl rd1405)
  exact hrev.reEquivExecutionRevert hcode hd hdec (by
    rw [hevmStele] at hbody
    exact hbody)

omit hcode hd hdec hstore hevmStele hwvStele hafterBody hbeforeBody hbiddingAbsent
  hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop hvaluesLenLoop
  hfakesLenLoop hsecretsLenLoop hrefundDone henvDone hloop in
theorem scratch_blindAuctionReveal_postLoop_callMade_step
    (hdepthLt : I.depth.val < 1024)
    (hbalance :
      aDone.refund ≤ (aDone.acc.get? I.codeOwner |>.elim ⟨0⟩ (·.balance))) :
    ∃ (σ' : AccountMap)
      (z : Bool) (out : ByteArray) (A_in : Substate) (callGas : UInt256) (k1350 C1350 : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, out) = Ethereum.EVM.Θ fork aDone.acc A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner))
          (AccountAddress.ofUInt256 (revealScratchSenderWord I))
          (toExecute fork aDone.acc (AccountAddress.ofUInt256 (revealScratchSenderWord I)))
          callGas aDone.refund aDone.refund
          ByteArray.empty (I.depth + 1) I.block I.tx I.perm)
      ∧ out.size < UInt256.size
      ∧ RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
          [(if z then ⟨1⟩ else ⟨0⟩), aDone.fp, aDone.refund,
            revealScratchSenderWord I, ⟨0⟩, aDone.refund, loopLen,
            revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I,
            secretsLenWord, ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
            ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
            ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
          aDone.mem aDone.aw out σ' k1350 C1350 := by
  obtain ⟨σ', z, out, A_in, callGas, k1350, C1350, hThetaRaw, rd1350₀,
      houtSize⟩ :=
    RD.callValueMadeEmptyInOutOr rd1349 ba_decode1349 hpv hbalance hdepthLt (by simp)
  have hawCall' :
      UInt256.ofNat
        (MachineState.M (MachineState.M aDone.aw.toNat aDone.fp.toNat 0) aDone.fp.toNat 0) =
          aDone.aw := by
    simpa using hawCall
  have hpc : (⟨1349⟩ : UInt256) + ⟨1⟩ = ⟨1350⟩ := by
    decide
  refine ⟨σ', z, out, A_in, callGas, k1350, C1350, ?_, houtSize, ?_⟩
  · simpa [initState] using hThetaRaw
  · simpa [revealScratchSenderWord, hpc, hawCall'] using rd1350₀

omit hcode hd hdec hstore hpv hevmStele hwvStele hafterBody hbeforeBody hbiddingAbsent
  hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop hvaluesLenLoop
  hfakesLenLoop hsecretsLenLoop hrefundDone henvDone hloop rd1349 hawCall in
theorem scratch_blindAuctionReveal_postLoop_postCallNonempty
    {σ' : AccountMap}
    {out : ByteArray} {k C : ℕ} {z : UInt256}
    (rd : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
      [z, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩, aDone.refund,
        loopLen, revealScratchRevealEndWord σ I,
        revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      aDone.mem aDone.aw out σ' k C)
    (ho0 : out.size ≠ 0) (hosz : out.size < UInt256.size) :
    ∃ mem' aw' k' C', RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1405⟩
      [z, aDone.refund, loopLen, revealScratchRevealEndWord σ I,
        revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      mem' aw' out σ' k' C' := by
  have hsz : (UInt256.ofNat out.size).toNat = out.size := UInt256.toNat_ofNat_of_lt hosz
  have hne : UInt256.ofNat out.size ≠ ⟨0⟩ := by
    intro h
    have hnat : (UInt256.ofNat out.size).toNat = 0 := by rw [h]; rfl
    exact ho0 (by rwa [hsz] at hnat)
  have r1 := blindAuction_block_1363 (by rd_stack)
    (by rw [hsz]; exact Nat.le_of_eq (Nat.zero_add _))
    (blindAuction_block_1350_fallthrough (by rd_stack) (u256_eq_of_ne hne) rd)
  exact ⟨_, _, _, _, blindAuction_seg_1400_1405 (by rd_stack) r1⟩

omit rd1349 hawCall in
theorem scratch_blindAuctionReveal_postLoop_callMade_failure
    {σ' : AccountMap}
    {out : ByteArray} {k1350 C1350 : ℕ} {evmSCall : EVM.State}
    (houtSize : out.size < UInt256.size)
    (rd1350 : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
      [⟨0⟩, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩, aDone.refund,
        loopLen, revealScratchRevealEndWord σ I,
        revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      aDone.mem aDone.aw out σ' k1350 C1350)
    (hcallS :
      callViaEVM fork evmDone (EVM.address evmDone.executionEnv.source)
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (false, evmSCall, out)) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  have hbody :
      ExecTransitionBody fork blindAuctionConfig blindAuctionContract
        evmStele callargs revealTransition.body .reverted := by
    exact
      scratch_blindAuctionRevealBodyReverts_callFailure_fromLoopOfLocals (hperm := by simpa only [wordOfInt_ofNat_toNat, henvDone, or_comm] using hpv)
        evmStele evmDone evmSCall callargs LDone values fakes secrets
        loopLen aDone.refund out
        hwvStele hafterBody hbeforeBody hbiddingAbsent hrevealAbsent
        (by rw [hstore]; simp) hvaluesGet hfakesGet hsecretsGet
        hlenBodyLoop hvaluesLenLoop hfakesLenLoop hsecretsLenLoop
        hrefundDone hloop hcallS
  by_cases hout0 : out.size = 0
  · as_aux_lemma =>
    have houtEmpty : out = ByteArray.empty := by
      apply ByteArray.ext
      change out.data = #[]
      exact Array.eq_empty_of_size_eq_zero (by
        change out.size = 0
        exact hout0)
    obtain ⟨k1405, C1405, rd1405⟩ : ∃ k' C',
        RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨1405⟩
          [⟨0⟩, aDone.refund, loopLen, revealScratchRevealEndWord σ I,
            revealScratchBiddingEndWord σ I, secretsLenWord,
            ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
            ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
            ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
          aDone.mem aDone.aw ByteArray.empty σ' k' C' := by
      have rd1350Empty : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
          [⟨0⟩, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩,
            aDone.refund, loopLen, revealScratchRevealEndWord σ I,
            revealScratchBiddingEndWord σ I, secretsLenWord,
            ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
            ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
            ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
          aDone.mem aDone.aw ByteArray.empty σ' k1350 C1350 := by
        simpa [houtEmpty] using rd1350
      exact ⟨_, _, blindAuction_seg_1400_1405 (by rd_stack) (blindAuction_block_1395 (by rd_stack)
      (blindAuction_block_1350_taken (by rd_stack) (by decide) rd1350Empty))⟩
    have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
        (initState σ (Sat256.ofUInt256 g) A I) := by
      exact blindAuction_block_1410 (by rd_stack)
        (blindAuction_seg_1405_1410_fallthrough (by rd_stack) rfl rd1405)
    exact hrev.reEquivExecutionRevert hcode hd hdec (by
      rw [hevmStele] at hbody
      exact hbody)
  · as_aux_lemma =>
    obtain ⟨mem1405, aw1405, k1405, C1405, rd1405⟩ :=
      scratch_blindAuctionReveal_postLoop_postCallNonempty
        (σ := σ)         (A := A) (I := I) (g := g) (loopLen := loopLen)
        (secretsLenWord := secretsLenWord) (fakesLenWord := fakesLenWord)
        (valuesLenWord := valuesLenWord) (aDone := aDone)
        (σ' := σ') (out := out) (k := k1350) (C := C1350)
        (z := ⟨0⟩) rd1350 hout0 houtSize
    have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
        (initState σ (Sat256.ofUInt256 g) A I) := by
      exact blindAuction_block_1410 (by rd_stack)
        (blindAuction_seg_1405_1410_fallthrough (by rd_stack) rfl rd1405)
    exact hrev.reEquivExecutionRevert hcode hd hdec (by
      rw [hevmStele] at hbody
      exact hbody)

omit rd1349 hawCall in
theorem scratch_blindAuctionReveal_postLoop_callMade_success
    {σ' : AccountMap}
    {out : ByteArray} {k1350 C1350 : ℕ} {evmSCall : EVM.State}
    (houtSize : out.size < UInt256.size)
    (hAccounts : σ' = evmSCall.accountMap)
    (rd1350 : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
      [⟨1⟩, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩, aDone.refund,
        loopLen, revealScratchRevealEndWord σ I,
        revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      aDone.mem aDone.aw out σ' k1350 C1350)
    (hcallS :
      callViaEVM fork evmDone (EVM.address evmDone.executionEnv.source)
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (true, evmSCall, out)) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  have hbody :
      ExecTransitionBody fork blindAuctionConfig blindAuctionContract
        evmStele callargs revealTransition.body
        (.returned
          ({ contract := blindAuctionContract,
             locals := scratch_revealCallStoreOf LDone true out } :
            Frame)
          evmSCall none) := by
    exact
      scratch_blindAuctionRevealBodyReturns_callSuccess_fromLoopOfLocals (hperm := by simpa only [wordOfInt_ofNat_toNat, henvDone, or_comm] using hpv)
        evmStele evmDone evmSCall callargs LDone values fakes secrets
        loopLen aDone.refund out
        hwvStele hafterBody hbeforeBody hbiddingAbsent hrevealAbsent
        (by rw [hstore]; simp) hvaluesGet hfakesGet hsecretsGet
        hlenBodyLoop hvaluesLenLoop hfakesLenLoop hsecretsLenLoop
        hrefundDone hloop hcallS
  by_cases hout0 : out.size = 0
  · as_aux_lemma =>
    have houtEmpty : out = ByteArray.empty := by
      apply ByteArray.ext
      change out.data = #[]
      exact Array.eq_empty_of_size_eq_zero (by
        change out.size = 0
        exact hout0)
    obtain ⟨k1405, C1405, rd1405⟩ : ∃ k' C',
        RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨1405⟩
          [⟨1⟩, aDone.refund, loopLen, revealScratchRevealEndWord σ I,
            revealScratchBiddingEndWord σ I, secretsLenWord,
            ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
            ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
            ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
          aDone.mem aDone.aw ByteArray.empty σ' k' C' := by
      have rd1350Empty : RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨1350⟩
          [⟨1⟩, aDone.fp, aDone.refund, revealScratchSenderWord I, ⟨0⟩,
            aDone.refund, loopLen, revealScratchRevealEndWord σ I,
            revealScratchBiddingEndWord σ I, secretsLenWord,
            ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
            ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
            ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
          aDone.mem aDone.aw ByteArray.empty σ' k1350 C1350 := by
        simpa [houtEmpty] using rd1350
      exact ⟨_, _, blindAuction_seg_1400_1405 (by rd_stack) (blindAuction_block_1395 (by rd_stack)
      (blindAuction_block_1350_taken (by rd_stack) (by decide) rd1350Empty))⟩
    have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
        (initState σ (Sat256.ofUInt256 g) A I)
        σ' ByteArray.empty := by
      exact blindAuction_block_276 (by rd_stack) (blindAuction_block_1413 (by rd_stack)
        (by jump_dest) (blindAuction_seg_1405_1410_taken (by rd_stack) (by decide) rd1405))
    exact hret.reEquivExecutionGen hcode hd hdec
      (by
        rw [hevmStele] at hbody
        exact hbody)
      hAccounts
      (returnEquiv.fallthrough rfl rfl (by
              simp [revealTransition, encodeReturnValues?, encodeABIValues?,
                encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))
  · as_aux_lemma =>
    obtain ⟨mem1405, aw1405, k1405, C1405, rd1405⟩ :=
      scratch_blindAuctionReveal_postLoop_postCallNonempty
        (σ := σ)         (A := A) (I := I) (g := g) (loopLen := loopLen)
        (secretsLenWord := secretsLenWord) (fakesLenWord := fakesLenWord)
        (valuesLenWord := valuesLenWord) (aDone := aDone)
        (σ' := σ') (out := out) (k := k1350) (C := C1350)
        (z := ⟨1⟩) rd1350 hout0 houtSize
    have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
        (initState σ (Sat256.ofUInt256 g) A I)
        σ' ByteArray.empty := by
      exact blindAuction_block_276 (by rd_stack) (blindAuction_block_1413 (by rd_stack)
        (by jump_dest) (blindAuction_seg_1405_1410_taken (by rd_stack) (by decide) rd1405))
    exact hret.reEquivExecutionGen hcode hd hdec
      (by
        rw [hevmStele] at hbody
        exact hbody)
      hAccounts
      (returnEquiv.fallthrough rfl rfl (by
              simp [revealTransition, encodeReturnValues?, encodeABIValues?,
                encodeABIValuesFrom?, abiTupleHeadSize?]; rfl))

set_option maxHeartbeats 10000000 in
theorem scratch_blindAuctionReveal_postLoop_callMade_fromCall
    (hsubDone : evmDone.substate = A)
    (haccountsDone : aDone.acc = evmDone.accountMap)
    (hdepthLt : I.depth.val < 1024)
    (hdepthNe : ¬ I.depth = 1024)
    (hbalance :
      aDone.refund ≤ (aDone.acc.get? I.codeOwner |>.elim ⟨0⟩ (·.balance))) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ g A I := by
  obtain ⟨σ', z, out, A_in, callGas, k1350, C1350,
      hTheta, houtSize, rd1350⟩ :=
    scratch_blindAuctionReveal_postLoop_callMade_step

      (σ := σ) (A := A)
      (I := I) (g := g)
      (loopLen := loopLen) (secretsLenWord := secretsLenWord)
      (fakesLenWord := fakesLenWord) (valuesLenWord := valuesLenWord)
      (aDone := aDone) (gasArg := gasArg) (k1349 := k1349) (C1349 := C1349)
      hpv rd1349 hawCall hdepthLt hbalance
  let evmEDone : EVM.State :=
    { evmDone with accountMap := aDone.acc }
  have hevmEDone : evmEDone = evmDone := by
    cases evmDone <;> simp_all [evmEDone]
  have hAddressId (a : AccountAddress) : EVM.address a = a := by
    apply Fin.ext
    simp [EVM.address, EVM.uintN]
    exact Nat.mod_eq_of_lt a.isLt
  have hTargetEq :
      AccountAddress.ofUInt256 (revealScratchSenderWord I) =
        EVM.address evmDone.executionEnv.source := by
    calc
      AccountAddress.ofUInt256 (revealScratchSenderWord I) = I.source := by
        simpa [revealScratchSenderWord] using accountAddress_roundtrip I.source
      _ = EVM.address evmDone.executionEnv.source := by
        simp [henvDone, hAddressId]
  obtain ⟨g'', A', hThetaEq⟩ := hTheta
  let evmECall : EVM.State :=
    { evmEDone with
      accountMap := σ',
      substate := A' }
  have hcallE :
      callViaEVM fork evmEDone
        (AccountAddress.ofUInt256 (revealScratchSenderWord I))
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (z, evmECall, out) := by
    refine callViaEVM.callMade
      (valueWord := aDone.refund)
      (σ' := σ') (g' := g'') (A' := A')
      ?_ ?_ ?_ ?_ ?_
    · exact (wordOfInt_ofNat_toNat aDone.refund).symm
    · refine ⟨callGas, A_in, ?_⟩
      simpa [evmEDone, evmECall, haccountsDone, henvDone,
        revealScratchSenderWord, accountAddress_roundtrip] using hThetaEq
    · simp [evmECall]
    · simpa [evmEDone, haccountsDone, henvDone] using hbalance
    · intro hd'
      exact hdepthNe (by simpa [evmEDone, henvDone] using hd')
  let evmSCall : EVM.State := evmECall
  have hcallS :
      callViaEVM fork evmDone (EVM.address evmDone.executionEnv.source)
        (Int.ofNat aDone.refund.toNat) ByteArray.empty
        (z, evmSCall, out) := by
    rw [hevmEDone] at hcallE
    simpa [evmSCall, hTargetEq] using hcallE
  cases z
  · exact scratch_blindAuctionReveal_postLoop_callMade_failure (hpv := hpv) (henvDone := henvDone)

      (σ := σ)  (A := A)
      (I := I) (g := g)
      (callargs := callargs) (values := values) (fakes := fakes) (secrets := secrets)
      (loopLen := loopLen) (secretsLenWord := secretsLenWord)
      (fakesLenWord := fakesLenWord) (valuesLenWord := valuesLenWord)
      (aDone := aDone) (LDone := LDone) (evmStele := evmStele) (evmDone := evmDone)
      (σ' := σ') (out := out) (k1350 := k1350) (C1350 := C1350)
      (evmSCall := evmSCall)
      hcode hd hdec hstore hevmStele hwvStele hafterBody hbeforeBody hbiddingAbsent
      hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop hvaluesLenLoop
      hfakesLenLoop hsecretsLenLoop hrefundDone hloop houtSize
      (by simpa using rd1350)
      (by simpa using hcallS)
  · have hAccounts : σ' = evmSCall.accountMap := by
      simp [evmSCall, evmECall]
    exact scratch_blindAuctionReveal_postLoop_callMade_success (hpv := hpv) (henvDone := henvDone)

      (σ := σ)  (A := A)
      (I := I) (g := g)
      (callargs := callargs) (values := values) (fakes := fakes) (secrets := secrets)
      (loopLen := loopLen) (secretsLenWord := secretsLenWord)
      (fakesLenWord := fakesLenWord) (valuesLenWord := valuesLenWord)
      (aDone := aDone) (LDone := LDone) (evmStele := evmStele) (evmDone := evmDone)
      (σ' := σ') (out := out) (k1350 := k1350) (C1350 := C1350)
      (evmSCall := evmSCall)
      hcode hd hdec hstore hevmStele hwvStele hafterBody hbeforeBody hbiddingAbsent
      hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop hvaluesLenLoop
      hfakesLenLoop hsecretsLenLoop hrefundDone hloop houtSize hAccounts
      (by simpa using rd1350)
      (by simpa using hcallS)

end Branches

end BlindAuction
