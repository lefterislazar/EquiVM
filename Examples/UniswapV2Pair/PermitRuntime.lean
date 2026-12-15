import Examples.UniswapV2Pair.PermitHashMemory
import Examples.UniswapV2Pair.Name
import Examples.UniswapV2Pair.RuntimeBlocks_022
import Examples.UniswapV2Pair.RuntimeBlocks_023
import Examples.UniswapV2Pair.RuntimeBlocks_027
import Examples.UniswapV2Pair.RuntimeBlocks_005
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace UniswapV2Pair
open uniswapV2PairBlocks

/-- Restate a cursor's stack, memory and active words. -/
theorem RD.permitRestate {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {stk stk' : List UInt256} {mem mem' : ByteArray}
    {aw aw' : UInt256} {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C) (hs : stk = stk') (hm : mem = mem')
    (ha : aw = aw') :
    RD fork code ee g s0 pc stk' mem' aw' rdata acc k C :=
  hs ▸ hm ▸ ha ▸ h

/-- A word read above a write in bounds. -/
theorem permitMemLoadAbove (w : UInt256) (M : ByteArray) (d r : Nat) (hd : d ≤ M.size)
    (hr : d + 32 ≤ r) (hin : r + 32 ≤ M.size) (hr' : r < 2 ^ 32) :
    memLoad (UInt256.ofNat r) (w.toByteArray.write 0 M d 32) = memLoad (UInt256.ofNat r) M :=
  Reasoning.VyperDispatch.memLoad_above_write _ M d r (by rw [toByteArray_size]) hd hr hin (lt_trans hr' (by decide))

/-- Normalise a generated summary over 32-byte writes at literal offsets: literal arithmetic,
sizes and word loads (`Name.lean` helpers), plus the given facts about the base memory. -/
macro "permit_mem_simp" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" " at " r:ident : tactic =>
  `(tactic| simp (disch := first
      | decide
      | omega
      | (simp (disch := decide) only [strSizeW, $ts,*]; done)
      | (simp (disch := decide) only [strSizeW, $ts,*]; decide)) only
      [rd_block, strLit_add, strLit_sub, ulit_toNat', Nat.reduceAdd, Nat.reduceSub, strMemLoadW,
        strMemLoadBelow, permitMemLoadAbove, $ts,*] at $r:ident)

set_option maxHeartbeats 2000000 in
theorem RD.uniswapPermitStructHash {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {nonce owner spender value deadline domain s r v ret : UInt256}
    {R : List UInt256} {baseMem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5589⟩
      (nonce :: ⟨1⟩ :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: owner :: solcAddrMask ::
        domain :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 3) rdata σ k C)
    (hbaseSize : baseMem.size = 96)
    (hbaseRead64 :
      baseMem.readWithPadding 64 32 = UInt256.toByteArray (⟨128⟩ : UInt256))
    (hspenderMask : UInt256.land spender solcAddrMask = spender)
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5688⟩
      (permitRuntimeStructHashWord baseMem owner spender value nonce deadline ::
        ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: ⟨128⟩ :: ⟨1⟩ ::
        domain :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeStructHashMem baseMem owner spender value nonce deadline)
      (UInt256.ofNat 11) rdata σ k' C' := by
  have hload : memLoad (UInt256.ofNat 64) baseMem = UInt256.ofNat 128 :=
    mloadWordValue_of_readWithPadding (by rw [hbaseSize]; decide) hbaseRead64
  have h' : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5589)
      (nonce :: UInt256.ofNat 1 :: UInt256.ofNat 64 :: UInt256.ofNat 32 :: UInt256.ofNat 0 ::
        owner :: solcAddrMask :: domain :: s :: r :: v :: deadline :: value :: spender :: owner ::
        ret :: R) baseMem (UInt256.ofNat 3) rdata σ k C := h
  obtain ⟨_, _, r1⟩ := RD.pack (uniswapV2Pair_seg_5589_5688 (by rd_stack) h')
  permit_mem_simp [hload, hbaseSize, hspenderMask] at r1
  refine ⟨_, _, RD.permitRestate r1 ?_ ?_ (by decide)⟩
  · rfl
  · rfl

set_option maxHeartbeats 2000000 in
theorem RD.uniswapPermitDigestHash {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {structHash domain s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {baseMem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5688⟩
      (structHash :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: ⟨128⟩ :: ⟨1⟩ ::
        domain :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 11) rdata σ k C)
    (hbaseSize : baseMem.size = 352)
    (hbaseRead64 :
      baseMem.readWithPadding 64 32 = UInt256.toByteArray (⟨352⟩ : UInt256))
    (hov : R.length + 20 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5746⟩
      (permitRuntimeDigestWord baseMem domain structHash ::
        ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: ⟨128⟩ :: ⟨1⟩ :: ⟨450⟩ ::
        s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeDigestMem baseMem domain structHash)
      (UInt256.ofNat 15) rdata σ k' C' := by
  have hload : memLoad (UInt256.ofNat 64) baseMem = UInt256.ofNat 352 :=
    mloadWordValue_of_readWithPadding (by rw [hbaseSize]; decide) hbaseRead64
  have h' : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5688)
      (structHash :: UInt256.ofNat 64 :: UInt256.ofNat 32 :: UInt256.ofNat 0 ::
        UInt256.ofNat 128 :: UInt256.ofNat 1 ::
        domain :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 11) rdata σ k C := h
  obtain ⟨_, _, r1⟩ := RD.pack (uniswapV2Pair_seg_5688_5746 (by rd_stack) h')
  permit_mem_simp [hload, hbaseSize] at r1
  refine ⟨_, _, RD.permitRestate r1 ?_ ?_ (by decide)⟩
  · rfl
  · rfl

set_option maxHeartbeats 2000000 in
/-- The ecrecover input buffer is written and the `STATICCALL` arguments are on the stack. -/
theorem RD.uniswapPermitEcrecoverCallReady {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {baseMem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5746⟩
      (digest :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: ⟨128⟩ :: ⟨1⟩ :: ⟨450⟩ ::
        s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 15) rdata σ k C)
    (hbaseSize : baseMem.size = 450)
    (hvMask : UInt256.land (⟨255⟩ : UInt256) v = v)
    (hov : R.length + 24 ≤ 1024) :
    ∃ (gasArg : UInt256) (k' C' : ℕ), RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0
      (UInt256.ofNat 5813)
      (gasArg :: UInt256.ofNat 1 :: UInt256.ofNat 482 :: UInt256.ofNat 128 ::
        UInt256.ofNat 450 :: UInt256.ofNat 32 :: UInt256.ofNat 610 :: UInt256.ofNat 1 ::
        UInt256.ofNat 0 :: digest :: s :: r :: v :: deadline :: value :: spender :: owner ::
        ret :: R)
      (permitRuntimeEcrecoverInputMem baseMem digest v r s) (UInt256.ofNat 20) rdata σ k' C' := by
  have h' : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 (UInt256.ofNat 5746)
      (digest :: UInt256.ofNat 64 :: UInt256.ofNat 32 :: UInt256.ofNat 0 :: UInt256.ofNat 128 ::
        UInt256.ofNat 1 :: UInt256.ofNat 450 ::
        s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 15) rdata σ k C := h
  have hv2 : UInt256.land v (UInt256.ofNat 255) = v := by rw [u256_land_comm]; exact hvMask
  have hIn : UInt256.ofNat 482 + (UInt256.ofNat 128).sub (UInt256.ofNat 482) =
      UInt256.ofNat 128 := by decide
  have hOut : UInt256.ofNat 482 + UInt256.lnot (UInt256.ofNat 31) = UInt256.ofNat 450 := by decide
  obtain ⟨_, _, r1⟩ := RD.pack (uniswapV2Pair_seg_5746_5813 (by rd_stack) h')
  permit_mem_simp [hbaseSize, hv2, hvMask, hOut, hIn] at r1
  exact ⟨_, _, _, RD.permitRestate r1 rfl rfl (by decide)⟩

set_option maxHeartbeats 2000000 in
theorem RD.uniswapPermitEcrecoverStaticcallMade {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {baseMem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5746⟩
      (digest :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: ⟨128⟩ :: ⟨1⟩ :: ⟨450⟩ ::
        s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 15) rdata σ k C)
    (hbaseSize : baseMem.size = 450)
    (hvMask : UInt256.land (⟨255⟩ : UInt256) v = v)
    (hdepth : ee.depth.val < 1024)
    (hov : R.length + 24 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner))
          (AccountAddress.ofUInt256 (⟨1⟩ : UInt256))
          (toExecute fork σ (AccountAddress.ofUInt256 (⟨1⟩ : UInt256)))
          callGas ⟨0⟩ ⟨0⟩
          ((permitRuntimeEcrecoverInputMem baseMem digest v r s).readWithPadding 482 128)
          (ee.depth + 1) ee.block ee.tx false)
      ∧ RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5814⟩
          ((if z then ⟨1⟩ else ⟨0⟩) :: ⟨610⟩ :: ⟨1⟩ :: ⟨0⟩ ::
            digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
          (o.write 0 (permitRuntimeEcrecoverInputMem baseMem digest v r s) 450
            (min (⟨32⟩ : UInt256) (UInt256.ofNat o.size)).toNat)
          (UInt256.ofNat 20) o σ' k' C'
      ∧ o.size < UInt256.size := by
  obtain ⟨_, _, _, rd5813⟩ := RD.uniswapPermitEcrecoverCallReady h hbaseSize hvMask hov
  obtain ⟨σ', z, o, A_in, callGas, k', C', htheta, rd5814, houtSize⟩ :=
    RD.solcStaticcall rd5813 (by uniswap_decode) hdepth
      (by simp only [List.length_cons]; omega)
  refine ⟨σ', z, o, A_in, callGas, k', C', ?_, RD.permitRestate rd5814 rfl rfl (by decide),
    houtSize⟩
  simpa using! htheta

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverStaticcallDepthReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {baseMem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5746⟩
      (digest :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: ⟨128⟩ :: ⟨1⟩ :: ⟨450⟩ ::
        s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      baseMem (UInt256.ofNat 15) rdata σ k C)
    (hbaseSize : baseMem.size = 450)
    (hvMask : UInt256.land (⟨255⟩ : UInt256) v = v)
    (hdepth : ee.depth = 1024)
    (hov : R.length + 24 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  obtain ⟨_, _, _, rd5813⟩ := RD.uniswapPermitEcrecoverCallReady h hbaseSize hvMask hov
  obtain ⟨k', C', rd5814₀⟩ :=
    RD.solcStaticcallDepthLimit rd5813 (by uniswap_decode) hdepth
      (by simp only [List.length_cons]; omega)
  have rd5814' : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5814⟩
      (⟨0⟩ :: ⟨610⟩ :: ⟨1⟩ :: ⟨0⟩ :: digest :: s :: r :: v :: deadline ::
        value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s ByteArray.empty)
      (UInt256.ofNat 20) ByteArray.empty σ k' C' :=
    RD.permitRestate rd5814₀ rfl rfl (by decide)
  exact RD.solcCallSuccessGuardMissing (okPc := ⟨5830⟩) rd5814' rfl
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by uniswap_decode) (by uniswap_decode) (by uniswap_decode)
    (by uniswap_decode) (by decide)
    (by simp only [List.length_cons]; omega)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverReturnWordDecoded {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {baseMem o : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5832⟩
      (⟨610⟩ :: ⟨1⟩ :: ⟨0⟩ :: digest :: s :: r :: v :: deadline :: value ::
        spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) o acc k C)
    (hbaseSize : baseMem.size = 450)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32)) :: digest :: s :: r :: v ::
        deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) o acc k' C' := by
  have r1 := uniswapV2Pair_seg_5832_5844 (by rd_stack) h
  simp only [rd_block] at r1
  rw [show memLoad (UInt256.ofNat 64) (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      = ⟨482⟩ from permitRuntimeEcrecoverStaticcallMem_mload64_of_size_ge digest v r s o hbaseSize ho32 hoSize,
    show UInt256.lnot (UInt256.ofNat 31) + ⟨482⟩ = ⟨450⟩ from by decide,
    show memLoad ⟨450⟩ (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o) = _
      from permitRuntimeEcrecoverStaticcallMem_mload450_of_size_ge digest v r s o hbaseSize ho32 hoSize] at r1
  exact ⟨_, _, RD.permitRestate r1 rfl rfl (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverReturnWordDecodedShort {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {baseMem o : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5832⟩
      (⟨610⟩ :: ⟨1⟩ :: ⟨0⟩ :: digest :: s :: r :: v :: deadline :: value ::
        spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) o acc k C)
    (hbaseSize : baseMem.size = 450)
    (hshort : o.size < 32) (hoSize : o.size < UInt256.size)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (UInt256.ofNat (fromByteArrayBigEndian (o.readWithPadding 0 32)) ::
        digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) o acc k' C' := by
  have r1 := uniswapV2Pair_seg_5832_5844 (by rd_stack) h
  simp only [rd_block] at r1
  rw [show memLoad (UInt256.ofNat 64) (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      = ⟨482⟩ from permitRuntimeEcrecoverStaticcallMem_mload64_of_size_lt digest v r s o hbaseSize hshort hoSize,
    show UInt256.lnot (UInt256.ofNat 31) + ⟨482⟩ = ⟨450⟩ from by decide,
    show memLoad ⟨450⟩ (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o) = _
      from permitRuntimeEcrecoverStaticcallMem_mload450_of_size_lt digest v r s o hbaseSize hshort hoSize] at r1
  exact ⟨_, _, RD.permitRestate r1 rfl rfl (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverSignatureGuardOk {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {recovered digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      mem (UInt256.ofNat 20) rdata acc k C)
    (hnz : UInt256.land recovered solcAddrMask ≠ ⟨0⟩)
    (hmatch : UInt256.land recovered solcAddrMask = UInt256.land owner solcAddrMask)
    (hov : R.length + 19 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5965⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      mem (UInt256.ofNat 20) rdata acc k' C' := by
  have hmaskLit : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r1 := uniswapV2Pair_seg_5844_5862_fallthrough (by rd_stack)
    (by rw [hmaskLit]; exact isZero_eq_zero_of_ne hnz) h
  have r2 := uniswapV2Pair_block_5862 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [hmaskLit, u256_land_comm solcAddrMask recovered, u256_land_comm solcAddrMask owner, hmatch,
    u256_eq_refl] at r2
  exact ⟨_, _, uniswapV2Pair_block_5884_taken (by rd_stack) (by decide) r2⟩

theorem RD.uniswapPermitApproveSetup {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {recovered digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5965⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      mem (UInt256.ofNat 20) rdata σ k C)
    (hov : R.length + 19 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7412⟩
      (value :: spender :: owner :: ⟨5976⟩ :: recovered :: digest :: s :: r :: v ::
        deadline :: value :: spender :: owner :: ret :: R)
      mem (UInt256.ofNat 20) rdata σ k' C' := by
  exact ⟨_, _, uniswapV2Pair_block_5965 (by rd_stack) h⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitApproveInnerHash20 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {value spender owner ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7412⟩
      (value :: spender :: owner :: ret :: R) mem (UInt256.ofNat 20) rdata σ k C)
    (hmem : 96 ≤ mem.size)
    (hcanonOwner : owner.toNat < EVM.addressModulus)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7441⟩
      (mapSlot owner ⟨2⟩ :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: owner :: solcAddrMask ::
        value :: spender :: owner :: ret :: R)
      (twoWordHashMem owner ⟨2⟩ mem)
      (UInt256.ofNat 20) rdata σ k' C' := by
  have hmaskLit : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have hmask : UInt256.land owner solcAddrMask = owner := solcAddrMask_clean hcanonOwner
  have hslot : keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) (twoWordHashMem owner ⟨2⟩ mem) =
      mapSlot owner ⟨2⟩ :=
    twoWordHashMem_mapSlot_of_ge64 owner ⟨2⟩ (by omega)
  have r := uniswapV2Pair_seg_7412_7441 (by rd_stack) h
  simp only [rd_block] at r
  rw [hmaskLit, hmask] at r
  erw [hslot] at r
  exact ⟨_, _, RD.permitRestate r rfl rfl (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitApproveStore20 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {value spender owner ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7441⟩
      (mapSlot owner ⟨2⟩ :: ⟨64⟩ :: ⟨32⟩ :: ⟨0⟩ :: owner :: solcAddrMask ::
        value :: spender :: owner :: ret :: R)
      mem (UInt256.ofNat 20) rdata σ k C)
    (hmem : 96 ≤ mem.size)
    (hperm : ee.perm = true)
    (hcanonSpender : spender.toNat < EVM.addressModulus)
    (hov : R.length + 13 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7457⟩
      (⟨32⟩ :: ⟨64⟩ :: owner :: spender :: value :: spender :: owner :: ret :: R)
      (twoWordHashMem spender (mapSlot owner ⟨2⟩) mem)
      (UInt256.ofNat 20) rdata
      (sstoreAccountMap ee.codeOwner σ (mapSlot spender (mapSlot owner ⟨2⟩)) value)
      k' C' := by
  have hmask : UInt256.land spender solcAddrMask = spender :=
    solcAddrMask_clean hcanonSpender
  have hslot :
      keccakWord ⟨0⟩ ⟨64⟩ (twoWordHashMem spender (mapSlot owner ⟨2⟩) mem) =
        mapSlot spender (mapSlot owner ⟨2⟩) :=
    twoWordHashMem_mapSlot_of_ge64 spender (mapSlot owner ⟨2⟩) (by omega)
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_7441_7457 (by rd_stack) hperm h
  simp only [rd_block] at r
  rw [hmask] at r
  erw [hslot] at r
  exact ⟨_, _, RD.permitRestate r rfl rfl (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitApproveEmitAndJump20 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {value spender owner ret : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨7457⟩
      (⟨32⟩ :: ⟨64⟩ :: owner :: spender :: value :: spender :: owner :: ret :: R)
      mem (UInt256.ofNat 20) rdata acc k C)
    (hmem : 514 ≤ mem.size)
    (hfree : mem.readWithPadding 64 32 = UInt256.toByteArray (⟨482⟩ : UInt256))
    (hperm : ee.perm = true)
    (hret : (D_J UniswapV2Pair.uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 11 ≤ 1024) :
    ∃ k' C', RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ret R
      ((UInt256.toByteArray value).write 0 mem 482 32)
      (UInt256.ofNat 20) rdata acc k' C' := by
  have hmload :
      (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32)))
        = ⟨482⟩ := by
    rw [if_neg]
    · rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, hfree]
      rw [fromByteArrayBigEndian_toByteArray]
      exact u256_ofNat_toNat (⟨482⟩ : UInt256)
    · rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      omega
  have hlogRead64 :
      ((UInt256.toByteArray value).write 0 mem 482 32).readWithPadding 64 32 =
        UInt256.toByteArray (⟨482⟩ : UInt256) := by
    rw [write32_read_below _ _ 482 64 (by rw [toByteArray_size])
      (by omega) (by omega)]
    exact hfree
  have hlogMload :
      (if (⟨64⟩ : UInt256).toNat ≥
            ((UInt256.toByteArray value).write 0 mem 482 32).size then ⟨0⟩
       else UInt256.ofNat
        (fromByteArrayBigEndian
          (((UInt256.toByteArray value).write 0 mem 482 32).readWithPadding
            (⟨64⟩ : UInt256).toNat 32)))
        = ⟨482⟩ := by
    rw [if_neg]
    · rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, hlogRead64]
      rw [fromByteArrayBigEndian_toByteArray]
      exact u256_ofNat_toNat (⟨482⟩ : UInt256)
    · have hsize :
          ((UInt256.toByteArray value).write 0 mem 482 32).size = mem.size := by
        exact toByteArray_write32_size_of_le mem value 482 mem.size mem.size rfl
          (by omega) (by omega)
      rw [hsize]
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      omega
  have r := uniswapV2Pair_seg_7457_7510 (by rd_stack) hperm hret h
  simp only [rd_block] at r
  rw [show memLoad ⟨64⟩ mem = ⟨482⟩ from hmload,
    show memLoad ⟨64⟩ ((UInt256.toByteArray value).write 0 mem (⟨482⟩ : UInt256).toNat 32) = ⟨482⟩
      from hlogMload] at r
  exact ⟨_, _, RD.permitRestate r rfl rfl (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitApproveAndReturn20 {g : Sat256} {s0 : State} {ee : ExecutionEnv}
    {k C : ℕ} {recovered digest s r v deadline value spender owner : UInt256}
    {R : List UInt256} {mem rdata : ByteArray}
    {σ : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5965⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ⟨570⟩ :: R)
      mem (UInt256.ofNat 20) rdata σ k C)
    (hmem : 514 ≤ mem.size)
    (hfree : mem.readWithPadding 64 32 = UInt256.toByteArray (⟨482⟩ : UInt256))
    (hperm : ee.perm = true)
    (hcanonOwner : owner.toNat < EVM.addressModulus)
    (hcanonSpender : spender.toNat < EVM.addressModulus)
    (hov : R.length + 23 ≤ 1024) :
    RDret fork UniswapV2Pair.uniswapV2PairBytecode g s0
      (sstoreAccountMap ee.codeOwner σ (mapSlot spender (mapSlot owner ⟨2⟩)) value)
      ByteArray.empty := by
  obtain ⟨_, _, rd7412⟩ := RD.uniswapPermitApproveSetup
    (recovered := recovered) (digest := digest) (s := s) (r := r) (v := v)
    (deadline := deadline) (value := value) (spender := spender) (owner := owner)
    (ret := ⟨570⟩) (R := R) h (by omega)
  let Rtail := recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner ::
    (⟨570⟩ : UInt256) :: R
  obtain ⟨_, _, rd7441⟩ := RD.uniswapPermitApproveInnerHash20
    (value := value) (spender := spender) (owner := owner) (ret := ⟨5976⟩)
    (R := Rtail) rd7412 (by omega) hcanonOwner
    (by simp only [Rtail, List.length_cons]; omega)
  have hinnerSize :
      96 ≤ (twoWordHashMem owner (⟨2⟩ : UInt256) mem).size := by
    rw [twoWordHashMem_size_of_ge64 owner ⟨2⟩ (by omega)]
    omega
  have hinnerFree :
      (twoWordHashMem owner (⟨2⟩ : UInt256) mem).readWithPadding 64 32 =
        UInt256.toByteArray (⟨482⟩ : UInt256) := by
    rw [twoWordHashMem_read64_preserved_of_ge96 owner ⟨2⟩ (by omega)]
    exact hfree
  obtain ⟨_, _, rd7457⟩ := RD.uniswapPermitApproveStore20
    (value := value) (spender := spender) (owner := owner) (ret := ⟨5976⟩)
    (R := Rtail) rd7441 hinnerSize hperm hcanonSpender
    (by simp only [Rtail, List.length_cons]; omega)
  have hstoreSize :
      514 ≤ (twoWordHashMem spender (mapSlot owner ⟨2⟩)
        (twoWordHashMem owner (⟨2⟩ : UInt256) mem)).size := by
    rw [twoWordHashMem_size_of_ge64 spender (mapSlot owner ⟨2⟩) (by omega)]
    rw [twoWordHashMem_size_of_ge64 owner ⟨2⟩ (by omega)]
    exact hmem
  have hstoreFree :
      (twoWordHashMem spender (mapSlot owner ⟨2⟩)
          (twoWordHashMem owner (⟨2⟩ : UInt256) mem)).readWithPadding 64 32 =
        UInt256.toByteArray (⟨482⟩ : UInt256) := by
    rw [twoWordHashMem_read64_preserved_of_ge96 spender (mapSlot owner ⟨2⟩) (by omega)]
    exact hinnerFree
  obtain ⟨_, _, rd5976⟩ := RD.uniswapPermitApproveEmitAndJump20
    (value := value) (spender := spender) (owner := owner) (ret := ⟨5976⟩)
    (R := recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner ::
      (⟨570⟩ : UInt256) :: R)
    (by simpa [Rtail] using rd7457) hstoreSize hstoreFree hperm (by jump_dest)
    (by simp only [List.length_cons]; omega)
  exact uniswapV2Pair_block_570 (by rd_stack)
    (uniswapV2Pair_block_5976 (by rd_stack) (by jump_dest) rd5976)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitInvalidSignatureReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {baseMem o rdata : ByteArray}
    {digest v r s : UInt256} {stk : List UInt256}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5889⟩ stk
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) rdata acc k C)
    (hbaseSize : baseMem.size = 450)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hov : stk.length + 9 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact uniswapV2Pair_block_5889 (by rd_stack) h

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitInvalidSignatureRevertsShort {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {baseMem o rdata : ByteArray}
    {digest v r s : UInt256} {stk : List UInt256}
    {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5889⟩ stk
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) rdata acc k C)
    (hbaseSize : baseMem.size = 450)
    (hshort : o.size < 32) (hoSize : o.size < UInt256.size)
    (hov : stk.length + 9 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  exact uniswapV2Pair_block_5889 (by rd_stack) h

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverSignatureGuardZeroReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {baseMem o rdata : ByteArray}
    {recovered digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) rdata acc k C)
    (hzero : UInt256.land recovered solcAddrMask = ⟨0⟩)
    (hbaseSize : baseMem.size = 450)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hov : R.length + 19 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hmaskLit : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r1 := uniswapV2Pair_seg_5844_5862_taken (by rd_stack) (by rw [hmaskLit, hzero]; decide) h
  simp only [rd_block] at r1
  rw [hmaskLit, hzero] at r1
  exact uniswapV2Pair_block_5889 (by rd_stack)
    (uniswapV2Pair_block_5884_fallthrough (by rd_stack) (by decide) r1)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverSignatureGuardMismatchReverts {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {baseMem o rdata : ByteArray}
    {recovered digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) rdata acc k C)
    (hnz : UInt256.land recovered solcAddrMask ≠ ⟨0⟩)
    (hmismatch : UInt256.land recovered solcAddrMask ≠ UInt256.land owner solcAddrMask)
    (hbaseSize : baseMem.size = 450)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (hov : R.length + 19 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hmaskLit : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r1 := uniswapV2Pair_seg_5844_5862_fallthrough (by rd_stack)
    (by rw [hmaskLit]; exact isZero_eq_zero_of_ne hnz) h
  have r2 := uniswapV2Pair_block_5862 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [hmaskLit, u256_land_comm solcAddrMask recovered, u256_land_comm solcAddrMask owner,
    u256_eq_of_ne hmismatch] at r2
  exact uniswapV2Pair_block_5889 (by rd_stack)
    (uniswapV2Pair_block_5884_fallthrough (by rd_stack) (by decide) r2)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverSignatureGuardZeroRevertsShort {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {baseMem o rdata : ByteArray}
    {recovered digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) rdata acc k C)
    (hzero : UInt256.land recovered solcAddrMask = ⟨0⟩)
    (hbaseSize : baseMem.size = 450)
    (hshort : o.size < 32) (hoSize : o.size < UInt256.size)
    (hov : R.length + 19 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hmaskLit : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r1 := uniswapV2Pair_seg_5844_5862_taken (by rd_stack) (by rw [hmaskLit, hzero]; decide) h
  simp only [rd_block] at r1
  rw [hmaskLit, hzero] at r1
  exact uniswapV2Pair_block_5889 (by rd_stack)
    (uniswapV2Pair_block_5884_fallthrough (by rd_stack) (by decide) r1)

set_option maxHeartbeats 1000000 in
theorem RD.uniswapPermitEcrecoverSignatureGuardMismatchRevertsShort {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {baseMem o rdata : ByteArray}
    {recovered digest s r v deadline value spender owner ret : UInt256}
    {R : List UInt256} {acc : AccountMap}
    (h : RD fork UniswapV2Pair.uniswapV2PairBytecode ee g s0 ⟨5844⟩
      (recovered :: digest :: s :: r :: v :: deadline :: value :: spender :: owner :: ret :: R)
      (permitRuntimeEcrecoverStaticcallMem baseMem digest v r s o)
      (UInt256.ofNat 20) rdata acc k C)
    (hnz : UInt256.land recovered solcAddrMask ≠ ⟨0⟩)
    (hmismatch : UInt256.land recovered solcAddrMask ≠ UInt256.land owner solcAddrMask)
    (hbaseSize : baseMem.size = 450)
    (hshort : o.size < 32) (hoSize : o.size < UInt256.size)
    (hov : R.length + 19 ≤ 1024) :
    RDrev fork UniswapV2Pair.uniswapV2PairBytecode g s0 := by
  have hmaskLit : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  have r1 := uniswapV2Pair_seg_5844_5862_fallthrough (by rd_stack)
    (by rw [hmaskLit]; exact isZero_eq_zero_of_ne hnz) h
  have r2 := uniswapV2Pair_block_5862 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [hmaskLit, u256_land_comm solcAddrMask recovered, u256_land_comm solcAddrMask owner,
    u256_eq_of_ne hmismatch] at r2
  exact uniswapV2Pair_block_5889 (by rd_stack)
    (uniswapV2Pair_block_5884_fallthrough (by rd_stack) (by decide) r2)

end UniswapV2Pair
