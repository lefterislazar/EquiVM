import Examples.UniswapV2Pair.MintSourceCases
import Examples.UniswapV2Pair.RuntimeSegments

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair
open uniswapV2PairBlocks

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice from loaded reserves to the first
`token0.balanceOf(address(this))` code-existence guard. -/
theorem uniswapMintRuntimeFirstBalanceOfExtcodesize
    {σ A I} {g : UInt256} {toWord sel : UInt256}
    (hlockEntered : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3368⟩
      [⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3448⟩
      [UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨0⟩,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  obtain ⟨_, _, rd3368⟩ := hlockEntered
  have rd2852 := uniswapV2Pair_seg_3368_3376 (by rd_stack) rd3368
  simp only [rd_block] at rd2852
  obtain ⟨_, _, rd3376⟩ :=
    RD.uniswapGetReservesRoutine (ret := ⟨3376⟩)
      (R := [⟨0⟩, ⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel])
      rd2852 (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_3376_3448 (by rd_stack) rd3376
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ from solcFreePtrMem_mload64] at r
  rw [show ((UInt256.ofNat I.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        solcFreePtrMem (⟨128⟩ : UInt256).toNat 32)
      ((⟨128⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val) from rfl,
    show memLoad (UInt256.ofNat 64) (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) =
      ⟨128⟩ from balanceOfThisCalldataMem_mload64 _] at r
  rw [hmask, u256_land_comm _ solcAddrMask] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice through the first `balanceOf` code-existence
guard when `token0` has deployed code, stopping immediately before `GAS; STATICCALL`. -/
theorem uniswapMintRuntimeFirstBalanceOfStaticcallReady
    {σ A I} {g : UInt256} {toWord sel : UInt256}
    (hlockEntered : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3368⟩
      [⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3462⟩
      [UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨0⟩,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  obtain ⟨_, _, rd3448⟩ :=
    uniswapMintRuntimeFirstBalanceOfExtcodesize (g := g) hlockEntered
  obtain ⟨_, _, rd3462⟩ :=
    RD.solcExtcodesizeGuardOk (okPc := ⟨3460⟩) rd3448
      (by simpa [σLock, token0Word, token0Clean] using htoken0Code)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by jump_dest)
      (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, by simpa [σLock, token0Word, token0Clean] using! rd3462⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice through `GAS`, stopping at the first
`token0.balanceOf(address(this))` `STATICCALL`. -/
theorem uniswapMintRuntimeFirstBalanceOfStaticcallEntry
    {σ A I} {g : UInt256} {toWord sel : UInt256}
    (hlockEntered : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3368⟩
      [⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ gasWord k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3463⟩
      [gasWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        ⟨0⟩,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  obtain ⟨_, _, rd3448⟩ :=
    uniswapMintRuntimeFirstBalanceOfExtcodesize (g := g) hlockEntered
  obtain ⟨gasWord, _, _, rd3463⟩ :=
    RD.solcExtcodesizeGuardOkGas (okPc := ⟨3460⟩) rd3448
      (by simpa [σLock, token0Word, token0Clean] using htoken0Code)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by jump_dest)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨gasWord, _, _, by simpa [σLock, token0Word, token0Clean] using! rd3463⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice through the first opaque
`token0.balanceOf(address(this))` `STATICCALL`, exposing the shared `Θ` result. -/
theorem uniswapMintRuntimeFirstBalanceOfStaticcallMade
    {σ A I} {g : UInt256} {toWord sel : UInt256}
    (hdepth : I.depth.val < 1024)
    (hlockEntered : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3368⟩
      [⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨3464⟩
          [(if z then (⟨1⟩ : UInt256) else ⟨0⟩), ⟨164⟩, balanceOfSelectorWord,
            UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
            ⟨0⟩,
            reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
            reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
            ⟨0⟩, toWord, ⟨861⟩, sel]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k C
      ∧ o.size < UInt256.size := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  obtain ⟨_, _, _, rd3463⟩ :=
    uniswapMintRuntimeFirstBalanceOfStaticcallEntry
      (g := g) hlockEntered htoken0Code
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd3464, hoSize⟩ :=
    RD.solcStaticcall rd3463 (by mint_nd) hdepth
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨σ', z, o, A_in, callGas, k', C',
    by simpa [σLock, token0Word, token0Clean, initState] using! hΘ,
    by
      simpa [σLock, token0Word, token0Clean, balanceOfThisStaticcallMem,
        balanceOfThisStaticcallActiveWords] using! rd3464,
    hoSize⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` branches after the first `balanceOf` call. -/
theorem uniswapMintRuntimeFirstBalanceOfResultBranches
    {σ A I} {g : UInt256} {toWord sel : UInt256}
    (hdepth : I.depth.val < 1024)
    (hlockEntered : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3368⟩
      [⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0Code :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) ≠
        ⟨0⟩) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask
              (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)))
          (toExecute fork (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask
                (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I))))
          callGas ⟨0⟩ ⟨0⟩
          ((balanceOfThisCalldataMem (UInt256.ofNat I.codeOwner.val)).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ (z = false →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ (z = true → o.size < 32 →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ (z = true → 32 ≤ o.size →
        ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨3505⟩
          [UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32)),
            ⟨0⟩,
            reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
            reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
            ⟨0⟩, toWord, ⟨861⟩, sel]
          (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
          balanceOfThisStaticcallActiveWords o σ' k' C')
      ∧ o.size < UInt256.size := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  obtain ⟨σ', z, o, A_in, callGas, k, C, hΘ, rd3464, hoSize⟩ :=
    uniswapMintRuntimeFirstBalanceOfStaticcallMade
      (g := g) hdepth hlockEntered htoken0Code
  refine ⟨σ', z, o, A_in, callGas, hΘ, ?_, ?_, ?_, hoSize⟩
  · intro hz
    have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) = ⟨0⟩ := by
      simp [hz]
    exact RD.solcCallSuccessGuardMissing (okPc := ⟨3480⟩) rd3464 hstatus
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) hoSize
      (by simp only [List.length_cons, List.length_nil]; omega)
  · intro hz hshort
    have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz]
      decide
    obtain ⟨_, _, rd3482⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨3480⟩) rd3464 hstatus
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by jump_dest) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons, List.length_nil]; omega)
    exact RD.uniswapBalanceOfReturnWordDecodeShortReverts
      (pc := ⟨3482⟩) (okPc := ⟨3502⟩) (self := UInt256.ofNat I.codeOwner.val)
      rd3482 hshort hoSize
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  · intro hz ho32
    have hstatus : (if z then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz]
      decide
    obtain ⟨_, _, rd3482⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨3480⟩) rd3464 hstatus
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by jump_dest) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨k', C', rd3505⟩ :=
      RD.uniswapBalanceOfReturnWordDecodeOk
        (pc := ⟨3482⟩) (okPc := ⟨3502⟩) (self := UInt256.ofNat I.codeOwner.val)
        rd3482 ho32 hoSize
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by jump_dest) (by mint_nd) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons, List.length_nil]; omega)
    exact ⟨k', C', by simpa [σLock, token0Word, token0Clean] using! rd3505⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` reverts when `token0.balanceOf(address(this))` targets an
account without deployed code. -/
theorem uniswapMintRuntimeFirstBalanceOfMissingCodeReverts
    {σ A I} {g : UInt256} {toWord sel : UInt256}
    (hlockEntered : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3368⟩
      [⟨0⟩, ⟨0⟩, toWord, ⟨861⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (htoken0NoCode :
      extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
        (UInt256.land solcAddrMask
          (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) =
        ⟨0⟩) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let token0Word := solcSlotWordAt ⟨6⟩ σLock I
  let token0Clean := UInt256.land solcAddrMask token0Word
  obtain ⟨_, _, rd3448⟩ :=
    uniswapMintRuntimeFirstBalanceOfExtcodesize (g := g) hlockEntered
  exact RD.solcExtcodesizeGuardMissing (okPc := ⟨3460⟩) rd3448
    (by simpa [σLock, token0Word, token0Clean] using htoken0NoCode)
    (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
    (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
    (by mint_nd)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` first `balanceOf` slice for the call-depth limit.

At depth 1024 the `STATICCALL` is not made, pushes status `0`, and the high-level
call-success guard reverts. -/
theorem uniswapMintRuntimeFirstBalanceOfStaticcallDepthReverts
    {σ A I} {g : UInt256} {k C : ℕ}
    {gasArg target inOffset inSize outOffset outSize : UInt256}
    {t : List UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (rd3463 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3463⟩
      (gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: t)
      mem aw rdata (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C)
    (hdepth : I.depth = 1024)
    (hovStatic : t.length + 1 ≤ 1024)
    (hovGuard : t.length + 5 ≤ 1024) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  obtain ⟨_, _, rd3464⟩ :=
    RD.solcStaticcallDepthLimit rd3463 (by mint_nd) hdepth hovStatic
  have rdRev :=
    RD.solcCallSuccessGuardMissing (okPc := ⟨3480⟩) rd3464 rfl
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by decide)
      hovGuard
  simpa using rdRev

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice from the first decoded `balanceOf` return word to the
second `token1.balanceOf(address(this))` code-existence guard. -/
theorem uniswapMintRuntimeSecondBalanceOfExtcodesizeFromFirst
    {σ A I} {g : UInt256}
    {σ' : AccountMap}
    {o : ByteArray} {k C : ℕ} {balance0 toWord sel : UInt256}
    (rd3505 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3505⟩
      [balance0, ⟨0⟩,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
      balanceOfThisStaticcallActiveWords o σ' k C)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3573⟩
      [UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        ⟨0⟩, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o)
      balanceOfThisStaticcallActiveWords o σ' k' C' := by
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask := by decide
  obtain ⟨_, _, r⟩ := uniswapV2Pair_seg_3505_3573 (by rd_stack) rd3505
  simp only [rd_block] at r
  rw [show memLoad (UInt256.ofNat 64) (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o)
      = ⟨128⟩ from balanceOfThisStaticcallMem_mload64_of_size_ge _ o ho32 hoSize] at r
  rw [show ((UInt256.ofNat I.codeOwner.val).toByteArray.write 0
      ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0
        (balanceOfThisStaticcallMem (UInt256.ofNat I.codeOwner.val) o) (⟨128⟩ : UInt256).toNat 32)
      ((⟨128⟩ : UInt256) + UInt256.ofNat 4).toNat 32) =
        balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o from rfl,
    show memLoad (UInt256.ofNat 64) (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o)
      = ⟨128⟩ from balanceOfThisRebuiltCalldataMem_mload64_of_size_ge _ o ho32 hoSize] at r
  rw [hmask, u256_land_comm _ solcAddrMask] at r
  exact ⟨_, _, r⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` branches after the second `balanceOf` call. -/
theorem uniswapMintRuntimeSecondBalanceOfResultBranchesFromExtcodesize
    {σ A I} {g : UInt256}
    {σ' : AccountMap}
    {o : ByteArray} {k C : ℕ} {balance0 toWord sel : UInt256}
    (rd3573 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3573⟩
      [UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        ⟨0⟩, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o)
      balanceOfThisStaticcallActiveWords o σ' k C)
    (hdepth : I.depth.val < 1024)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (htoken1Code :
      extCodeSizeWord σ'
        (UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I)) ≠ ⟨0⟩) :
    ∃ (σ'' : AccountMap)
      (z1 : Bool) (o1 : ByteArray) (A_in1 : Substate) (callGas1 : UInt256),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ'', g'', A', z1, o1) = Ethereum.EVM.Θ fork σ' A_in1
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner.val))
          (AccountAddress.ofUInt256
            (UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I)))
          (toExecute fork σ'
            (AccountAddress.ofUInt256
              (UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I))))
          callGas1 ⟨0⟩ ⟨0⟩
          ((balanceOfThisRebuiltCalldataMem
            (UInt256.ofNat I.codeOwner.val) o).readWithPadding 128 36)
          (I.depth + 1) I.block I.tx false)
      ∧ (z1 = false →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ (z1 = true → o1.size < 32 →
        RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I))
      ∧ (z1 = true → 32 ≤ o1.size →
        ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ (Sat256.ofUInt256 g) A I) ⟨3630⟩
          [UInt256.ofNat (fromByteArrayBigEndian (o1.extract 0 32)),
            ⟨0⟩, balance0,
            reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
            reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
            ⟨0⟩, toWord, ⟨861⟩, sel]
          (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
          balanceOfThisStaticcallActiveWords o1 σ'' k' C')
      ∧ o1.size < UInt256.size := by
  obtain ⟨gasWord, _, _, rd3588⟩ :=
    RD.solcExtcodesizeGuardOkGas (okPc := ⟨3585⟩) rd3573 htoken1Code
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by jump_dest)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ'', z1, o1, A_in1, callGas1, k', C', hΘ1, rd3589, ho1Size⟩ :=
    RD.solcStaticcall rd3588 (by mint_nd) hdepth
      (by simp only [List.length_cons, List.length_nil]; omega)
  refine ⟨σ'', z1, o1, A_in1, callGas1, ?_, ?_, ?_, ?_, ho1Size⟩
  · simpa [balanceOfThisRebuiltStaticcallMem, initState] using! hΘ1
  · intro hz1
    have hstatus : (if z1 then (⟨1⟩ : UInt256) else ⟨0⟩) = ⟨0⟩ := by
      simp [hz1]
    exact RD.solcCallSuccessGuardMissing (okPc := ⟨3605⟩) rd3589 hstatus
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) ho1Size
      (by simp only [List.length_cons, List.length_nil]; omega)
  · intro hz1 hshort
    have hstatus : (if z1 then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz1]
      decide
    obtain ⟨_, _, rd3607⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨3605⟩) rd3589 hstatus
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by jump_dest) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons, List.length_nil]; omega)
    exact RD.uniswapRebuiltBalanceOfReturnWordDecodeShortReverts
      (pc := ⟨3607⟩) (okPc := ⟨3627⟩) (self := UInt256.ofNat I.codeOwner.val)
      rd3607 ho32 hoSize hshort ho1Size
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
      (by mint_nd) (by mint_nd) (by mint_nd)
      (by simp only [List.length_cons, List.length_nil]; omega)
  · intro hz1 ho132
    have hstatus : (if z1 then (⟨1⟩ : UInt256) else ⟨0⟩) ≠ ⟨0⟩ := by
      rw [hz1]
      decide
    obtain ⟨_, _, rd3607⟩ :=
      RD.solcCallSuccessGuardOk (okPc := ⟨3605⟩) rd3589 hstatus
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by jump_dest) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons, List.length_nil]; omega)
    obtain ⟨k'', C'', rd3630⟩ :=
      RD.uniswapRebuiltBalanceOfReturnWordDecodeOk
        (pc := ⟨3607⟩) (okPc := ⟨3627⟩) (self := UInt256.ofNat I.codeOwner.val)
        rd3607 ho32 hoSize ho132 ho1Size
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
        (by jump_dest) (by mint_nd) (by mint_nd) (by mint_nd)
        (by simp only [List.length_cons, List.length_nil]; omega)
    exact ⟨k'', C'', rd3630⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` reverts when `token1.balanceOf(address(this))` targets an
account without deployed code. -/
theorem uniswapMintRuntimeSecondBalanceOfMissingCodeFromExtcodesize
    {σ A I} {g : UInt256}
    {σ' : AccountMap}
    {o : ByteArray} {k C : ℕ} {balance0 toWord sel : UInt256}
    (rd3573 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3573⟩
      [UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        ⟨128⟩, ⟨36⟩, ⟨128⟩, ⟨32⟩, ⟨164⟩, balanceOfSelectorWord,
        UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I),
        ⟨0⟩, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltCalldataMem (UInt256.ofNat I.codeOwner.val) o)
      balanceOfThisStaticcallActiveWords o σ' k C)
    (htoken1NoCode :
      extCodeSizeWord σ'
        (UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I)) = ⟨0⟩) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  exact RD.solcExtcodesizeGuardMissing (okPc := ⟨3585⟩) rd3573 htoken1NoCode
    (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
    (by mint_nd) (by mint_nd) (by mint_nd) (by mint_nd)
    (by mint_nd)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice through the first checked subtraction,
`amount0 = balance0 - _reserve0`, on the non-underflow path. -/
theorem uniswapMintRuntimeAmount0SubSuccessFromBalances
    {σ A I} {g : UInt256}
    {σ'' : AccountMap}
    {o o1 : ByteArray} {k C : ℕ} {balance0 balance1 toWord sel : UInt256}
    (rd3630 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3630⟩
      [balance1, ⟨0⟩, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k C)
    (hle0 :
      (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat ≤
        balance0.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3661⟩
      [UInt256.sub balance0
          (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k' C' := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let reserve0 := reserve0Word σLock I
  have hclean0 : UInt256.land reserve0 reserve112Mask = reserve0 := by
    exact reserve112Mask_clean_of_lt reserve0 (by
      simpa [reserve0, reserve0Word] using reserve112Word_lt (getReservesSlotWord σLock I))
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have rd6879 := uniswapV2Pair_seg_3630_3658 (by rd_stack) (by rw [h6879]; jump_dest) rd3630
  simp only [rd_block] at rd6879
  rw [h6879, hmask, hclean0] at rd6879
  obtain ⟨_, _, rd3658⟩ :=
    RD.uniswapSafeMathSubSuccess rd6879 hle0 (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_seg_3658_3661 (by rd_stack) rd3658⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice through the second checked subtraction,
`amount1 = balance1 - _reserve1`, on the non-underflow path. -/
theorem uniswapMintRuntimeAmount1SubSuccessFromAmount0
    {σ A I} {g : UInt256}
    {σ'' : AccountMap}
    {o o1 : ByteArray} {k C : ℕ} {amount0 balance0 balance1 toWord sel : UInt256}
    (rd3661 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3661⟩
      [amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k C)
    (hle1 :
      (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat ≤
        balance1.toNat) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3690⟩
      [UInt256.sub balance1
          (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I),
        amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k' C' := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let reserve1 := reserve1Word σLock I
  have hclean1 : UInt256.land reserve1 reserve112Mask = reserve1 := by
    exact reserve112Mask_clean_of_lt reserve1 (by
      simpa [reserve1, reserve1Word] using
        reserve112Word_lt (UInt256.div (getReservesSlotWord σLock I) reserve112Shift))
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have rd6879 := uniswapV2Pair_seg_3661_3687 (by rd_stack) (by rw [h6879]; jump_dest) rd3661
  simp only [rd_block] at rd6879
  rw [h6879, hmask, hclean1] at rd6879
  obtain ⟨_, _, rd3687⟩ :=
    RD.uniswapSafeMathSubSuccess rd6879 hle1 (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, uniswapV2Pair_seg_3687_3690 (by rd_stack) rd3687⟩

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` reverts when `amount0 = balance0 - _reserve0` underflows. -/
theorem uniswapMintRuntimeAmount0SubUnderflowFromBalances
    {σ A I} {g : UInt256}
    {σ'' : AccountMap}
    {o o1 : ByteArray} {k C : ℕ} {balance0 balance1 toWord sel : UInt256}
    (rd3630 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3630⟩
      [balance1, ⟨0⟩, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k C)
    (hlt0 :
      balance0.toNat <
        (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (ho132 : 32 ≤ o1.size) (ho1Size : o1.size < UInt256.size) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let reserve0 := reserve0Word σLock I
  have hclean0 : UInt256.land reserve0 reserve112Mask = reserve0 := by
    exact reserve112Mask_clean_of_lt reserve0 (by
      simpa [reserve0, reserve0Word] using reserve112Word_lt (getReservesSlotWord σLock I))
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have rd6879 := uniswapV2Pair_seg_3630_3658 (by rd_stack) (by rw [h6879]; jump_dest) rd3630
  simp only [rd_block] at rd6879
  rw [h6879, hmask, hclean0] at rd6879
  have hmem :
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1).size =
        164 :=
    balanceOfThisRebuiltStaticcallMem_size_of_size_ge
      (UInt256.ofNat I.codeOwner.val) o o1 ho32 hoSize ho132 ho1Size
  have hread64 :
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1).readWithPadding
          64 32 =
        UInt256.toByteArray ⟨128⟩ :=
    balanceOfThisRebuiltStaticcallMem_read64_of_size_ge
      (UInt256.ofNat I.codeOwner.val) o o1 ho32 hoSize ho132 ho1Size
  exact RD.uniswapSafeMathSubUnderflow_aw6_size164_shared rd6879 hlt0 hmem hread64
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` reverts when `amount1 = balance1 - _reserve1` underflows. -/
theorem uniswapMintRuntimeAmount1SubUnderflowFromAmount0
    {σ A I} {g : UInt256}
    {σ'' : AccountMap}
    {o o1 : ByteArray} {k C : ℕ} {amount0 balance0 balance1 toWord sel : UInt256}
    (rd3661 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3661⟩
      [amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k C)
    (hlt1 :
      balance1.toNat <
        (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat)
    (ho32 : 32 ≤ o.size) (hoSize : o.size < UInt256.size)
    (ho132 : 32 ≤ o1.size) (ho1Size : o1.size < UInt256.size) :
    RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) := by
  let σLock := sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩
  let reserve1 := reserve1Word σLock I
  have hclean1 : UInt256.land reserve1 reserve112Mask = reserve1 := by
    exact reserve112Mask_clean_of_lt reserve1 (by
      simpa [reserve1, reserve1Word] using
        reserve112Word_lt (UInt256.div (getReservesSlotWord σLock I) reserve112Shift))
  have hmask : UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 112))
      (UInt256.ofNat 1) = reserve112Mask := by decide
  have h6879 : UInt256.land (UInt256.ofNat 6879) (UInt256.ofNat 4294967295) = ⟨6879⟩ := by
    decide
  have rd6879 := uniswapV2Pair_seg_3661_3687 (by rd_stack) (by rw [h6879]; jump_dest) rd3661
  simp only [rd_block] at rd6879
  rw [h6879, hmask, hclean1] at rd6879
  have hmem :
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1).size =
        164 :=
    balanceOfThisRebuiltStaticcallMem_size_of_size_ge
      (UInt256.ofNat I.codeOwner.val) o o1 ho32 hoSize ho132 ho1Size
  have hread64 :
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1).readWithPadding
          64 32 =
        UInt256.toByteArray ⟨128⟩ :=
    balanceOfThisRebuiltStaticcallMem_read64_of_size_ge
      (UInt256.ofNat I.codeOwner.val) o o1 ho32 hoSize ho132 ho1Size
  exact RD.uniswapSafeMathSubUnderflow_aw6_size164_shared rd6879 hlt1 hmem hread64
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
/-- Runtime-only `mint(address)` slice from the two decoded amounts to the internal
`_mintFee` routine entry. -/
theorem uniswapMintRuntimeMintFeeEntryFromAmounts
    {σ A I} {g : UInt256}
    {σ'' : AccountMap}
    {o o1 : ByteArray} {k C : ℕ} {amount0 amount1 balance0 balance1 toWord sel : UInt256}
    (rd3690 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨3690⟩
      [amount1, amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k C) :
    ∃ k' C', RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨7696⟩
      [reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨3701⟩, ⟨0⟩, amount1, amount0, balance1, balance0,
        reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I,
        ⟨0⟩, toWord, ⟨861⟩, sel]
      (balanceOfThisRebuiltStaticcallMem (UInt256.ofNat I.codeOwner.val) o o1)
      balanceOfThisStaticcallActiveWords o1 σ'' k' C' := by
  exact ⟨_, _, uniswapV2Pair_seg_3690_3701 (by rd_stack) rd3690⟩


end UniswapV2Pair
