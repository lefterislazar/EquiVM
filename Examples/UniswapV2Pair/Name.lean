import Examples.UniswapV2Pair.StringReturn
import Examples.UniswapV2Pair.RuntimeBlocks_005
import Examples.UniswapV2Pair.RuntimeBlocks_006
import Examples.UniswapV2Pair.RuntimeBlocks_013
import Reasoning.VyperDispatch
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `name()` dynamic string getter -/

/-- ABI encoding of the `name()` return value: offset, length, padded string. -/
def nameReturnBytes : ByteArray :=
  UInt256.toByteArray ⟨32⟩ ++ UInt256.toByteArray ⟨10⟩ ++ (nameBytes ++ ByteArray.zeroes 22)

theorem nameReturnEncoding :
    encodeReturnValue? .string (.bytes nameBytes) = some nameReturnBytes := by
  simp only [encodeReturnValue?, encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
    encodeABIValue?, abiTupleHeadSize?, isDynamicABIType]
  decide +kernel

/-- The Stele `name()` body returns `"Uniswap V2"` as a dynamic string value. -/
theorem uniswapNameBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals nameTransition.body
      (.returned { contract := contract, locals := locals } evm (some [(.bytes nameBytes)])) := by
  simpa [nameTransition] using uniswapBytesLiteralBodyReturns evm locals nameBytes h

/-! ## Memory of the string getters

The string getters (`name()`, `symbol()`) build the string object and its ABI encoding with
32-byte writes at literal offsets.  `uniswap_str_simp at r` normalises the literal arithmetic,
the word reads and the return data of a generated block summary over such memories. -/

theorem strLit_add (a b : Nat) (h : a + b < UInt256.size) :
    UInt256.ofNat a + UInt256.ofNat b = UInt256.ofNat (a + b) := by
  apply u256_inj
  rw [uadd_toNat, ulit_toNat' a (by omega), ulit_toNat' b (by omega), ulit_toNat' _ h,
    Nat.mod_eq_of_lt h]

theorem strLit_sub (a b : Nat) (hb : b ≤ a) (ha : a < UInt256.size) :
    UInt256.sub (UInt256.ofNat a) (UInt256.ofNat b) = UInt256.ofNat (a - b) := by
  apply u256_inj
  rw [usub_toNat (by rw [ulit_toNat' a ha, ulit_toNat' b (by omega)]; exact hb),
    ulit_toNat' a ha, ulit_toNat' b (by omega), ulit_toNat' _ (by omega)]

theorem strSizeW (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    (w.toByteArray.write 0 M off 32).size = max M.size (off + 32) := by
  by_cases hle : off ≤ M.size
  · exact toByteArray_write32_size_of_le M w off _ _ rfl hle rfl
  · rw [toByteArray_write32_size_of_ge M w off _ (off + 32) rfl (by omega)
      (lt_usize _ (by omega)) rfl]
    omega

theorem strMemLoadW (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    memLoad (UInt256.ofNat off) (w.toByteArray.write 0 M off 32) = w :=
  Reasoning.VyperDispatch.memLoad_write_back w M off (lt_trans hoff (by decide))
    (lt_usize _ (by omega))

theorem strMemLoadBelow (w : UInt256) (M : ByteArray) (off r : Nat) (hoff : off < 2 ^ 32)
    (hbelow : r + 32 ≤ off) (hread : r + 32 ≤ M.size) :
    memLoad (UInt256.ofNat r) (w.toByteArray.write 0 M off 32) =
      memLoad (UInt256.ofNat r) M :=
  Reasoning.VyperDispatch.memLoad_below_write w M off r hread hbelow (lt_usize _ (by omega))
    (lt_trans (by omega : r < 2 ^ 32) (by decide))

theorem strReadW (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    (w.toByteArray.write 0 M off 32).readWithPadding off 32 = w.toByteArray :=
  toByteArray_write_read_back_of_gap w M off (lt_usize _ (by omega))

theorem strReadBelow (w : UInt256) (M : ByteArray) (off r : Nat)
    (hbelow : r + 32 ≤ off) (hlo : off ≤ M.size) :
    (w.toByteArray.write 0 M off 32).readWithPadding r 32 = M.readWithPadding r 32 :=
  write32_read_below _ M off r (by rw [toByteArray_size]) hlo hbelow

/-- A 96-byte read is three word reads. -/
theorem strRead96 (M : ByteArray) (a : Nat) (hin : a + 96 ≤ M.size) :
    M.readWithPadding a 96 =
      M.readWithPadding a 32 ++ M.readWithPadding (a + 32) 32 ++ M.readWithPadding (a + 64) 32 := by
  rw [show (96 : Nat) = 32 + 64 from rfl,
    byteArray_readWithPadding_split M a 32 64 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    show (64 : Nat) = 32 + 32 from rfl,
    byteArray_readWithPadding_split M (a + 32) 32 32 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), ByteArray.append_assoc, Nat.add_assoc]

/-- Side conditions of the string-getter memory lemmas: literal arithmetic and sizes. -/
macro "uniswap_str_msz" : tactic =>
  `(tactic| first
    | decide
    | (simp (disch := decide) only [strSizeW, solcFreePtrMem_size]; done)
    | (simp (disch := decide) only [strSizeW, solcFreePtrMem_size]; decide))

/-- Normalise literal arithmetic, word reads and return data of a string-getter block. -/
macro "uniswap_str_simp" " at " r:ident : tactic =>
  `(tactic| simp (disch := uniswap_str_msz) only [rd_block, strLit_add, strLit_sub, ulit_toNat',
      Nat.reduceAdd, Nat.reduceSub, strMemLoadW, strMemLoadBelow, strReadW, strReadBelow,
      strRead96] at $r:ident)

open uniswapV2PairBlocks in
/-- Runtime-only `name()` slice from selector dispatch through dynamic string return. -/
theorem uniswapX_name {σ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ g A I) ⟨572⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ g A I) σ
      nameReturnBytes := by
  obtain ⟨_, _, h⟩ := hreach
  have hm64 : memLoad (UInt256.ofNat 64) solcFreePtrMem = UInt256.ofNat 128 :=
    solcFreePtrMem_mload64
  have r1 := uniswapV2Pair_block_572 (by rd_stack) h
  simp only [uniswapV2Pair_block_572_stack] at r1
  have r2 := uniswapV2Pair_block_2814 (by rd_stack) (by jump_dest) r1
  simp only [rd_block, hm64] at r2
  uniswap_str_simp at r2
  have r3 := uniswapV2Pair_block_580 (by rd_stack) r2
  uniswap_str_simp at r3
  -- the copy loop at 614 runs once (`10` bytes, one word)
  have r4 := uniswapV2Pair_block_614_fallthrough (by rd_stack) (by decide) r3
  have r5 := uniswapV2Pair_block_623 (by rd_stack) r4
  uniswap_str_simp at r5
  have r6 := uniswapV2Pair_block_614_taken (by rd_stack) (by decide) r5
  have r7 := uniswapV2Pair_block_638_fallthrough (by rd_stack) (by decide) r6
  uniswap_str_simp at r7
  rw [show UInt256.land (UInt256.ofNat 31) (UInt256.ofNat 10) = UInt256.ofNat 10 by decide] at r7
  have r8 := uniswapV2Pair_block_658 (by rd_stack) r7
  uniswap_str_simp at r8
  have r9 := uniswapV2Pair_block_683 (by rd_stack) r8
  uniswap_str_simp at r9
  refine Eq.mp (congrArg _ ?_) r9
  unfold nameReturnBytes
  congr 1
  decide +kernel

/-- `name()` body core, parameterized by dispatcher/decode facts owned by `Correct`. -/
theorem uniswapNameBodyCore
    {σ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some nameTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (nameTransition.params.map Param.name)
        (transitionSignature nameTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨572⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ (Sat256.ofUInt256 g) A I) ∅ nameTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.bytes nameBytes)])) := by
    exact uniswapNameBodyReturns
      (initState σ (Sat256.ofUInt256 g) A I) ∅
      (by simp only [initState]; exact hwv)
  have henc :
      returnEquiv nameReturnBytes (some [.bytes nameBytes]) nameTransition.returnType := by
    rw [nameTransition]
    exact returnEquiv_of_encode nameReturnEncoding
  exact (uniswapX_name (g := Sat256.ofUInt256 g) hreach).reEquivExecution
    hcode hdispatch hdecode hbody henc

theorem uniswapNameBody
    {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x06, 0xfd, 0xde, 0x03]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some nameTransition) :
    runtimeRefinementFor fork config contract σ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x06, 0xfd, 0xde, 0x03]⟩ rfl hsel
  exact uniswapNameBodyCore hcode hwv hdispatch (uniswapDecode_name hsz)
    (uniswapReachNameBody (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
