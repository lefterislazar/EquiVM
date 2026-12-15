import Reasoning.VyperDispatch
import Examples.VyperERC20.Bytecode
import Examples.VyperERC20.RuntimeBlocks_001
import Examples.VyperERC20.RuntimeBlocks_002
import Examples.VyperERC20.RuntimeBlocks_003
import Examples.VyperERC20.RuntimeBlocks_004
import Examples.VyperERC20.Selectors
import Examples.VyperERC20.Initcode
import Examples.VyperERC20.Storage
import Examples.ERC20.Common

variable {fork : Ethereum.Fork}

/-!
# Vyper ERC20 — shared runtime facts

The dispatcher's jump-table lookup (`vyperERC20Bucket`), the entry guards of the function arms,
and the memory facts the generated block summaries need: sizes of word writes, word reads, and the
`keccak256(slot ++ key)` scratch pattern of Vyper's mapping accesses.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Reasoning.VyperDispatch

set_option maxRecDepth 2000000

namespace VyperERC20

/-! ## Dispatcher -/

/-- Memory after the table lookup of bucket `m`: the entry's two bytes at offset 30. -/
def vyperERC20DispatchMem (m : Nat) : ByteArray :=
  vyperERC20Bytecode.write (805 + 2 * m) ByteArray.empty 30 2

/-- The lookup lands bucket `m` at the entry it names, with the selector word on the stack. -/
theorem vyperERC20Bucket {σ A I} {g : Sat256} (m : Nat) (entry : UInt256)
    (hcode : I.code = vyperERC20Bytecode) (hm : (solcSelectorWord I).toNat % 7 = m)
    (hload : memLoad ⟨0⟩ (vyperERC20DispatchMem m) = entry)
    (hvalid : (D_J vyperERC20Bytecode 0).contains entry = true) :
    ∃ k C, RD fork vyperERC20Bytecode I g (initState σ g A I) entry
      [solcSelectorWord I] (vyperERC20DispatchMem m) (UInt256.ofNat 1) ByteArray.empty σ k C := by
  have hmlt : m < 7 := by rw [← hm]; exact Nat.mod_lt _ (by decide)
  have rd0 : RD fork vyperERC20Bytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have hoff : ((UInt256.ofNat 805) + (UInt256.shiftLeft (UInt256.mod (solcSelectorWord I)
      (UInt256.ofNat 7)) (UInt256.ofNat 1))).toNat = 805 + 2 * m :=
    offset_toNat (mod_eq_ofNat (by decide) (by decide) hm)
      (lt_of_lt_of_le (by omega : 805 + 2 * m < 820) (by decide))
  have hmem : vyperERC20Bytecode.write ((UInt256.ofNat 805) + (UInt256.shiftLeft
      (UInt256.mod (solcSelectorWord I) (UInt256.ofNat 7)) (UInt256.ofNat 1))).toNat
      ByteArray.empty (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat = vyperERC20DispatchMem m := by
    rw [hoff]; rfl
  have r1 := vyperERC20Blocks.vyperERC20_block_0 (R := []) (by simp)
    (by
      show (D_J vyperERC20Bytecode 0).contains (memLoad ⟨0⟩ (vyperERC20Bytecode.write
        ((UInt256.ofNat 805) + (UInt256.shiftLeft (UInt256.mod (solcSelectorWord I)
          (UInt256.ofNat 7)) (UInt256.ofNat 1))).toNat ByteArray.empty (UInt256.ofNat 30).toNat
          (UInt256.ofNat 2).toNat)) = true
      rw [hmem, hload]; exact hvalid) rd0
  simp only [rd_block] at r1
  rw [← hload, ← hmem]
  exact ⟨_, _, r1⟩

/-- Selector match: the dispatcher's selector word is the selector's word. -/
theorem selectorWord_of_sel {I : ExecutionEnv} {c0 c1 c2 c3 : UInt8} {sel : UInt256}
    (hsel : (fromBytesBigEndian [c0, c1, c2, c3] : ℕ) = sel.toNat)
    (hmatch : ((⟨#[c0, c1, c2, c3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    solcSelectorWord I = sel :=
  solcSelectorWord_eq_of_beq I (calldata_size_ge_of_selIs I _ rfl hmatch) c0 c1 c2 c3 sel hsel
    hmatch

/-- The word of an address is canonical. -/
theorem addrWord_canonical (a : AccountAddress) :
    (UInt256.ofNat a.val).toNat < EVM.addressModulus := by
  rw [ulit_toNat' _ (lt_of_lt_of_le a.isLt (show AccountAddress.size ≤ UInt256.size by decide))]
  exact a.isLt

theorem ofNat_addrWord (a : AccountAddress) :
    AccountAddress.ofNat (UInt256.ofNat a.val).toNat = a := by
  rw [ulit_toNat' _ (lt_of_lt_of_le a.isLt (show AccountAddress.size ≤ UInt256.size by decide))]
  apply Fin.ext
  show a.val % AccountAddress.size = a.val
  exact Nat.mod_eq_of_lt a.isLt

/-! ## Entry guards -/

theorem guard_ok {I : ExecutionEnv} {n : Nat} (hwv : I.weiValue = ⟨0⟩) (hsz : n ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size) :
    UInt256.lor I.weiValue (UInt256.lt (UInt256.ofNat I.calldata.size) (UInt256.ofNat n)) =
      UInt256.ofNat 0 := by
  rw [hwv, calldataSizeGuardOk hsz hsize]; decide

theorem guard_short {I : ExecutionEnv} {n : Nat} (hsize : I.calldata.size < UInt256.size)
    (hn : n < UInt256.size) (hshort : I.calldata.size < n) :
    UInt256.lor I.weiValue (UInt256.lt (UInt256.ofNat I.calldata.size) (UInt256.ofNat n)) ≠
      UInt256.ofNat 0 := by
  rw [calldataSizeGuardShort hsize hn hshort]
  exact u256_lor_ne_zero_right (by decide)

theorem guard_wv {I : ExecutionEnv} {x : UInt256} (hwv : I.weiValue ≠ ⟨0⟩) :
    UInt256.lor I.weiValue x ≠ UInt256.ofNat 0 := by
  rw [u256_lor_comm]; exact u256_lor_ne_zero_right hwv

/-! ## Memory -/

/-- Size of a word write at a pushed offset `off`, given the size of the memory below it. -/
theorem sizeW (w : UInt256) (M : ByteArray) (off : Nat) {n : Nat} (hM : M.size = n)
    (hoff : off < UInt256.size := by decide) (hgap : off - n < 2 ^ 32 := by decide) :
    (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32).size = max n (off + 32) := by
  rw [ulit_toNat' off hoff]
  by_cases hle : off ≤ n
  · exact toByteArray_write32_size_of_le M w off n _ hM (by omega) rfl
  · rw [toByteArray_write32_size_of_ge M w off n (off + 32) hM (by omega) (lt_usize _ hgap) rfl]
    omega

/-- Size of a word write at offset `0` (`PUSH0`). -/
theorem sizeW0 (w : UInt256) (M : ByteArray) {n : Nat} (hM : M.size = n) :
    (w.toByteArray.write 0 M (⟨0⟩ : UInt256).toNat 32).size = max n 32 :=
  toByteArray_write32_size_of_le M w 0 n _ hM (by omega) (by omega)

/-- The word a write at `off` leaves there. -/
theorem memLoad_write32 (w : UInt256) (M : ByteArray) (off : Nat) {n : Nat} (hM : M.size = n)
    (hoff : off < UInt256.size := by decide) (hgap : off - n < 2 ^ 32 := by decide) :
    memLoad (UInt256.ofNat off) (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32) = w := by
  rw [ulit_toNat' off hoff]; exact memLoad_write_back w M off hoff (by rw [hM]; exact lt_usize _ hgap)

/-- The return data of a word written at `off` and returned from there. -/
theorem read_write32 (w : UInt256) (M : ByteArray) (off : Nat) {n : Nat} (hM : M.size = n)
    (hoff : off < UInt256.size := by decide) (hgap : off - n < 2 ^ 32 := by decide) :
    (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32).readWithPadding
      (UInt256.ofNat off).toNat (UInt256.ofNat 32).toNat = w.toByteArray := by
  rw [ulit_toNat' off hoff, ulit_toNat' 32 (by decide)]
  exact toByteArray_write_read_back_of_gap w M off (by rw [hM]; exact lt_usize _ hgap)

/-! Unconditional forms (up to literal side conditions) for `simp` over generated memories. -/

theorem sizeW' (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32).size = max M.size (off + 32) :=
  sizeW w M off rfl (lt_trans hoff (by decide)) (by omega)

theorem sizeW0' (w : UInt256) (M : ByteArray) :
    (w.toByteArray.write 0 M (⟨0⟩ : UInt256).toNat 32).size = max M.size 32 :=
  sizeW0 w M rfl

theorem memLoadW (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    memLoad (UInt256.ofNat off) (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32) = w :=
  memLoad_write32 w M off rfl (lt_trans hoff (by decide)) (by omega)

/-- A word read below a write at a pushed offset. -/
theorem memLoadBelow (w : UInt256) (M : ByteArray) (off r : Nat) (hoff : off < 2 ^ 32)
    (hbelow : r + 32 ≤ off) (hread : r + 32 ≤ M.size) :
    memLoad (UInt256.ofNat r) (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32) =
      memLoad (UInt256.ofNat r) M := by
  rw [ulit_toNat' off (lt_trans hoff (by decide))]
  exact memLoad_below_write w M off r hread hbelow (lt_usize _ (by omega))
    (lt_trans (by omega : r < 2 ^ 32) (by decide))

/-- A word read above a write in bounds. -/
theorem memLoadAbove (w : UInt256) (M : ByteArray) (d r : Nat) (hd : d ≤ M.size)
    (hr : d + 32 ≤ r) (hin : r + 32 ≤ M.size) (hr' : r < 2 ^ 32) :
    memLoad (UInt256.ofNat r) (w.toByteArray.write 0 M d 32) = memLoad (UInt256.ofNat r) M :=
  memLoad_above_write _ M d r (by rw [toByteArray_size]) hd hr hin (lt_trans hr' (by decide))

theorem readW (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    (w.toByteArray.write 0 M (UInt256.ofNat off).toNat 32).readWithPadding
      (UInt256.ofNat off).toNat (UInt256.ofNat 32).toNat = w.toByteArray :=
  read_write32 w M off rfl (lt_trans hoff (by decide)) (by omega)

/-- Side conditions of the memory lemmas: literal arithmetic over the sizes of generated memories
    (`msz [h]` with the sizes `h` of the memories they start from). -/
macro "msz" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | (simp (disch := decide) only [sizeW', sizeW0', $ts,*]; done)
    | (simp (disch := decide) only [sizeW', sizeW0', $ts,*]; decide)
    | decide)

/-- `keccak256(base ++ key)` of the scratch words, over any memory (for `simp`). -/
theorem keccakS (base key : UInt256) (M : ByteArray)
    (hcanon : key.toNat < EVM.addressModulus) :
    keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64)
      (base.toByteArray.write 0 (key.toByteArray.write 0 M (UInt256.ofNat 32).toNat 32)
        (⟨0⟩ : UInt256).toNat 32) =
      vyperMappingSlot base (.address (AccountAddress.ofNat key.toNat)) := by
  have hX := sizeW' key M 32 (by decide)
  have hY := sizeW0' base (key.toByteArray.write 0 M (UInt256.ofNat 32).toNat 32)
  have hkey := readW key M 32 (by decide)
  rw [ulit_toNat' 32 (by decide)] at hX hY hkey
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl] at hY
  unfold keccakWord
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, ulit_toNat' 64 (by decide),
    ulit_toNat' 32 (by decide)]
  rw [show (64 : Nat) = 32 + 32 from rfl,
    byteArray_readWithPadding_split _ 0 32 32 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hY, hX]; omega),
    show (0 : Nat) + 32 = 32 from rfl,
    write32_read_above _ _ 0 32 (by rw [toByteArray_size]) (by omega) (by omega)
      (by rw [hX]; omega),
    hkey]
  rw [show (base.toByteArray.write 0 (key.toByteArray.write 0 M 32 32) 0 32).readWithPadding 0 32 =
      base.toByteArray from wordAt0Mem_read0 base _]
  exact vyperMappingSlot_hash_address base key hcanon

/-- Normalize the word reads, mapping-slot hashes and return data of a generated memory
    (`mem_simp [h] at r` with the sizes `h` of the memories it starts from; the canonical-address
    facts of the hashed keys must be hypotheses). -/
macro "mem_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" " at " r:ident : tactic =>
  `(tactic| simp (disch := first | assumption | msz [$ts,*]) only
      [memLoadBelow, memLoadAbove, memLoadW, readW, keccakS, ofNat_addrWord] at $r:ident)

/-- `mem_simp` on the goal. -/
macro "mem_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | msz [$ts,*]) only
      [memLoadBelow, memLoadAbove, memLoadW, readW, keccakS, ofNat_addrWord])

end VyperERC20
