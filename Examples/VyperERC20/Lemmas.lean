import Reasoning.Solc
import Reasoning.VyperDispatch

/-!
# Vyper ERC20 — generic lemmas not (yet) in `Reasoning`

Contract-independent facts the Vyper ERC20 proofs need; candidates for promotion to `Reasoning`.

* `selWord_ne_of_miss`: a selector whose last byte is non-zero is not the selector word of call
  data that does not start with it, even when the call data is shorter than four bytes (`CALLDATALOAD`
  pads with zeros).  Vyper's dispatcher does not check the call data size before comparing.
* `xor_selWord_ne_of_miss` / `xor_selWord_eq_of_match`: the same for Vyper's `XOR`-based selector
  comparison.
* `vyperMapSlot_caller` / `vyperMapSlot_word`: the hash of a Vyper mapping preimage with an address
  key is the Stele mapping slot.
* `lt_add_self_zero` / `gt_sub_self_zero`: Vyper's checked `+` / `-` guards pass without overflow /
  underflow (the counterparts of `lt_add_self_of_overflow` / `gt_sub_self_of_underflow` in
  `Reasoning.SolcRoutines`, which this file does not import); `gt_sub_self_one`: the `-` guard
  fires on underflow.
* `Holds.scratch`: a word at or above 64 survives the two scratch writes (32, then 0) of a mapping
  hash.
-/

namespace Reasoning.Reach

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory

variable {fork : Fork}

/-- A selector whose last byte is non-zero is not the selector word of call data that does not
    start with it. -/
theorem selWord_ne_of_miss {msg : Message fork} {sel : ByteArray} {a b c d : UInt8}
    (hsel : sel = ⟨#[a, b, c, d]⟩) (hd : d ≠ 0) (h : (sel == msg.data.extract 0 4) = false) :
    solcSelectorWord msg ≠ BitVec.ofNat 256 (ByteOrder.ofBE [a, b, c, d]) := by
  intro hw
  by_cases hsz : 4 ≤ msg.data.size
  · have he := solcSelectorWord_equal msg hsz (sel := sel) (by subst hsel; rfl)
    rw [h] at he
    subst hsel
    rw [hw] at he
    simp [equal] at he
  · rw [solcSelectorWord_eq] at hw
    have hlen : (bufferRead msg.data 0 4).length = 4 := by
      rw [bufferRead_eq]; simp
    have hlt1 := ByteOrder.ofBE_lt (bufferRead msg.data 0 4)
    have hlt2 := ByteOrder.ofBE_lt [a, b, c, d]
    rw [hlen] at hlt1
    simp only [List.length_cons, List.length_nil] at hlt2
    have hn := congrArg BitVec.toNat hw
    simp only [BitVec.toNat_ofNat] at hn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    have hl := ByteOrder.ofBE_inj (by rw [hlen]; rfl) hn
    rw [bufferRead_eq] at hl
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, List.cons.injEq, and_true] at hl
    have h3 := hl.2.2.2
    rw [byteAtOrZero_of_size_le (by omega)] at h3
    exact hd h3.symm

/-- Vyper's selector comparison `XOR` of a missed selector is non-zero. -/
theorem xor_selWord_ne_of_miss {msg : Message fork} {sel : ByteArray} {a b c d : UInt8} {w : U256}
    (hsel : sel = ⟨#[a, b, c, d]⟩) (hd : d ≠ 0) (hw : w = BitVec.ofNat 256 (ByteOrder.ofBE [a, b, c, d]))
    (h : (sel == msg.data.extract 0 4) = false) :
    bitwiseXor (solcSelectorWord msg) w ≠ 0 := by
  subst hw
  exact u256_xor_ne_zero_of_ne (selWord_ne_of_miss hsel hd h)

/-- Vyper's selector comparison `XOR` of the matched selector is zero. -/
theorem xor_selWord_eq_of_match {msg : Message fork} {w : U256}
    (hw : solcSelectorWord msg = w) : bitwiseXor (solcSelectorWord msg) w = 0 := by
  rw [hw]; unfold bitwiseXor; exact BitVec.xor_self

/-- The Vyper preimage `baseSlot ++ caller` hashes to the Stele mapping slot of the caller. -/
theorem vyperMapSlot_caller (baseSlot : U256) (a : Address) :
    keccak (wordBytes baseSlot ++ wordBytes a.toU256) = vyperMappingSlot baseSlot (.address a) := rfl

/-- The Vyper preimage `baseSlot ++ w` of a canonical address word hashes to the Stele mapping
    slot of that address. -/
theorem vyperMapSlot_word (baseSlot : U256) {w : U256} (hw : w.toNat < 2 ^ 160) :
    keccak (wordBytes baseSlot ++ wordBytes w) =
      vyperMappingSlot baseSlot (.address (toAddressMasked w)) :=
  vyperMappingSlot_hash_address baseSlot w hw

/-- A non-overflowing `a + b` makes the `LT(a + b, a)` guard `0`. -/
theorem lt_add_self_zero {a b : U256} (hno : a.toNat + b.toNat < 2 ^ 256) :
    lessThan (a + b) a = 0 :=
  ult_zero (by rw [BitVec.toNat_add_of_lt hno]; omega)

/-- A non-underflowing `a - b` makes the `GT(a - b, a)` guard `0`. -/
theorem gt_sub_self_zero {a b : U256} (hle : b.toNat ≤ a.toNat) :
    greaterThan (a - b) a = 0 :=
  ugt_zero (by rw [usub_toNat hle]; omega)

/-- An underflowing `a - b` makes the `GT(a - b, a)` guard `1`. -/
theorem gt_sub_self_one {a b : U256} (hlt : a.toNat < b.toNat) : greaterThan (a - b) a = 1 :=
  ugt_one (by rw [usub_toNat_underflow hlt]; have := b.isLt; omega)

open EthLib.Execution.Evm.Logic (Holds) in
/-- A word at or above 64 survives Vyper's two scratch writes of a mapping hash. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.scratch {mem : ByteArray} {b : Nat} {w : U256} (h : Holds mem b (wordBytes w))
    (hmod : mem.size % 32 = 0) (hb : 64 ≤ b) (x y : U256) :
    Holds (writeWord (writeWord mem 32 x) 0 y) b (wordBytes w) :=
  (h.writeWord hmod x (Or.inr (by simp; omega))).writeWord (size_writeWord_mod hmod _ _) y
    (Or.inr (by simp; omega))

end Reasoning.Reach
