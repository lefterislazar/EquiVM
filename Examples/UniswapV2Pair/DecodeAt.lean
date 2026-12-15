import Examples.UniswapV2Pair.Bytecode

/-! # `decode` facts at any offset, from the disassembly

`decodes_code` gives the `decode` facts of a whole section of the disassembly tree.  The
hand-written routines of this example instead take `decode` facts at single offsets (the `…Wf`
bytecode-shape predicates).  `decode_at` reads such a fact off the tree: it finds the section that
holds the offset and the instruction in it, and the kernel checks the lookup
(`uniswap_decode` tactic). -/

namespace Examples.UniswapV2Pair.Bytecode

open Ethereum Ethereum.EVM EVM.Disassembly

/-- The instruction that starts at offset `n` in the section `s` at offset `t`. -/
def instrIn (n : Nat) : Nat → List Instr → Option Instr
  | _, [] => none
  | t, i :: s => if t = n then some i else instrIn n (t + i.width) s

/-- The instruction that starts at offset `n`, searching the section that starts at `t` or the
nearest one below it (at most `fuel` offsets down). -/
noncomputable def instrAt (n : Nat) : Nat → Nat → Option Instr
  | _, 0 => none
  | t, fuel + 1 =>
    match tree.get? t with
    | some s => instrIn n t s
    | none => instrAt n (t - 1) fuel

theorem decode_of_instrIn {σ : Nat → UInt256} {n : Nat} {i : Instr} :
    ∀ {t : Nat} {s : List Instr}, Decodes UniswapV2Pair.uniswapV2PairBytecode σ (UInt256.ofNat t) s →
      instrIn n t s = some i →
      decode UniswapV2Pair.uniswapV2PairBytecode (UInt256.ofNat n) = some (i.sem σ)
  | _, [], _, h => by simp [instrIn] at h
  | t, j :: s, hd, h => by
    unfold instrIn at h
    split at h
    · rename_i htn
      subst htn
      cases h
      exact hd.head
    · exact decode_of_instrIn (by rw [← ofNat_add]; exact hd.tail) h

theorem decode_of_instrAt {n : Nat} {i : Instr} :
    ∀ (fuel t : Nat), instrAt n t fuel = some i →
      decode UniswapV2Pair.uniswapV2PairBytecode (UInt256.ofNat n) = some (i.sem fun _ => ⟨0⟩)
  | 0, _, h => by simp [instrAt] at h
  | fuel + 1, t, h => by
    unfold instrAt at h
    split at h
    · rename_i s hs
      exact decode_of_instrIn (decodes_code hs) h
    · exact decode_of_instrAt fuel (t - 1) h

/-- A `decode` fact at any offset `pc`, checked by evaluating `h`. -/
theorem decode_at (pc : UInt256) {x : Operation × Option (UInt256 × Nat)}
    (h : ((instrAt pc.toNat pc.toNat (pc.toNat + 1)).map (Instr.sem fun _ => ⟨0⟩)) = some x) :
    decode UniswapV2Pair.uniswapV2PairBytecode pc = some x := by
  cases hi : instrAt pc.toNat pc.toNat (pc.toNat + 1) with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases h
    rw [← EVM.Word.ofNat_toNat pc]
    exact decode_of_instrAt _ _ hi

end Examples.UniswapV2Pair.Bytecode

/-- Discharge `decode UniswapV2Pair.uniswapV2PairBytecode pc = some …` for a closed `pc`. -/
macro "uniswap_decode" : tactic =>
  `(tactic| exact Examples.UniswapV2Pair.Bytecode.decode_at _ (by decide +kernel))

/-- Discharge a conjunction of `decode` facts (and `JUMPDEST`/closed side facts), such as an
unfolded `…Wf` bytecode-shape predicate. -/
macro "uniswap_wf" : tactic =>
  `(tactic| repeat' first | apply And.intro | uniswap_decode | jump_dest | decide)
