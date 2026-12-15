import Examples.UniswapV2Pair.ConstructorCode
import Examples.UniswapV2Pair.CreationBytecode
import Examples.UniswapV2Pair.DecodeAt

/-! # `decode` facts in the initcode, from the creation disassembly

`uniswapV2PairInitcode` is the creation code of `creation.hex`, i.e. `uniswapV2PairCreationBytecode`.
`ctor_decode_at` reads a `decode` fact at any offset of the constructor prefix off the kernel-checked
creation disassembly (`CreationBytecode.lean`), like `decode_at` does for the runtime
(`DecodeAt.lean`).  `ctor_decode` is the tactic; `ctor_run` is `evm_run` with `ctor_decode` in place
of `native_decide` for the decode facts. -/

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Theory

namespace UniswapV2Pair

set_option maxRecDepth 100000 in
/-- The initcode is the creation code of `creation.hex`. -/
theorem uniswapV2PairInitcode_eq :
    uniswapV2PairInitcode = uniswapV2PairCreationBytecode ++ ByteArray.empty := by
  rw [ByteArray.append_empty]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [uniswapV2PairInitcode, ByteArray.data_append, Array.toList_append]
  decide +kernel

theorem uniswapV2PairInitcode_size : uniswapV2PairInitcode.size = 9176 := by
  rw [uniswapV2PairInitcode_eq, ByteArray.append_empty]; decide +kernel

/-- The constructor copies the embedded runtime window, which is exactly `uniswapV2PairBytecode`. -/
theorem uniswapV2PairInitcode_extract_runtime :
    uniswapV2PairInitcode.extract 261 (261 + 8833) = uniswapV2PairBytecode := by
  unfold uniswapV2PairInitcode
  rw [Reasoning.Theory.byteArray_extract_append_left _ _ _ _
      (by rw [ByteArray.size_append]; decide +kernel)]
  exact extract_append_right' _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- The trailing 82 bytes of the initcode are the EIP-712 domain type string. -/
theorem uniswapV2PairInitcode_extract_typehash :
    uniswapV2PairInitcode.extract 9094 (9094 + 82) = eip712DomainTypehashBytes := by
  unfold uniswapV2PairInitcode
  rw [extract_append_right' _ _ _ _
      (by rw [ByteArray.size_append]; decide +kernel) (by rw [ByteArray.size_append]; decide +kernel)]
  decide +kernel

end UniswapV2Pair

namespace Examples.UniswapV2Pair.CreationBytecode

open Examples.UniswapV2Pair.Bytecode (instrIn)

/-- The instruction that starts at offset `n`, searching the section that starts at `t` or the
nearest one below it (at most `fuel` offsets down). -/
noncomputable def instrAt (n : Nat) : Nat → Nat → Option Instr
  | _, 0 => none
  | t, fuel + 1 =>
    match tree.get? t with
    | some s => instrIn n t s
    | none => instrAt n (t - 1) fuel

theorem decode_of_instrIn {code : ByteArray} {σ : Nat → UInt256} {n : Nat} {i : Instr} :
    ∀ {t : Nat} {s : List Instr}, Decodes code σ (UInt256.ofNat t) s →
      instrIn n t s = some i → decode code (UInt256.ofNat n) = some (i.sem σ)
  | _, [], _, h => by simp [instrIn] at h
  | t, j :: s, hd, h => by
    unfold instrIn at h
    split at h
    · rename_i htn
      subst htn
      cases h
      exact hd.head
    · exact decode_of_instrIn (by rw [← ofNat_add]; exact hd.tail) h

theorem decode_of_instrAt (tail : ByteArray) {n : Nat} {i : Instr} :
    ∀ (fuel t : Nat), t < lim → instrAt n t fuel = some i →
      decode (UniswapV2Pair.uniswapV2PairCreationBytecode ++ tail) (UInt256.ofNat n) =
        some (i.sem fun _ => ⟨0⟩)
  | 0, _, _, h => by simp [instrAt] at h
  | fuel + 1, t, ht, h => by
    unfold instrAt at h
    split at h
    · rename_i s hs
      exact decode_of_instrIn (decodes_code tail hs ht) h
    · exact decode_of_instrAt tail fuel (t - 1) (by omega) h

/-- A `decode` fact at any offset `pc` of the initcode, checked by evaluating `h`. -/
theorem ctor_decode_at (pc : UInt256) {x : Operation × Option (UInt256 × Nat)}
    (hlim : pc.toNat < lim)
    (h : ((instrAt pc.toNat pc.toNat (pc.toNat + 1)).map (Instr.sem fun _ => ⟨0⟩)) = some x) :
    decode UniswapV2Pair.uniswapV2PairInitcode pc = some x := by
  rw [UniswapV2Pair.uniswapV2PairInitcode_eq]
  cases hi : instrAt pc.toNat pc.toNat (pc.toNat + 1) with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases h
    rw [← EVM.Word.ofNat_toNat pc]
    exact decode_of_instrAt _ _ _ hlim hi

end Examples.UniswapV2Pair.CreationBytecode

/-- Discharge `decode UniswapV2Pair.uniswapV2PairInitcode pc = some …` for a closed `pc`. -/
macro "ctor_decode" : tactic =>
  `(tactic| exact Examples.UniswapV2Pair.CreationBytecode.ctor_decode_at _ (by decide)
    (by decide +kernel))

/-- `evm_run` over the initcode, with `ctor_decode` for the decode facts. -/
syntax "ctor_run " term:max " with " "[" evmStep,* "]" : term

open Lean in
macro_rules
  | `(ctor_run $base:term with [ $steps,* ]) => do
      let mut acc := base
      for s in steps.getElems do
        match s with
        | `(evmStep| raw $op:ident $args*) =>
            acc ← `($(acc).$op $args*)
        | `(evmStep| $op:ident $args*) =>
            match op.getId with
            | `jump    => acc ← `($(acc).jump (by ctor_decode) $(args[0]!) (by evm_ov))
            | `jumpiT  => acc ← `($(acc).jumpiT (by ctor_decode) $(args[0]!) $(args[1]!) (by evm_ov))
            | `jumpiNT => acc ← `($(acc).jumpiNT (by ctor_decode) $(args[0]!) (by evm_ov))
            | _        => acc ← `($(acc).$op $args* (by ctor_decode) (by evm_ov))
        | _ => Macro.throwUnsupported
      return acc
