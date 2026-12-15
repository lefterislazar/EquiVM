import Reasoning.SteleArithmetic
import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Examples.Pow.Bytecode
import Examples.Pow.RuntimeBlocks_001
import Examples.Pow.RuntimeBlocks_002
import Examples.Pow.CreationBlocks_001
import Examples.Pow.Selectors
import Examples.Pow.Initcode
import Examples.Pow.Spec
import Reasoning.ABI
import Reasoning.EVMWord
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Stepping
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Constructor

variable {fork : Ethereum.Fork}


/-!
# Pow — runtime-equivalence proof for `pow2(uint256 n)`

The full EVM↔Stele equivalence: the success/revert traces (chained block summaries, with the
`while` loop as an `RD` combinator), the Stele-side body execution, and the final `Pow.powCorrect`.
Built on the generic `Reasoning` library; the bytecode and Stele spec live in the sibling files.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 10000

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Pow

/-- `i < n` evaluates from the locals. -/
theorem evalLt {cfg : Config} {C : ContractDecl} {L : Stele.Store} {evm : EVM.State} {a b : Int}
    (hi : L.get? "i" = some (.int a)) (hn : L.get? "n" = some (.int b)) :
    evalExpr? cfg { contract := C, locals := L } evm (.binary .lt (.var "i") (.var "n"))
      = .ok (.bool (a < b)) := by
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hi, hn]

/-- `r * 2` evaluates from the locals. -/
theorem evalMul2 {cfg : Config} {C : ContractDecl} {L : Stele.Store} {evm : EVM.State} {a : Int}
    (hr : L.get? "r" = some (.int a)) :
    evalExpr? cfg { contract := C, locals := L } evm (.binary .mul (.var "r") (.intLit 2))
      = .ok (.int (a * 2)) := by
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hr]

/-- `i + 1` evaluates from the locals. -/
theorem evalAdd1 {cfg : Config} {C : ContractDecl} {L : Stele.Store} {evm : EVM.State} {a : Int}
    (hi : L.get? "i" = some (.int a)) :
    evalExpr? cfg { contract := C, locals := L } evm (.binary .add (.var "i") (.intLit 1))
      = .ok (.int (a + 1)) := by
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hi]

/-- The loop body of `pow2`. -/
def powLoopBody : List Stmt :=
  [ .letDecl "r" (some abiUInt256) (.binary .mul (.var "r") (.intLit 2)),
    .letDecl "i" (some abiUInt256) (.binary .add (.var "i") (.intLit 1)) ]

/-- The loop condition of `pow2`. -/
def powLoopCond : Expr := .binary .lt (.var "i") (.var "n")

/-- `require(n < 256)` passes when the argument is in range. -/
theorem evalReqN {cfg : Config} {C : ContractDecl} {L : Stele.Store} {evm : EVM.State} {N : ℕ}
    (hn : L.get? "n" = some (.int (Int.ofNat N))) (hN : N < 256) :
    evalExpr? cfg { contract := C, locals := L } evm
        (.binary .lt (.var "n") (.intLit 256)) = .ok (.bool true) := by
  have h : (Int.ofNat N < (256 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hn]
  rw [decide_eq_true h]

/-- **Stele-side loop core.**  With locals `i ↦ i`, `r ↦ 2^i`, `n ↦ N` and `i ≤ N`, the `while` runs
    (in unbounded `Int`) to an `.ok` state whose locals read `r ↦ 2^N`.  A direct instance of the
    generic `execWhile_var` Hoare rule (variant `N − i`, coupling invariant on the locals). -/
theorem powLoopActCore {cfg : Config} {C : ContractDecl} {evm : EVM.State} (N : ℕ) :
    ∀ (var i : ℕ) (L : Stele.Store),
      N - i = var → i ≤ N →
      L.get? "i" = some (.int (Int.ofNat i)) →
      L.get? "r" = some (.int (Int.ofNat (2 ^ i))) →
      L.get? "n" = some (.int (Int.ofNat N)) →
      ∃ L', ExecStmt fork cfg { contract := C, locals := L } evm (.while powLoopCond powLoopBody)
              (.ok { contract := C, locals := L' } evm)
            ∧ L'.get? "r" = some (.int (Int.ofNat (2 ^ N))) := by
  -- variant-indexed invariant: `var` iterations left ⟺ a counter `i` with `N − i = var`
  let P : ℕ → Stele.Store → Prop := fun var L =>
    ∃ i, N - i = var ∧ i ≤ N ∧ L.get? "i" = some (.int (Int.ofNat i))
      ∧ L.get? "r" = some (.int (Int.ofNat (2 ^ i))) ∧ L.get? "n" = some (.int (Int.ofNat N))
  have hfalse : ∀ L, P 0 L →
      evalExpr? cfg { contract := C, locals := L } evm powLoopCond = .ok (.bool false) := by
    rintro L ⟨i, hvar, hile, hi, _, hn⟩
    rw [powLoopCond, evalLt hi hn,
        decide_eq_false (by simp only [Int.ofNat_eq_natCast, Nat.cast_lt]; omega)]
  have htrue : ∀ v L, P (v + 1) L →
      evalExpr? cfg { contract := C, locals := L } evm powLoopCond = .ok (.bool true) := by
    rintro v L ⟨i, hvar, hile, hi, _, hn⟩
    rw [powLoopCond, evalLt hi hn,
        decide_eq_true (by simp only [Int.ofNat_eq_natCast, Nat.cast_lt]; omega)]
  have hstep : ∀ v L, P (v + 1) L →
      ∃ L', ExecBlock fork cfg { contract := C, locals := L } evm powLoopBody
              (.ok { contract := C, locals := L' } evm) ∧ P v L' := by
    rintro v L ⟨i, hvar, hile, hi, hr, hn⟩
    have e1 : (Int.ofNat i + 1 : Int) = Int.ofNat (i + 1) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    have e2 : (Int.ofNat (2 ^ i) * 2 : Int) = Int.ofNat (2 ^ (i + 1)) := by
      simp only [Int.ofNat_eq_natCast]; push_cast [pow_succ]; ring
    set L1 := L.insert "r" (.int (Int.ofNat (2 ^ i) * 2)) with hL1
    set L2 := L1.insert "i" (.int (Int.ofNat i + 1)) with hL2
    have hL2i : L2.get? "i" = some (.int (Int.ofNat (i + 1))) := by rw [hL2, store_get_self, e1]
    have hL2r : L2.get? "r" = some (.int (Int.ofNat (2 ^ (i + 1)))) := by
      rw [hL2, store_get_ne _ _ (by decide), hL1, store_get_self, e2]
    have hL2n : L2.get? "n" = some (.int (Int.ofNat N)) := by
      rw [hL2, store_get_ne _ _ (by decide), hL1, store_get_ne _ _ (by decide), hn]
    refine ⟨L2, ?_, i + 1, by omega, by omega, hL2i, hL2r, hL2n⟩
    refine ExecBlock.consNormal (ExecStmt.letDecl ?_) (ExecBlock.consNormal (ExecStmt.letDecl ?_)
              ExecBlock.nil)
    · rw [evalMul2 hr]
    · show evalExpr? cfg { contract := C, locals := L1 } evm (.binary .add (.var "i") (.intLit 1))
          = .ok (.int (Int.ofNat i + 1))
      rw [evalAdd1 (by rw [hL1, store_get_ne _ _ (by decide), hi])]
  intro var i L hvar hile hi hr hn
  obtain ⟨L', hwhile, j, hj, hjN, _, hjr, _⟩ :=
    execWhile_var P hfalse htrue hstep var L ⟨i, hvar, hile, hi, hr, hn⟩
  exact ⟨L', hwhile, by rw [hjr, show j = N by omega]⟩

end Pow

end

/-- **Selector decode for `pow2`** (instance of the generic `evmSelectorDecode`): the EVM check
    `eq(0x442b7ffb, SHR(calldataload 0, 224))` equals the dispatcher's 4-byte compare. -/
theorem powEvmSelector {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    UInt256.eq ⟨1143701499⟩
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 0 32)) ⟨224⟩)
      = if ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == cd.extract 0 4) then ⟨1⟩ else ⟨0⟩ :=
  evmSelectorDecode hsz 0x44 0x2b 0x7f 0xfb ⟨1143701499⟩ (by decide)

/-! ## The Ξ traces

Each trace chains the block summaries generated from the runtime bytecode
(`RuntimeBlocks_00*.lean`, `scripts/scaffold.py blocks`); their instruction decodes come from the
kernel-checked disassembly in `Bytecode.lean`. -/

open powBlocks

/-- The 4-byte selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev powSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

/-- **Dispatcher → decoder entry.**  `callvalue = 0`, `calldatasize ≥ 4`, matching selector: the
    guard, the size test and the selector compare lead into `pow2` (pc `0x2d`), which sets up the
    call of the bounds-checked decoder at pc `0xcf = 207`. -/
theorem powX_toDecoder {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork powBytecode I g (initState σ g A I) ⟨207⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨66⟩, ⟨71⟩, powSelWord I]
        solcFreePtrMem aw ByteArray.empty σ k C := by
  have r0 : RD fork powBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := pow_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := pow_block_15_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1
  have r3 := pow_block_25_taken (by rd_stack)
    (by erw [powEvmSelector hsz, ite_eq_left hmatch]; decide) r2
  have r4 := pow_block_45 (by rd_stack) r3
  simp only [rd_block] at r4
  rw [uadd_lit_usub_ofNat_lit hsz hsize] at r4
  exact ⟨_, _, _, r4⟩

/-- **Decoder → `require(n < 256)`.**  With `36 ≤ calldatasize < 2^255 + 4` the decoder's bounds
    check passes; it loads and validates the argument `n = calldata[4:36]` and returns it to pc
    `0x42`, which jumps to the `require` at pc `0x5d = 93`. -/
theorem powX_toRequire {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ aw k C, RD fork powBytecode I g (initState σ g A I) ⟨93⟩
        [uInt256OfByteArray (I.calldata.readBytes 4 32), ⟨71⟩, powSelWord I]
        solcFreePtrMem aw ByteArray.empty σ k C := by
  have hsize : I.calldata.size < UInt256.size := by
    have hp : (2:ℕ)^255 + 4 < UInt256.size := by norm_num [UInt256.size]
    omega
  have hsltval : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hsz255 hsize
  obtain ⟨_, _, _, r4⟩ := powX_toDecoder (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv (by omega) hsize hmatch
  have r5 := pow_block_207_taken (by rd_stack) (by erw [hsltval]; decide) r4
  have r6 := pow_block_228 (by rd_stack) r5
  have r7 := pow_block_187 (by rd_stack) r6
  have r8 := pow_block_165 (by rd_stack) r7
  have r9 := pow_block_156 (by rd_stack) (by jump_dest) r8
  have r10 := pow_block_174_taken (by rd_stack) (by rw [u256_eq_refl]; decide) r9
  have r11 := pow_block_184 (by rd_stack) (by jump_dest) r10
  have r12 := pow_block_201 (by rd_stack) (by jump_dest) r11
  have r13 := pow_block_241 (by rd_stack) (by jump_dest) r12
  exact ⟨_, _, _, pow_block_66 (by rd_stack) r13⟩

/-! ## The loop core

`while (i < n) { r *= 2; i += 1; }`: header `0x75 = 117`, body `0x7e = 126`, exit `0x8e = 142`.
Invariant `r = 2^i ∧ i ≤ n < 256`, variant `n − i`. -/

namespace Reasoning.Reach

/-- The `pow2` loop `0x75 → 0x8e` as an **`RD` combinator**, by induction on the variant `n − i`.
    Entry invariant `RD … ⟨117⟩ (i :: r :: slot :: n :: REST)` with `r = 2^i`, `i ≤ n < 256`;
    produces `RD … ⟨142⟩ (n :: 2^n :: slot :: n :: REST)` for *some* step/gas counters.  The
    exit is the header block's taken `JUMPI`; each iteration is the header falling through
    followed by the body block (`r*=2; i+=1`, back-jump). -/
theorem RD.loop {g : Sat256} {s0 : State} {ee : ExecutionEnv} {slot n : UInt256}
    {REST : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (hn : n.toNat < 256) (hRov : REST.length + 20 ≤ 1024) :
    ∀ (var : ℕ) (i r : UInt256) (k C : ℕ),
      n.toNat - i.toNat = var → r.toNat = 2 ^ i.toNat → i.toNat ≤ n.toNat →
      RD fork powBytecode ee g s0 ⟨117⟩ (i :: r :: slot :: n :: REST) mem aw rdata acc k C →
      ∃ (k' C' : ℕ),
        RD fork powBytecode ee g s0 ⟨142⟩
          (n :: UInt256.ofNat (2 ^ n.toNat) :: slot :: n :: REST) mem aw rdata acc k' C' := by
  intro var i r k C hvar hinv hile h
  refine RD.whileLoop (α := UInt256 × UInt256) ⟨117⟩ ⟨142⟩
    (fun m ir => n.toNat - ir.1.toNat = m ∧ ir.2.toNat = 2 ^ ir.1.toNat ∧ ir.1.toNat ≤ n.toNat)
    (fun ir => ir.1 :: ir.2 :: slot :: n :: REST)
    (n :: UInt256.ofNat (2 ^ n.toNat) :: slot :: n :: REST)
    ?hexit ?hbody var (i, r) ⟨hvar, hinv, hile⟩ k C h
  case hexit =>
    -- variant `0` (`i = n`): the guard's `JUMPI` is taken to the exit `0x8e`.
    rintro ⟨i, r⟩ ⟨hvar, hinv, hile⟩ k C h
    dsimp only at hvar hinv hile h
    have hin : i.toNat = n.toNat := by omega
    have hieqn : i = n := u256_inj hin
    have hreq : r = UInt256.ofNat (2 ^ n.toNat) :=
      u256_inj (by rw [hinv, hin, ofNat_pow_toNat hn])
    have rd := pow_block_117_taken (by rd_stack)
      (by rw [show UInt256.lt i n = ⟨0⟩ from ult_zero (by omega)]; decide) h
    rw [hieqn, hreq] at rd
    exact ⟨_, _, rd⟩
  case hbody =>
    -- variant `v+1` (`i < n`): the guard falls through to the body, which jumps back.
    rintro v ⟨i, r⟩ ⟨hvar, hinv, hile⟩ k C h
    dsimp only at hvar hinv hile h
    have hilt : i.toNat < n.toNat := by omega
    have hi1size : i.toNat + 1 < UInt256.size := lt_size_of_lt256 (by omega)
    have hi1 : (i + UInt256.ofNat 1).toNat = i.toNat + 1 := add1_toNat hi1size
    have hr2size : 2 * r.toNat < UInt256.size := by
      rw [hinv, show 2 * 2 ^ i.toNat = 2 ^ (i.toNat + 1) from by rw [pow_succ]; ring]
      exact pow_lt_size (by omega)
    have hr2 : (UInt256.mul r (UInt256.ofNat 2)).toNat = 2 * r.toNat := mul2_toNat hr2size
    have rd := pow_block_126 (by rd_stack) <| pow_block_117_fallthrough (by rd_stack)
      (by rw [show UInt256.lt i n = ⟨1⟩ from ult_one hilt]; decide) h
    exact ⟨(i + UInt256.ofNat 1, UInt256.mul r (UInt256.ofNat 2)), _, _,
      ⟨by rw [hi1]; omega, by rw [hr2, hi1, hinv, pow_succ]; ring, by rw [hi1]; omega⟩, rd⟩

end Reasoning.Reach

/-! ## Full success trace — `initState → RETURN(2^n)`

Dispatcher → decoder → `require` → loop → loop exit → ABI encoder → `RETURN`, for a well-formed
`pow2(n)` call with `callvalue = 0`, `calldatasize ≥ 36`, matching selector, and `n < 256`. -/
theorem powX_success {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hn : (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat < 256) :
    RDret fork powBytecode g (initState σ g A I) σ
        (UInt256.toByteArray
          (UInt256.ofNat (2 ^ (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat))) := by
  set arg := uInt256OfByteArray (I.calldata.readBytes 4 32) with harg
  have h256 : (⟨256⟩ : UInt256).toNat = 256 := by decide
  obtain ⟨_, _, _, r14⟩ := powX_toRequire (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz36 hsz255 hmatch
  -- `require(n < 256)` passes; `r := 1`, `i := 0`; the loop leaves `2^n`
  have r15 := pow_block_93_taken (by rd_stack)
    (by erw [ult_one (show arg.toNat < (⟨256⟩ : UInt256).toNat by rw [h256]; exact hn)]; decide)
    r14
  have r16 := pow_block_107 (by rd_stack) r15
  obtain ⟨_, _, r17⟩ := RD.loop (slot := ⟨0⟩) (n := arg) (REST := [⟨71⟩, powSelWord I])
      hn (by simp only [List.length_cons, List.length_nil]; omega)
      arg.toNat ⟨0⟩ ⟨1⟩ _ _ (by simp) (by decide) (by simp) r16
  -- loop exit, then the ABI encoder: store `2^n` at the free pointer `0x80` and `RETURN` it
  have r18 := pow_block_142 (by rd_stack) (by jump_dest) r17
  have r19 := pow_block_71 (by rd_stack) r18
  have r20 := pow_block_265 (by rd_stack) r19
  have r21 := pow_block_250 (by rd_stack) r20
  have r22 := pow_block_156 (by rd_stack) (by jump_dest) r21
  have r23 := pow_block_259 (by rd_stack) (by jump_dest) r22
  have r24 := pow_block_284 (by rd_stack) (by jump_dest) r23
  have r := pow_block_84 (by rd_stack) r24
  set val := UInt256.ofNat (2 ^ arg.toNat)
  have hp : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ := by decide +kernel
  have hm : pow_block_259_memory (mem := solcFreePtrMem) (x0 := val)
      (x2 := memLoad (UInt256.ofNat 64) solcFreePtrMem + ⟨0⟩) = solcReturnMem val := by
    rw [hp]; rfl
  have hq : memLoad (UInt256.ofNat 64) (solcReturnMem val) = ⟨128⟩ := solcReturnMem_mload64 val
  rw [hm, hq, hp] at r
  rw [← solcReturnMem_read128]
  exact r


namespace Pow

set_option maxRecDepth 10000

/-- **Calldata decode for `pow2(uint256 n)`.**  With at least 36 bytes of calldata, decoding
    succeeds, binding `n` to the EVM's `CALLDATALOAD 4` value. -/
theorem powDecode_n {I : Ethereum.ExecutionEnv} (hsz : 36 ≤ I.calldata.size)
    (hbig : I.calldata.size < 2 ^ 255 + 4) :
    decodeCalldata (Pow.powTransition.params.map Param.name)
        (transitionSignature Pow.powTransition).paramTypes I.calldata
      = some ((∅ : Stele.Store).insert "n"
          (.int (Int.ofNat (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat))) := by
  show decodeCalldata ["n"] [Pow.uint256] I.calldata = _
  simpa [Pow.uint256, abiUInt256, calldataWord]
    using decodeCalldata_uint256_ok (cd := I.calldata) (x := "n") hsz hbig

/-- **Calldata decode fails** when `size < 36`: the `uint256` argument can't be read. -/
theorem powDecode_none {I : Ethereum.ExecutionEnv} (hsz36 : I.calldata.size < 36) :
    decodeCalldata (Pow.powTransition.params.map Param.name)
        (transitionSignature Pow.powTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["n"] [Pow.uint256] I.calldata = none
  simpa [Pow.uint256, abiUInt256]
    using decodeCalldata_uint256_none_short (cd := I.calldata) (x := "n") hsz36

/-- **Calldata decode fails** when `2^255 + 4 ≤ size`: the args region (`size − 4`) is `≥ 2^255`, so
    solc's **signed** length check `SLT(size − 4, 32) = 1` reverts.  The spec's decoder rejects the
    same calldata via the matching guard (`ABI/Decode.lean`).  Pairs with `powX_hugearg`. -/
theorem powDecode_none_huge {I : Ethereum.ExecutionEnv} (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (Pow.powTransition.params.map Param.name)
        (transitionSignature Pow.powTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["n"] [Pow.uint256] I.calldata = none
  simpa [Pow.uint256, abiUInt256]
    using decodeCalldata_uint256_none_huge (cd := I.calldata) (x := "n") hbig

/-! ## EVM revert trace: non-zero call value -/

/-- **`callvalue ≠ 0`**: the non-payable guard fails — `ISZERO` gives `0`, the `JUMPI` is not
    taken, and execution reverts at `PUSH0; PUSH0; REVERT`. -/
theorem powX_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork powBytecode g (initState σ g A I) := by
  have r0 : RD fork powBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact pow_block_12 (by rd_stack) (pow_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

/-! ## EVM revert trace: short calldata (`size < 4`) -/

/-- **`callvalue = 0`, `calldatasize < 4`**: the guard passes, but the calldata-size check
    (`lt(size, 4)`) takes the `JUMPI` to the `0x29` revert stub. -/
theorem powX_short {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    RDrev fork powBytecode g (initState σ g A I) := by
  have r0 : RD fork powBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := pow_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := pow_block_15_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1
  exact pow_block_41 (by rd_stack) r2

/-! ## EVM revert trace: `n ≥ 256` -/

/-- **`callvalue = 0`, valid selector, `calldatasize ≥ 36`, `n ≥ 256`**: dispatch and decode
    succeed, then `require(n < 256)` reverts. -/
theorem powX_nlarge {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hn : 256 ≤ (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat) :
    RDrev fork powBytecode g (initState σ g A I) := by
  have h256 : (⟨256⟩ : UInt256).toNat = 256 := by decide
  obtain ⟨_, _, _, r14⟩ := powX_toRequire (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz36 hsz255 hmatch
  exact pow_block_104 (by rd_stack) <| pow_block_93_fallthrough (by rd_stack)
    (ult_zero (show (⟨256⟩ : UInt256).toNat ≤ _ by rw [h256]; exact hn)) r14

/-! ## EVM revert trace: wrong selector -/

/-- **`callvalue = 0`, `calldatasize ≥ 4`, selector mismatch**: the `EQ` is `0`, the dispatch
    `JUMPI` is not taken, and execution reverts at `0x29`. -/
theorem powX_nomatch {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = false) :
    RDrev fork powBytecode g (initState σ g A I) := by
  have r0 : RD fork powBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := pow_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := pow_block_15_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1
  have r3 := pow_block_25_fallthrough (by rd_stack)
    (by erw [powEvmSelector hsz]; simp [hmatch]; rfl) r2
  exact pow_block_41 (by rd_stack) r3

/-- The decoder's bounds check fails (`SLT(size − 4, 32) = 1`): the decoder reverts through the
    revert routine at `0x98`.  Shared by the short- and huge-argument traces. -/
theorem powX_decodeFail {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsltval : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩) :
    RDrev fork powBytecode g (initState σ g A I) := by
  obtain ⟨_, _, _, r4⟩ := powX_toDecoder (fork := fork) (σ := σ) (A := A) (g := g)
    hcode hwv hsz4 hsize hmatch
  have r5 := pow_block_207_fallthrough (by rd_stack) (by erw [hsltval]; decide) r4
  exact pow_block_152 (by rd_stack) (pow_block_220 (by rd_stack) r5)

/-! ## EVM revert trace: short argument (`4 ≤ size < 36`) -/

/-- **`callvalue = 0`, valid selector, `4 ≤ calldatasize < 36`**: dispatch succeeds, then the
    decoder's bounds check (`SLT(size−4, 32) = 1`) reverts. -/
theorem powX_shortarg {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsz36 : I.calldata.size < 36)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    RDrev fork powBytecode g (initState σ g A I) := by
  have hsize : I.calldata.size < UInt256.size := lt_size_of_lt256 (by omega)
  exact powX_decodeFail hcode hwv hsz4 hsize hmatch
    (solcDecodeLenCheckShort_4_32 hsz4 hsz36 hsize)

/-! ## EVM revert trace: huge calldata (`calldatasize ≥ 2^255 + 4`) -/

/-- **`callvalue = 0`, valid selector, `calldatasize ≥ 2^255 + 4`**: dispatch succeeds, but the
    decoder's **signed** bounds check `SLT(size − 4, 32) = 1` reverts — here because
    `size − 4 ≥ 2^255` is a negative two's-complement word.  The matching Stele failure is
    `powDecode_none_huge`. -/
theorem powX_hugearg {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    RDrev fork powBytecode g (initState σ g A I) :=
  powX_decodeFail hcode hwv (by omega) hsize hmatch (solcDecodeLenCheckHuge_4_32 hbig hsize)

/-! ## Dispatch -/

/-- Single-selector dispatch bundle (via `powSelectorBytes`): `.eq` is the 4-byte calldata-prefix
    comparison, `.none_short` / `.none_nomatch` the no-dispatch cases. -/
theorem powDispatch :
    SingleSelectorDispatch Pow.powContract Pow.powTransition ⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ :=
  singleSelectorDispatch rfl rfl powSelectorBytes rfl

/-- `powContract` has exactly one transition, so any successful dispatch yields it. -/
theorem powDispatch_unique {cd : ByteArray} {t : TransitionDecl}
    (h : dispatchMsg Pow.powContract cd = some t) : t = Pow.powTransition :=
  dispatch_unique rfl rfl h

/-! ## Store / expression-evaluation helpers -/


/-! ## The Stele `while` loop computes `2^n` (by induction on the variant `n − i`) -/


/-! ## The Stele body returns `2^n` (callvalue 0, n < 256) -/


/-- **The Stele body computes `2^n`.**  With zero call value, `n < 256`, and the decoded argument
    `n ↦ N` in the locals, `pow2`'s body runs to `return (2^N)` (unbounded `Int`). -/
theorem powBodyReturns (evm : EVM.State) (locals : Stele.Store) {N : ℕ}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) (hN : N < 256)
    (hn : locals.get? "n" = some (.int (Int.ofNat N))) :
    ∃ L', ExecTransitionBody fork powConfig Pow.powContract evm locals Pow.powTransition.body
            (.returned { contract := Pow.powContract, locals := L' } evm
              (some [(.int (Int.ofNat (2 ^ N)))])) := by
  -- locals after `r := 1` and `i := 0`
  set Lr := locals.insert "r" (.int 1) with hLr
  set Lri := Lr.insert "i" (.int 0) with hLri
  have hLri_i : Lri.get? "i" = some (.int (Int.ofNat 0)) := by rw [hLri, store_get_self]; rfl
  have hLri_r : Lri.get? "r" = some (.int (Int.ofNat (2 ^ 0))) := by
    rw [hLri, store_get_ne _ _ (by decide), hLr, store_get_self]; rfl
  have hLri_n : Lri.get? "n" = some (.int (Int.ofNat N)) := by
    rw [hLri, store_get_ne _ _ (by decide), hLr, store_get_ne _ _ (by decide), hn]
  -- run the loop
  obtain ⟨L', hwhile, hL'r⟩ :=
    powLoopActCore (cfg := powConfig) (C := Pow.powContract) (evm := evm) N
      N 0 Lri (by omega) (by omega) hLri_i hLri_r hLri_n
  -- the body reads forward: require · require · let r:=1 · let i:=0 · while · return r
  exact ⟨L', ExecFuncBody.execBlockRet <|
    ABlock.start
      |>.requireStep (evalCallvalueEq_true hwv)
      |>.requireStep (evalReqN hn hN)
      |>.letStep (value := .int 1) (by simp only [evalExpr?]; rfl)
      |>.letStep (value := .int 0) (by simp only [evalExpr?]; rfl)
      |>.whileStep hwhile
      |>.returns (evalLocalVar hL'r)⟩

/-! ## The Stele body reverts (callvalue ≠ 0, or n ≥ 256) -/


/-- `n ≥ 256` (with zero call value) ⇒ `require(n < 256)` fails, body reverts. -/
theorem powBodyReverts_n (evm : EVM.State) (locals : Stele.Store) {N : ℕ}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) (hN : 256 ≤ N)
    (hn : locals.get? "n" = some (.int (Int.ofNat N))) :
    ExecTransitionBody fork powConfig Pow.powContract evm locals Pow.powTransition.body .reverted :=
  ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).requireRevert (by
      have h : ¬ (Int.ofNat N < (256 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
      show evalExpr? powConfig _ evm (.binary .lt (.var "n") (.intLit 256)) = .ok (.bool false)
      simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hn]
      rw [decide_eq_false h])

/-! ## ABI encoding of the `uint256` return value `2^n` -/


/-! ## The runtime-equivalence assembly -/

/-- The dispatched transition's `n`-store the decoder produces. -/
private def powCallargs (I : Ethereum.ExecutionEnv) : Stele.Store :=
  (∅ : Stele.Store).insert "n"
    (.int (Int.ofNat (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat))

/-- **`callvalue = 0` case**: split on calldata size and the selector to produce `.noMatch`,
    `.decodingFailed`, or a function-body result. -/
theorem powReEquiv_callvalueZero {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size) :
    runtimeRefinementFor fork powConfig Pow.powContract σ g.toUInt256 A I := by
  by_cases hsz4 : I.calldata.size < 4
  · -- short calldata ⇒ noMatch
    exact (powX_short hcode hwv hsz4).reEquivNoDispatch hcode (powDispatch.none_short hsz4)
  · rw [not_lt] at hsz4
    by_cases hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true
    · have hd : dispatchMsg Pow.powContract I.calldata = some Pow.powTransition := by
        rw [powDispatch.eq, if_pos hmatch]
      by_cases hsz36 : I.calldata.size < 36
      · -- decode fails ⇒ decodingFailed
        exact (powX_shortarg hcode hwv hsz4 hsz36 hmatch).reEquivDecodingFailed hcode hd
          (powDecode_none hsz36)
      · rw [not_lt] at hsz36
        by_cases hbig : 2 ^ 255 + 4 ≤ I.calldata.size
        · -- huge calldata: solc's signed `SLT(size−4,32)` reverts (decoder), Stele decode fails too
          exact (powX_hugearg hcode hwv hbig hsize hmatch).reEquivDecodingFailed hcode hd
            (powDecode_none_huge hbig)
        · rw [not_le] at hbig
          by_cases hn : (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat < 256
          · -- success: EVM returns 2^n, Stele body returns 2^n
            obtain ⟨L', hbody⟩ :=
              powBodyReturns (initState σ g A I) (powCallargs I)
                (by simp only [initState]; exact hwv) hn (by rw [powCallargs, store_get_self])
            exact (powX_success hcode hwv hsz36 hbig hmatch hn).reEquivExecution hcode hd
              (powDecode_n hsz36 hbig) hbody
              (returnEquiv_of_encode (uint256PowerOfTwoReturnEncoding hn))
          · -- n ≥ 256 ⇒ body reverts (execution)
            rw [not_lt] at hn
            exact (powX_nlarge hcode hwv hsz36 hbig hmatch hn).reEquivExecutionRevert hcode hd
              (powDecode_n hsz36 hbig)
              (powBodyReverts_n (initState σ g A I) (powCallargs I)
                (by simp only [initState]; exact hwv) hn (by rw [powCallargs, store_get_self]))
    · -- wrong selector ⇒ noMatch
      rw [Bool.not_eq_true] at hmatch
      exact (powX_nomatch hcode hwv hsz4 hsize hmatch).reEquivNoDispatch hcode
        (powDispatch.none_nomatch hmatch)

/-! ## (Kept pending cleanup) Pow's `Ξ`-success, exposed via `RDret.xiResult`.

Built when the plan was to reuse a verified callee's behavior in a caller proof.  The external-call
proof instead treats the sub-call as opaque (the caller has no runtime guarantee that the callee is
Pow), so this is **not** used by `Caller`; retained for now. -/
theorem powXiSuccess {σ A I} {g : Sat256}
    (hcode : I.code = powBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hsz255 : I.calldata.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hn : (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat < 256) :
    Ξ fork σ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ g.toUInt256 A I = .ok (.success (σ, g', A')
          (UInt256.toByteArray
            (UInt256.ofNat (2 ^ (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat)))) :=
  (powX_success hcode hwv hsz36 hsz255 hmatch hn).xiResult hcode

/-- **Runtime equivalence of `Pow.sol`'s `pow2` bytecode and its Stele specification.** -/
theorem powCorrect : runtimeRefinement powConfig powBytecode Pow.powContract := by
  refine ⟨fun fork _hfork σ g A I hcode hsize => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · exact powReEquiv_callvalueZero (g := Sat256.ofUInt256 g) hcode hwv hsize
  · -- callvalue ≠ 0: the non-payable guard reverts; the generic helper handles the Stele coupling
    exact (powX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivNonPayable hcode rfl rfl
      fun _ca => bodyReverts_nonPayable (by simp only [initState]; exact hwv)

/-! ## Constructor and full-contract equivalence -/

def powInitReturnMem : ByteArray :=
  (powInitcode).write 12 ByteArray.empty 0 290

theorem powBytecode_size : powBytecode.size = 290 := by
  decide +kernel

theorem powInitcode_runtime_window :
    (powInitcode).extract 12 (12 + 290) = powBytecode :=
  ByteArray.extract_append_eq_right (by decide +kernel) (by rw [powBytecode_size]; decide +kernel)

theorem powFinal_read :
    powInitReturnMem.readWithPadding 0 290 = powBytecode := by
  unfold powInitReturnMem
  rw [write0_read_back_from_gen powInitcode ByteArray.empty 12 290
    (by decide) (by rw [powInitcode, ByteArray.size_append, powBytecode_size]; decide +kernel)
    (by decide)]
  exact powInitcode_runtime_window

open powCreationBlocks in
/-- The initcode is one block over `powCreationBytecode ++ powBytecode`: `CODECOPY` the runtime
    (the tail) to memory 0 and `RETURN` it. -/
theorem powInitcodeRun {σ A I} {g : Sat256}
    (hcode : I.code = powInitcode) :
    RDret fork powInitcode g
      (initState σ g A I) σ
      powBytecode := by
  have r0 : RD fork powInitcode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r := powCreation_block_0 (by rd_stack) r0
  change RDret fork powInitcode g _ σ (powInitReturnMem.readWithPadding 0 290) at r
  rwa [powFinal_read] at r


/-- The creation/initcode bytecode refines the Stele constructor specification. -/
theorem powConstructorCorrect :
    typedConstructorRefinement powConfig powInitcode Pow.powContract (fun _ => powBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl (fun hcode => powInitcodeRun hcode)

/-- The full contract equivalence combines constructor/initcode and runtime equivalence. -/
theorem powContractCorrect :
    contractRefinement powConfig powInitcode Pow.powContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl (fun hcode => powInitcodeRun hcode) powCorrect

end Pow
