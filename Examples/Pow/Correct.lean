import Examples.Pow.Bytecode
import Examples.Pow.RuntimeBlocks
import Examples.Pow.Selectors
import Examples.Pow.Initcode
import Examples.Pow.InitcodeBlocks
import Examples.Pow.Spec
import Reasoning.SteleArithmetic
import Reasoning.ABIViews
import Reasoning.ABI
import Reasoning.EVMWord
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Constructor
import Reasoning.VyperImmutables

/-!
# Pow — refinement proof for `pow2(uint256 n)`

Every call (non-zero call value, short call data, wrong selector, short or huge argument area,
`n ≥ 256`, and the success path) is shown to refine the Stele spec.  The bytecode runs compose the
generated block summaries of `RuntimeBlocks.lean` (`scripts/generate_rd_blocks.py`); the `while`
loop is the generic `RD.whileLoop` over the summaries of its header (pc 117) and body (pc 126).
On the Stele side the loop is the `execWhile_var` rule.
-/

namespace Examples.Pow

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds holds_self)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Stele side -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `i < n` evaluates from the locals. -/
theorem evalLt {cfg : Config} {C : ContractDecl} {L imms : Stele.Store} {evm : Evm fork Meter}
    {a b : Int} (hi : L.get? "i" = some (.int a)) (hn : L.get? "n" = some (.int b)) :
    evalExpr? cfg { contract := C, locals := L, immutables := imms } evm
        (.binary .lt (.var "i") (.var "n")) = .ok (.bool (a < b)) := by
  simp only [evalExpr?, EvalResult.bind, bind, evalBinaryOp?, EvalResult.ofOption, hi, hn]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `r * 2` evaluates from the locals. -/
theorem evalMul2 {cfg : Config} {C : ContractDecl} {L imms : Stele.Store} {evm : Evm fork Meter}
    {a : Int} (hr : L.get? "r" = some (.int a)) :
    evalExpr? cfg { contract := C, locals := L, immutables := imms } evm
        (.binary .mul (.var "r") (.intLit 2)) = .ok (.int (a * 2)) := by
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hr]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `i + 1` evaluates from the locals. -/
theorem evalAdd1 {cfg : Config} {C : ContractDecl} {L imms : Stele.Store} {evm : Evm fork Meter}
    {a : Int} (hi : L.get? "i" = some (.int a)) :
    evalExpr? cfg { contract := C, locals := L, immutables := imms } evm
        (.binary .add (.var "i") (.intLit 1)) = .ok (.int (a + 1)) := by
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hi]

/-- The loop body of `pow2`. -/
def powLoopBody : List Stmt :=
  [ .letDecl "r" (some abiUInt256) (.binary .mul (.var "r") (.intLit 2)),
    .letDecl "i" (some abiUInt256) (.binary .add (.var "i") (.intLit 1)) ]

/-- The loop condition of `pow2`. -/
def powLoopCond : Expr := .binary .lt (.var "i") (.var "n")

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `require(n < 256)` passes when the argument is in range. -/
theorem evalReqN {cfg : Config} {C : ContractDecl} {L imms : Stele.Store} {evm : Evm fork Meter}
    {N : ℕ} (hn : L.get? "n" = some (.int (Int.ofNat N))) (hN : N < 256) :
    evalExpr? cfg { contract := C, locals := L, immutables := imms } evm
        (.binary .lt (.var "n") (.intLit 256)) = .ok (.bool true) := by
  have h : (Int.ofNat N < (256 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
  simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hn]
  rw [decide_eq_true h]

/-- **Stele-side loop core.**  With locals `i ↦ i`, `r ↦ 2^i`, `n ↦ N` and `i ≤ N`, the `while` runs
    (in unbounded `Int`) to an `.ok` state whose locals read `r ↦ 2^N`.  An instance of the generic
    `execWhile_var` rule (variant `N − i`, coupling invariant on the locals). -/
theorem powLoopActCore {cfg : Config} {C : ContractDecl} {imms : Stele.Store}
    {evm : Evm fork Meter} (N : ℕ) :
    ∀ (var i : ℕ) (L : Stele.Store),
      N - i = var → i ≤ N →
      L.get? "i" = some (.int (Int.ofNat i)) →
      L.get? "r" = some (.int (Int.ofNat (2 ^ i))) →
      L.get? "n" = some (.int (Int.ofNat N)) →
      ∃ L', ExecStmt fork cfg { contract := C, locals := L, immutables := imms } evm
              (.while powLoopCond powLoopBody)
              (.ok { contract := C, locals := L', immutables := imms } evm)
            ∧ L'.get? "r" = some (.int (Int.ofNat (2 ^ N))) := by
  -- variant-indexed invariant: `var` iterations left ⟺ a counter `i` with `N − i = var`
  let P : ℕ → Stele.Store → Prop := fun var L =>
    ∃ i, N - i = var ∧ i ≤ N ∧ L.get? "i" = some (.int (Int.ofNat i))
      ∧ L.get? "r" = some (.int (Int.ofNat (2 ^ i))) ∧ L.get? "n" = some (.int (Int.ofNat N))
  have hfalse : ∀ L, P 0 L →
      evalExpr? cfg { contract := C, locals := L, immutables := imms } evm powLoopCond =
        .ok (.bool false) := by
    rintro L ⟨i, hvar, hile, hi, _, hn⟩
    rw [powLoopCond, evalLt hi hn,
        decide_eq_false (by simp only [Int.ofNat_eq_natCast, Nat.cast_lt]; omega)]
  have htrue : ∀ v L, P (v + 1) L →
      evalExpr? cfg { contract := C, locals := L, immutables := imms } evm powLoopCond =
        .ok (.bool true) := by
    rintro v L ⟨i, hvar, hile, hi, _, hn⟩
    rw [powLoopCond, evalLt hi hn,
        decide_eq_true (by simp only [Int.ofNat_eq_natCast, Nat.cast_lt]; omega)]
  have hstep : ∀ v L, P (v + 1) L →
      ∃ L', ExecBlock fork cfg { contract := C, locals := L, immutables := imms } evm powLoopBody
              (.ok { contract := C, locals := L', immutables := imms } evm) ∧ P v L' := by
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
    · show evalExpr? cfg { contract := C, locals := L1, immutables := imms } evm
          (.binary .add (.var "i") (.intLit 1)) = .ok (.int (Int.ofNat i + 1))
      rw [evalAdd1 (by rw [hL1, store_get_ne _ _ (by decide), hi])]
  intro var i L hvar hile hi hr hn
  obtain ⟨L', hwhile, j, hj, hjN, _, hjr, _⟩ :=
    execWhile_var P hfalse htrue hstep var L ⟨i, hvar, hile, hi, hr, hn⟩
  exact ⟨L', hwhile, by rw [hjr, show j = N by omega]⟩

/-- **The Stele body computes `2^n`.**  With zero call value, `n < 256`, and the decoded argument
    `n ↦ N` in the locals, `pow2`'s body runs to `return (2^N)` (unbounded `Int`). -/
theorem powBodyReturns {imms : Stele.Store} (evm : Evm fork Meter) (locals : Stele.Store) {N : ℕ}
    (hwv : evm.message.value = 0) (hN : N < 256)
    (hn : locals.get? "n" = some (.int (Int.ofNat N))) :
    ∃ L', ExecTransitionBody fork powConfig Pow.powContract evm locals Pow.powTransition.body
            (.returned { contract := Pow.powContract, locals := L', immutables := imms } evm
              (some [(.int (Int.ofNat (2 ^ N)))])) imms := by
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
    powLoopActCore (cfg := powConfig) (C := Pow.powContract) (imms := imms) (evm := evm) N
      N 0 Lri (by omega) (by omega) hLri_i hLri_r hLri_n
  -- the body reads forward: require · require · let r:=1 · let i:=0 · while · return r
  exact ⟨L', ExecFuncBody.execBlockRet <|
    ABlock.start
      |>.requireStep (evalCallvalueEq_true hwv)
      |>.requireStep (evalReqN hn hN)
      |>.letStep (value := .int 1) (by simp only [evalExpr?]; rfl)
      |>.letStep (value := .int 0) (by simp only [evalExpr?]; rfl)
      |>.whileStep hwhile
      |>.returns (by simp only [evalExpr?, EvalResult.ofOption, hL'r])⟩

/-- `n ≥ 256` (with zero call value) ⇒ `require(n < 256)` fails, body reverts. -/
theorem powBodyReverts_n {imms : Stele.Store} (evm : Evm fork Meter) (locals : Stele.Store)
    {N : ℕ} (hwv : evm.message.value = 0) (hN : 256 ≤ N)
    (hn : locals.get? "n" = some (.int (Int.ofNat N))) :
    ExecTransitionBody fork powConfig Pow.powContract evm locals Pow.powTransition.body .reverted
      imms :=
  ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).requireRevert (by
      have h : ¬ (Int.ofNat N < (256 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
      show evalExpr? powConfig _ evm (.binary .lt (.var "n") (.intLit 256)) = .ok (.bool false)
      simp only [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, EvalResult.ofOption, hn]
      rw [decide_eq_false h])

end Stele

/-- Single-selector dispatch bundle (via `powSelectorBytes`): `.eq` is the 4-byte calldata-prefix
    comparison, `.none_short` / `.none_nomatch` the no-dispatch cases. -/
theorem powDispatch :
    SingleSelectorDispatch Pow.powContract Pow.powTransition ⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ :=
  singleSelectorDispatch rfl rfl powSelectorBytes rfl

/-- `powContract` has exactly one transition, so any successful dispatch yields it. -/
theorem powDispatch_unique {cd : ByteArray} {t : TransitionDecl}
    (h : dispatchMsg Pow.powContract cd = some t) : t = Pow.powTransition :=
  dispatch_unique rfl rfl h

/-- **Calldata decode for `pow2(uint256 n)`.**  With at least 36 bytes of calldata, decoding
    succeeds, binding `n` to the EVM's `CALLDATALOAD 4` value. -/
theorem powDecode_n {cd : ByteArray} (hsz : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4) :
    decodeCalldata (Pow.powTransition.params.map Param.name)
        (transitionSignature Pow.powTransition).paramTypes cd
      = some ((∅ : Stele.Store).insert "n" (.int (Int.ofNat (calldataWord cd 4).toNat))) :=
  decodeCalldata_uint256_ok (x := "n") hsz hbig

/-- **Calldata decode fails** when `size < 36`: the `uint256` argument can't be read. -/
theorem powDecode_none {cd : ByteArray} (hsz36 : cd.size < 36) :
    decodeCalldata (Pow.powTransition.params.map Param.name)
        (transitionSignature Pow.powTransition).paramTypes cd = none :=
  decodeCalldata_uint256_none_short (x := "n") hsz36

/-- **Calldata decode fails** when `2^255 + 4 ≤ size`: solc's **signed** length check
    `SLT(size − 4, 32)` reverts, and the spec's decoder rejects the same calldata. -/
theorem powDecode_none_huge {cd : ByteArray} (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (Pow.powTransition.params.map Param.name)
        (transitionSignature Pow.powTransition).paramTypes cd = none :=
  decodeCalldata_uint256_none_huge (x := "n") hbig

/-- The arm's `EQ` against the selector word is Stele's 4-byte comparison. -/
theorem powEvmSelector (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (0x442b7ffb : U256) (solcSelectorWord msg) =
      if ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := ⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩) rfl

/-- The decoder's length word: solc computes `end − head` as `(4 + (size − 4)) − 4`. -/
theorem powLenWord (s : U256) : ((4 : U256) + (s - 4)) - 4 = sub s 4 := by
  rw [sub_eq_sub]; bv_omega

/-! ## The bytecode runs -/

section Runs

open RuntimeBlocks

/-- **The `pow2` loop** (header pc 117, exit pc 142) as an instance of `RD.whileLoop`, by induction
    on the variant `n − i`: from `i :: r :: slot :: n :: R` with `r = 2^i` and `i ≤ n < 256`, it
    reaches the exit with `n :: 2^n :: slot :: n :: R`.  The exit is the header's taken `JUMPI`; an
    iteration is the header's fall-through and the body (`r *= 2; i += 1`, jump back). -/
theorem powLoop (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
    {mem rdata : ByteArray} {st : TransactionState} {slot n : U256} {R : List U256}
    (hn : n.toNat < 256) (hR : R.length + 6 ≤ 1024) :
    ∀ (var : ℕ) (i r : U256) (C : ℕ),
      n.toNat - i.toNat = var → r.toNat = 2 ^ i.toNat → i.toNat ≤ n.toNat →
      RD fork powBytecode msg g e0 117 (i :: r :: slot :: n :: R) mem rdata st C →
      ∃ C', RD fork powBytecode msg g e0 142
        (n :: BitVec.ofNat 256 (2 ^ n.toNat) :: slot :: n :: R) mem rdata st C' := by
  intro var i r C hvar hinv hile h
  refine RD.whileLoop (α := U256 × U256) 117 142
    (fun m ir => n.toNat - ir.1.toNat = m ∧ ir.2.toNat = 2 ^ ir.1.toNat ∧ ir.1.toNat ≤ n.toNat)
    (fun ir => ir.1 :: ir.2 :: slot :: n :: R)
    (n :: BitVec.ofNat 256 (2 ^ n.toNat) :: slot :: n :: R)
    ?hexit ?hbody var (i, r) ⟨hvar, hinv, hile⟩ C h
  case hexit =>
    -- variant `0` (`i = n`): the guard's `JUMPI` is taken to the exit
    rintro ⟨i, r⟩ ⟨hvar, hinv, hile⟩ C h
    dsimp only at hvar hinv hile h
    have hin : i.toNat = n.toNat := by omega
    have hieqn : i = n := BitVec.eq_of_toNat_eq hin
    have hreq : r = BitVec.ofNat 256 (2 ^ n.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [hinv, hin, ofNat_pow_toNat hn])
    have rd := pow_block_117_taken hF (by rd_ov)
      (by rw [ult_zero (by omega), isZero_zero]; decide) h
    rw [hieqn, hreq] at rd
    exact ⟨_, rd⟩
  case hbody =>
    -- variant `v+1` (`i < n`): guard not taken, `r *= 2; i += 1`, back to the header
    rintro v ⟨i, r⟩ ⟨hvar, hinv, hile⟩ C h
    dsimp only at hvar hinv hile h
    have hilt : i.toNat < n.toNat := by omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := add1_toNat (lt_size_of_lt256 (by omega))
    have hr2 : (r * 2).toNat = 2 * r.toNat := mul2_toNat (by
      rw [hinv, show 2 * 2 ^ i.toNat = 2 ^ (i.toNat + 1) from by rw [pow_succ]; ring]
      exact pow_lt_size (by omega))
    have rd := pow_block_126 hF (by rd_ov)
      (pow_block_117_fallthrough hF (by rd_ov) (by rw [ult_one hilt]; decide) h)
    exact ⟨(i + 1, r * 2), _,
      ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hr2, hi1, hinv, pow_succ]; ring,
        by dsimp only; rw [hi1]; omega⟩, rd⟩

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem powX_callvalue_ne (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  pow_block_12 hF (by rd_ov)
    (pow_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: the guard jumps to pc 15, the free pointer stored. -/
theorem powGuard (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork powBytecode msg g (startFrame msg state substate g) 15 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, pow_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState hcode hg)⟩

/-- `callvalue = 0`, `calldatasize < 4`: the size check reverts. -/
theorem powX_short (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := powGuard hF (state := state) (substate := substate) hcode hg hwv
  pow_block_41 hF (by rd_ov) (pow_block_15_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

/-- `callvalue = 0` with a selector: past the size check, at the selector load (pc 25). -/
theorem powAtSelector (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork powBytecode msg g (startFrame msg state substate g) 25 [] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := powGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, pow_block_15_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

/-- A wrong selector: the arm is not taken and the fallthrough reverts. -/
theorem powX_nomatch (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := powAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  pow_block_41 hF (by rd_ov)
    (pow_block_25_fallthrough hF (by rd_ov)
      ((powEvmSelector msg hsz).trans (by rw [hmatch]; rfl)) h)

/-- **The dispatcher (match path)**: the arm jumps to the function body at pc 45 with the selector
    word on the stack. -/
theorem powX_disp (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    ∃ C, RD fork powBytecode msg g (startFrame msg state substate g) 45 [solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := powAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  ⟨_, pow_block_25_taken hF (by rd_ov)
    (ne_of_eq_of_ne (powEvmSelector msg hsz) (by rw [hmatch]; decide)) h⟩

/-- **The decoder's call setup** (pc 45 → 207): the length check's operands on the stack. -/
theorem powX_decodeToCf (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    ∃ C, RD fork powBytecode msg g (startFrame msg state substate g) 207
      [4, 4 + (BitVec.ofNat 256 msg.data.size - 4), 66, 71, solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := powX_disp hF (state := state) (substate := substate) hcode hg hwv hsz hsize hmatch
  ⟨_, pow_block_45 hF (by rd_ov) h⟩

/-- The argument area is short or huge: the decoder's signed length check reverts. -/
theorem powX_badLen (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := powX_decodeToCf hF (state := state) (substate := substate) hcode hg hwv hsz hsize
    hmatch
  pow_block_152 hF (by rd_ov) (pow_block_220 hF (by rd_ov)
    (pow_block_207_fallthrough hF (by rd_ov) (by rw [powLenWord, hslt]; decide) h))

/-- `4 ≤ calldatasize < 36`: the argument is missing and the decoder reverts. -/
theorem powX_shortarg (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz4 : 4 ≤ msg.data.size) (hsz36 : msg.data.size < 36)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    RDrev fork msg (startFrame msg state substate g) :=
  powX_badLen hF hcode hg hwv hsz4 (by omega) hmatch
    (solcDecodeLenCheckShort_4_32 hsz4 hsz36 (by omega))

/-- `calldatasize ≥ 2^255 + 4`: `size − 4` is a negative word and the decoder reverts. -/
theorem powX_hugearg (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hbig : 2 ^ 255 + 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    RDrev fork msg (startFrame msg state substate g) :=
  powX_badLen hF hcode hg hwv (by omega) hsize hmatch (solcDecodeLenCheckHuge_4_32 hbig hsize)

/-- **Decoded** (pc 45 → 93): the decoder validated the argument and returned it to the body,
    which is at `require(n < 256)`. -/
theorem powX_decoded (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    ∃ C, RD fork powBytecode msg g (startFrame msg state substate g) 93
      [calldataWord msg.data 4, 71, solcSelectorWord msg] solcFreePtrMem .empty state C := by
  have hsize : msg.data.size < 2 ^ 256 := by omega
  obtain ⟨_, h207⟩ := powX_decodeToCf hF (state := state) (substate := substate) hcode hg hwv
    (by omega) hsize hmatch
  have h228 := pow_block_207_taken hF (by rd_ov)
    (by rw [powLenWord, solcDecodeLenCheckOk_4_32 hsz36 hbig hsize, isZero_zero]; decide) h207
  have h187 := pow_block_228 hF (by rd_ov) h228
  dsimp only [pow_block_228_stack] at h187
  rw [show (4 : U256) + 0 = 4 from rfl] at h187
  have h165 := pow_block_187 hF (by rd_ov) h187
  have h156 := pow_block_165 hF (by rd_ov) h165
  have h174 := pow_block_156 hF (by rd_ov) (by jump_dest) h156
  have h184 := pow_block_174_taken hF (by rd_ov) (by rw [uInt256_eq_self]; decide) h174
  have h201 := pow_block_184 hF (by jump_dest) h184
  have h241 := pow_block_201 hF (by jump_dest) h201
  have h66 := pow_block_241 hF (by jump_dest) h241
  exact ⟨_, pow_block_66 hF (by rd_ov) h66⟩

/-- `n ≥ 256`: dispatch and decode succeed, then `require(n < 256)` reverts. -/
theorem powX_nlarge (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true)
    (hn : 256 ≤ (calldataWord msg.data 4).toNat) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := powX_decoded hF (state := state) (substate := substate) hcode hg hwv hsz36 hbig
    hmatch
  pow_block_104 hF (by rd_ov) (pow_block_93_fallthrough hF (by rd_ov) (ult_zero hn) h)

omit hF in
/-- The memory `pow2` returns from: the result word at the free pointer `128`. -/
theorem powReturnMem (v : U256) :
    writeWord solcFreePtrMem (128 + 0) v = solcReturnMem v := rfl

/-- **The success path**: `pow2(n)` with `n < 256` returns the word `2^n`, the state untouched. -/
theorem powX_success (hcode : msg.code = powBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4) = true)
    (hn : (calldataWord msg.data 4).toNat < 256) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (BitVec.ofNat 256 (2 ^ (calldataWord msg.data 4).toNat))) := by
  obtain ⟨_, h93⟩ := powX_decoded hF (state := state) (substate := substate) hcode hg hwv hsz36
    hbig hmatch
  have h107 := pow_block_93_taken hF (by rd_ov) (by rw [ult_one hn]; decide) h93
  have h117 := pow_block_107 hF (by rd_ov) h107
  obtain ⟨_, h142⟩ := powLoop hF hn (by rd_ov) _ 0 1 _ rfl (by decide) (by simp) h117
  -- the loop exit returns `2^n` to the encoder, which stores it at the free pointer and returns it
  have h71 := pow_block_142 hF (by rd_ov) (by jump_dest) h142
  have h265 := pow_block_71 hF (by rd_ov) solcFreePtrMem_holds64 h71
  have h250 := pow_block_265 hF (by rd_ov) h265
  have h156 := pow_block_250 hF (by rd_ov) h250
  have h259 := pow_block_156 hF (by rd_ov) (by jump_dest) h156
  have h284 := pow_block_259 hF (by rd_ov) (by jump_dest) h259
  have h84 := pow_block_284 hF (by jump_dest) h284
  rw [pow_block_259_memory, powReturnMem] at h84
  exact pow_block_84 hF (by rd_ov) (solcReturnMem_holds64 _) (solcReturnMem_holds128 _)
    (by rw [size_wordBytes]; decide) h84

end Runs

/-! ## Refinement -/

/-- The decoded argument store. -/
private def powCallargs (cd : ByteArray) : Stele.Store :=
  (∅ : Stele.Store).insert "n" (.int (Int.ofNat (calldataWord cd 4).toNat))

/-- **`callvalue = 0`**: split on calldata size and the selector to produce `.noMatch`,
    `.decodingFailed`, or a function-body result. -/
theorem powReEquiv_callvalueZero {msg : Message fork} {state : TransactionState}
    {substate : Substate} {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}
    (hF : Fork.dencun ≤ fork) (hcode : msg.code = powBytecode) (hwv : msg.value = 0)
    (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork powConfig Pow.powContract msg state substate g held := by
  have hg : g ≤ msg.gas := held
  by_cases hsz4 : msg.data.size < 4
  · exact (powX_short hF hcode hg hwv hsz4).reEquivNoDispatch (powDispatch.none_short hsz4)
  · rw [Nat.not_lt] at hsz4
    cases hmatch : ((⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ : ByteArray) == msg.data.extract 0 4)
    · exact (powX_nomatch hF hcode hg hwv hsz4 hsize hmatch).reEquivNoDispatch
        (powDispatch.none_nomatch hmatch)
    · have hd : dispatchMsg Pow.powContract msg.data = some Pow.powTransition := by
        rw [powDispatch.eq, hmatch]; rfl
      by_cases hsz36 : msg.data.size < 36
      · exact (powX_shortarg hF hcode hg hwv hsz4 hsz36 hmatch).reEquivDecodingFailed hd
          (powDecode_none hsz36)
      · rw [Nat.not_lt] at hsz36
        by_cases hbig : 2 ^ 255 + 4 ≤ msg.data.size
        · exact (powX_hugearg hF hcode hg hwv hbig hsize hmatch).reEquivDecodingFailed hd
            (powDecode_none_huge hbig)
        · rw [Nat.not_le] at hbig
          by_cases hn : (calldataWord msg.data 4).toNat < 256
          · obtain ⟨L', hbody⟩ :=
              powBodyReturns (imms := ∅) (startFrame msg state substate g) (powCallargs msg.data)
                hwv hn (by rw [powCallargs, store_get_self])
            exact (powX_success hF hcode hg hwv hsz36 hbig hmatch hn).reEquivExecution hd
              (powDecode_n hsz36 hbig) hbody
              (returnEquiv_of_encode (uint256PowerOfTwoReturnEncoding hn))
          · rw [Nat.not_lt] at hn
            exact (powX_nlarge hF hcode hg hwv hsz36 hbig hmatch hn).reEquivExecutionRevert hd
              (powDecode_n hsz36 hbig)
              (powBodyReverts_n (startFrame msg state substate g) (powCallargs msg.data) hwv hn
                (by rw [powCallargs, store_get_self]))

/-- Every message to `powBytecode` at the meter `Nat` refines the spec. -/
theorem powReEquiv {msg : Message fork} {state : TransactionState} {substate : Substate}
    {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas} (hF : Fork.dencun ≤ fork)
    (hcode : msg.code = powBytecode) (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork powConfig Pow.powContract msg state substate g held := by
  by_cases hwv : msg.value = 0
  · exact powReEquiv_callvalueZero hF hcode hwv hsize
  · exact (powX_callvalue_ne hF hcode held hwv).reEquivNonPayable (htr := rfl)
      (hbody := fun _ => bodyReverts_nonPayable hwv)

/-- **Runtime refinement of `Pow.sol`'s `pow2` bytecode**, at every supported fork, at the meter
    `Nat`. -/
theorem powCorrect : runtimeRefinementNat powConfig powBytecode Pow.powContract :=
  runtimeRefinementNatOn.intro fun _ hfork _ _ _ _ _ hcode hsize => powReEquiv hfork hcode hsize

/-! ## Constructor and whole contract -/

/-- The runtime code sits in the initcode at offset 12. -/
theorem powInitcode_holds12 : Holds powInitcode 12 powBytecode :=
  Reasoning.VyperImmutables.holds_append_right (off := 0) (holds_self _)

/-- The initcode copies the runtime code to memory and returns it (the generated summary
    `powInit_block_0`). -/
theorem powInitcodeRun (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
    {substate : Substate} {g : Nat} (hcode : msg.code = powInitcode) (hg : g ≤ msg.gas) :
    RDret fork msg (startFrame msg state substate g) state powBytecode :=
  InitcodeBlocks.powInit_block_0 hF (by rd_ov)
    (Reasoning.VyperImmutables.holds_copy (off := 0) (by decide +kernel) (by decide)
      powInitcode_holds12 (by decide +kernel))
    (by decide +kernel) (RD.initState (state := state) (substate := substate) hcode hg)

/-- The initcode refines the (empty) constructor. -/
theorem powConstructorCorrect :
    typedConstructorRefinementNat powConfig powInitcode Pow.powContract (fun _ => powBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl
    fun _ _ _ _ hfork hcode hg => powInitcodeRun hfork hcode hg

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime code it
    deploys. -/
theorem powContractCorrect : contractRefinementNat powConfig powInitcode Pow.powContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl
    (fun _ _ _ _ hfork hcode hg => powInitcodeRun hfork hcode hg) powCorrect

end Examples.Pow
