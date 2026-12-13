import Examples.Reuse.Bytecode
import Examples.Reuse.RuntimeBlocks
import Examples.Reuse.Selectors
import Examples.Reuse.Initcode
import Examples.Reuse.InitcodeBlocks
import Examples.Reuse.Spec
import Reasoning.ABIViews
import Reasoning.ABI
import Reasoning.EVMWord
import Reasoning.WordArithmetic
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Storage
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Constructor
import Reasoning.VyperImmutables

/-!
# Reuse — correctness

The deployed (optimizer-on) runtime bytecode of `C` refines its Stele spec (`Reuse.cContract`) under
`cConfig`, and so does the whole contract (empty constructor plus runtime).

The point of this example is the **internal-call reuse** scenario: `f` is a public function (its own
external ABI entry) that `g` calls internally.  solc emits `f`'s body once as a shared routine
(pc 102, checked `v * 2` then checked `+ 1`), so the proof has a single routine lemma for that body
(`cFRoutine` / `cFRoutine_overflow`) and applies it at *both* the external entry (`f`, return
address 67) and the internal call inside `g` (return address 134) — without re-unfolding `f`'s body.
See `C.sol` for the compiled-shape evidence.

The bytecode runs compose the generated block summaries of `RuntimeBlocks.lean`
(`scripts/generate_rd_blocks.py`).  The one hand-stepped segment is `g`'s `SSTORE` in static mode
(`cX_g_static`): the generated summary of block 134 covers only the non-static `SSTORE`.
-/

namespace Examples.Reuse

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds holds_self)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Dispatch and decoding -/

/-- `f`'s selector bytes `0xb3de648b`. -/
abbrev cFSel : ByteArray := ⟨#[0xb3, 0xde, 0x64, 0x8b]⟩

/-- `g`'s selector bytes `0xe420264a`. -/
abbrev cGSel : ByteArray := ⟨#[0xe4, 0x20, 0x26, 0x4a]⟩

theorem cDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg Reuse.cContract cd = none := by
  rw [dispatchMsg_eq_dispatchList Reuse.cContract cd]
  exact dispatchList_none_short _ (by
    intro t ht
    simp only [Reuse.cContract, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [selectorOf, cFSelectorBytes]; rfl
    · rw [selectorOf, cGSelectorBytes]; rfl) h

theorem cDispatch_none_nomatch {cd : ByteArray} (hf : (cFSel == cd.extract 0 4) = false)
    (hg : (cGSel == cd.extract 0 4) = false) :
    dispatchMsg Reuse.cContract cd = none := by
  refine dispatchMsg_none_of_all_ne (h := fun t ht => ?_)
  simp only [Reuse.cContract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, cFSelectorBytes]; exact hf
  · rw [selectorOf, cGSelectorBytes]; exact hg

theorem cDispatch_f {cd : ByteArray} (hsel : (cFSel == cd.extract 0 4) = true) :
    dispatchMsg Reuse.cContract cd = some Reuse.fTransition := by
  apply dispatchMsg_eq_some_of_split (pre := []) (post := [Reuse.gTransition]) (htr := rfl)
  · intro t ht; cases ht
  · rw [selectorOf, cFSelectorBytes]; exact hsel

theorem cDispatch_g {cd : ByteArray} (hf : (cFSel == cd.extract 0 4) = false)
    (hg : (cGSel == cd.extract 0 4) = true) :
    dispatchMsg Reuse.cContract cd = some Reuse.gTransition := by
  apply dispatchMsg_eq_some_of_split (pre := [Reuse.fTransition]) (post := []) (htr := rfl)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    rw [selectorOf, cFSelectorBytes]; exact hf
  · rw [selectorOf, cGSelectorBytes]; exact hg

/-- The decoded argument store of `f(uint256 v)` and `g(uint256 v)`. -/
abbrev cArgStore (cd : ByteArray) : Stele.Store :=
  (∅ : Stele.Store).insert "v" (.int (Int.ofNat (calldataWord cd 4).toNat))

/-- With at least 36 bytes of calldata (and no huge length), `v` decodes to `CALLDATALOAD 4`. -/
theorem cDecode_ok {t : TransitionDecl} (ht : t = Reuse.fTransition ∨ t = Reuse.gTransition)
    {cd : ByteArray} (hsz : 36 ≤ cd.size) (hbig : cd.size < 2 ^ 255 + 4) :
    decodeCalldata (t.params.map Param.name) (transitionSignature t).paramTypes cd
      = some (cArgStore cd) := by
  rcases ht with rfl | rfl <;> exact decodeCalldata_uint256_ok (x := "v") hsz hbig

theorem cDecode_none_short {t : TransitionDecl}
    (ht : t = Reuse.fTransition ∨ t = Reuse.gTransition) {cd : ByteArray} (hsz : cd.size < 36) :
    decodeCalldata (t.params.map Param.name) (transitionSignature t).paramTypes cd = none := by
  rcases ht with rfl | rfl <;> exact decodeCalldata_uint256_none_short (x := "v") hsz

theorem cDecode_none_huge {t : TransitionDecl}
    (ht : t = Reuse.fTransition ∨ t = Reuse.gTransition) {cd : ByteArray}
    (hbig : 2 ^ 255 + 4 ≤ cd.size) :
    decodeCalldata (t.params.map Param.name) (transitionSignature t).paramTypes cd = none := by
  rcases ht with rfl | rfl <;> exact decodeCalldata_uint256_none_huge (x := "v") hbig

/-- The `f` arm's `EQ` against the selector word is Stele's 4-byte comparison. -/
theorem cFEvmSelector (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (3017696395 : U256) (solcSelectorWord msg) =
      if (cFSel == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := cFSel) rfl

/-- The `g` arm's `EQ` against the selector word is Stele's 4-byte comparison. -/
theorem cGEvmSelector (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (3827312202 : U256) (solcSelectorWord msg) =
      if (cGSel == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := cGSel) rfl

/-! ## Stele side -/

section Stele

/-- The word the shared `f` routine computes: `v * 2 + 1`. -/
abbrev cFResult (v : U256) : U256 := v * 2 + 1

theorem cFResult_toNat {v : U256} (hbound : 2 * v.toNat + 1 < 2 ^ 256) :
    (cFResult v).toNat = 2 * v.toNat + 1 := by
  rw [cFResult, add1_toNat (by rw [mul2_toNat (by omega)]; omega), mul2_toNat (by omega)]

/-- `f`'s range-checked return expression evaluates to the routine's word. -/
theorem cEvalFReturn_ok {L imms : Stele.Store} {evm : Evm fork Nat} {v : U256}
    (hv : L.get? "v" = some (.int (Int.ofNat v.toNat))) (hbound : 2 * v.toNat + 1 < 2 ^ 256) :
    evalExpr? cConfig { contract := Reuse.cContract, locals := L, immutables := imms } evm
      (.inRange Reuse.uint256Int
        (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1))) =
      .ok (.int (Int.ofNat (cFResult v).toNat)) := by
  have he : Int.ofNat v.toNat * 2 + 1 = Int.ofNat (cFResult v).toNat := by
    rw [cFResult_toNat hbound]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hlt : ¬ (Int.ofNat v.toNat * 2 + 1 < 0 ∨ Int.ofNat v.toNat * 2 + 1 ≥ (2 : Int) ^ 256) := by
    rw [he]; simp only [Int.ofNat_eq_natCast]
    have := (cFResult v).isLt; omega
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure, hv, evalBinaryOp?,
    Reuse.uint256Int]
  rw [ite_eq_right (by simpa using hlt), he]

/-- `f`'s range check fails when `v * 2 + 1` does not fit 256 bits. -/
theorem cEvalFReturn_revert {L imms : Stele.Store} {evm : Evm fork Nat} {v : U256}
    (hv : L.get? "v" = some (.int (Int.ofNat v.toNat))) (hover : 2 ^ 256 ≤ 2 * v.toNat + 1) :
    evalExpr? cConfig { contract := Reuse.cContract, locals := L, immutables := imms } evm
      (.inRange Reuse.uint256Int
        (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1))) = .revert := by
  have hge : Int.ofNat v.toNat * 2 + 1 ≥ (2 : Int) ^ 256 := by
    simp only [Int.ofNat_eq_natCast]; omega
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure, hv, evalBinaryOp?,
    Reuse.uint256Int]
  rw [ite_eq_left (by simp; omega)]

/-- `f`'s body returns `v * 2 + 1`. -/
theorem cFBodyReturns {L imms : Stele.Store} (evm : Evm fork Nat) {v : U256}
    (hwv : evm.message.value = 0) (hv : L.get? "v" = some (.int (Int.ofNat v.toNat)))
    (hbound : 2 * v.toNat + 1 < 2 ^ 256) :
    ExecTransitionBody fork cConfig Reuse.cContract evm L Reuse.fTransition.body
      (.returned { contract := Reuse.cContract, locals := L, immutables := imms } evm
        (some [.int (Int.ofNat (cFResult v).toNat)])) imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).returns (cEvalFReturn_ok hv hbound)

/-- `f`'s body reverts on overflow. -/
theorem cFBodyReverts_overflow {L imms : Stele.Store} (evm : Evm fork Nat) {v : U256}
    (hwv : evm.message.value = 0) (hv : L.get? "v" = some (.int (Int.ofNat v.toNat)))
    (hover : 2 ^ 256 ≤ 2 * v.toNat + 1) :
    ExecTransitionBody fork cConfig Reuse.cContract evm L Reuse.fTransition.body .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).run
      (ExecBlock.consRevert (ExecStmt.returnRevert (by
        simp [evalExprs?, cEvalFReturn_revert (imms := imms) (evm := evm) hv hover,
          EvalResult.bind, bind, pure])))

/-- `g`'s internal call `r := f(v)` returns `v * 2 + 1` into `r`. -/
theorem cGInternalCall {imms : Stele.Store} (evm : Evm fork Nat) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hbound : 2 * (calldataWord cd 4).toNat + 1 < 2 ^ 256) :
    ExecStmt fork cConfig { contract := Reuse.cContract, locals := cArgStore cd, immutables := imms }
      evm (.internalCall "f" [.var "v"] "r")
      (.ok { contract := Reuse.cContract
             locals := (cArgStore cd).insert "r"
               (.int (Int.ofNat (cFResult (calldataWord cd 4)).toNat))
             immutables := imms } evm) :=
  internalCallTransitionReturn (callee := Reuse.fTransition) (locals := cArgStore cd)
    (argVals := [.int (Int.ofNat (calldataWord cd 4).toNat)])
    (by simp only [evalExprs?, evalExpr?, EvalResult.ofOption, store_get_self, EvalResult.bind,
      bind, pure])
    rfl rfl (cFBodyReturns evm hwv (store_get_self _ _ _) hbound)

/-- `s = r` writes the routine's word to slot 0. -/
theorem cAssignS {imms : Stele.Store} (evm : Evm fork Nat) (cd : ByteArray) (w : U256) :
    assignStorageRef? cConfig
        { contract := Reuse.cContract
          locals := (cArgStore cd).insert "r" (.int (Int.ofNat w.toNat))
          immutables := imms } evm .storage Reuse.sRef (.int (Int.ofNat w.toNat)) =
      .ok ({ contract := Reuse.cContract
             locals := (cArgStore cd).insert "r" (.int (Int.ofNat w.toNat))
             immutables := imms },
           setOwnStorage evm ((ownStorage evm).store 0 w)) := by
  refine assignStorageRef_storage_scalar (er := { base := "s", steps := [] })
    (layout := cStorageLayout) (loc := uint256Loc 0)
    (ty := .elem (.int Reuse.uint256Int)) ?_ ?_ ?_ rfl rfl (Or.inl ⟨_, rfl⟩) ?_
  · simp [Reuse.sRef]
  · simp [evalStorageRef, Reuse.sRef, bind, EvalResult.bind, pure]
  · simp [storageTypeAt?, Reuse.cContract]
  · rw [storageLocStore_uint256]; rfl

/-- `g`'s body: `r := f(v)` then `s = r`. -/
theorem cGBodyReturns {imms : Stele.Store} (evm : Evm fork Nat) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hbound : 2 * (calldataWord cd 4).toNat + 1 < 2 ^ 256)
    (hstatic : evm.message.isStatic = false) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore cd) Reuse.gTransition.body
      (.returned { contract := Reuse.cContract
                   locals := (cArgStore cd).insert "r"
                     (.int (Int.ofNat (cFResult (calldataWord cd 4)).toNat))
                   immutables := imms }
        (setOwnStorage evm ((ownStorage evm).store 0 (cFResult (calldataWord cd 4)))) none)
      imms :=
  ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (cGInternalCall evm cd hwv hbound) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hstatic)
      (by simp only [evalExpr?, EvalResult.ofOption, store_get_self]) (cAssignS evm cd _))
      ExecBlock.nil

/-- Static mode: `g` halts at its storage write. -/
theorem cGBodyStatic {imms : Stele.Store} (evm : Evm fork Nat) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hbound : 2 * (calldataWord cd 4).toNat + 1 < 2 ^ 256)
    (hstatic : evm.message.isStatic = true) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore cd) Reuse.gTransition.body
      .staticViolation imms :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal (cGInternalCall evm cd hwv hbound) <|
    ExecBlock.consStatic (ExecStmt.assignStatic
      (by simp only [evalExpr?, EvalResult.ofOption, store_get_self]) (cAssignS evm cd _) hstatic)

/-- `g`'s body reverts when the internal call to `f` overflows. -/
theorem cGBodyReverts_overflow {imms : Stele.Store} (evm : Evm fork Nat) (cd : ByteArray)
    (hwv : evm.message.value = 0) (hover : 2 ^ 256 ≤ 2 * (calldataWord cd 4).toNat + 1) :
    ExecTransitionBody fork cConfig Reuse.cContract evm (cArgStore cd) Reuse.gTransition.body
      .reverted imms :=
  ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consRevert <|
      internalCallTransitionRevert
        (caller := { contract := Reuse.cContract, locals := cArgStore cd, immutables := imms })
        (callee := Reuse.fTransition) (locals := cArgStore cd)
        (argVals := [.int (Int.ofNat (calldataWord cd 4).toNat)])
        (by simp only [evalExprs?, evalExpr?, EvalResult.ofOption, store_get_self,
          EvalResult.bind, bind, pure])
        rfl rfl (cFBodyReverts_overflow evm hwv (store_get_self _ _ _) hover)

end Stele

/-! ## The bytecode runs -/

section Runs

open RuntimeBlocks

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {mem rdata : ByteArray} {st : TransactionState}
include hF

/-- **The shared `f` routine** (pc 102): checked `v * 2`, then checked `+ 1`, then a jump to the
    return address `ret`.  Used by the external `f` (`ret = 67`) and by `g` (`ret = 134`). -/
theorem cFRoutine {v ret : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hbound : 2 * v.toNat + 1 < 2 ^ 256)
    (hret : isValidJumpDest (validJumpDestinations cBytecode) ret.toNat = true)
    (h : RD fork cBytecode msg g e0 102 (v :: ret :: R) mem rdata st C) :
    ∃ C', RD fork cBytecode msg g e0 ret.toNat (cFResult v :: R) mem rdata st C' := by
  have hmul : 2 * v.toNat < 2 ^ 256 := by omega
  have h181 := c_block_102 hF (by rd_ov) h
  have h121 := c_block_181_taken hF (by rd_ov)
    (by rw [cDiv_mul2 hmul, uInt256_eq_self]; decide) h181
  have h112 := c_block_121 hF (by jump_dest) h121
  have h201 := c_block_112 hF (by rd_ov) h112
  have h121' := c_block_201_taken hF (by rd_ov)
    (by rw [ugt_zero (by rw [add1_toNat (by rw [mul2_toNat hmul]; omega)]; exact Nat.le_add_left _ _),
          isZero_zero]
        decide) h201
  have h121'' := c_block_121 hF (by jump_dest) h121'
  exact ⟨_, c_block_121 hF hret h121''⟩

/-- The shared `f` routine panics (`Panic(0x11)`) when `v * 2` or `v * 2 + 1` overflows. -/
theorem cFRoutine_overflow {v ret : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hover : 2 ^ 256 ≤ 2 * v.toNat + 1)
    (h : RD fork cBytecode msg g e0 102 (v :: ret :: R) mem rdata st C) :
    RDrev fork msg e0 := by
  have h181 := c_block_102 hF (by rd_ov) h
  by_cases hmul : 2 * v.toNat < 2 ^ 256
  · -- the multiplication fits; the addition overflows
    have h121 := c_block_181_taken hF (by rd_ov)
      (by rw [cDiv_mul2 hmul, uInt256_eq_self]; decide) h181
    have h112 := c_block_121 hF (by jump_dest) h121
    have h201 := c_block_112 hF (by rd_ov) h112
    have h212 := c_block_201_fallthrough hF (by rd_ov)
      (by rw [cAdd1_overflow_gt (by rw [mul2_toNat hmul]; omega)]; decide) h201
    exact c_block_161 hF (by rd_ov) (c_block_212 hF (by rd_ov) h212)
  · -- the multiplication overflows
    have h196 := c_block_181_fallthrough hF (by rd_ov)
      (by rw [cEq_mul2_div_overflow (by omega)]; decide) h181
    exact c_block_161 hF (by rd_ov) (c_block_196 hF (by rd_ov) h196)

/-- **The shared decoder** (pc 139): the signed length check passes and `CALLDATALOAD 4` is
    returned to the wrapper continuation `k`. -/
theorem cDecodeOk {k : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hk : isValidJumpDest (validJumpDestinations cBytecode) k.toNat = true)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 0)
    (h : RD fork cBytecode msg g e0 139 (4 :: BitVec.ofNat 256 msg.data.size :: k :: R)
      mem rdata st C) :
    ∃ C', RD fork cBytecode msg g e0 k.toNat (calldataWord msg.data 4 :: R) mem rdata st C' := by
  rw [sub_eq_sub] at hslt
  have h154 := c_block_139_taken hF (by rd_ov) (by rw [hslt, isZero_zero]; decide) h
  have hk' := c_block_154 hF hk h154
  exact ⟨_, hk'⟩

/-- The decoder's signed length check fails (short or huge argument area) and reverts. -/
theorem cDecodeBad {k : U256} {R : List U256} {C : Nat} (hR : R.length + 16 ≤ 1024)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 1)
    (h : RD fork cBytecode msg g e0 139 (4 :: BitVec.ofNat 256 msg.data.size :: k :: R)
      mem rdata st C) :
    RDrev fork msg e0 := by
  rw [sub_eq_sub] at hslt
  exact c_block_151 hF (by rd_ov)
    (c_block_139_fallthrough hF (by rd_ov) (by rw [hslt]; decide) h)

variable {state : TransactionState} {substate : Substate}

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem cX_callvalue_ne (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  c_block_11 hF (by rd_ov)
    (c_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: the guard jumps to pc 14, the free pointer stored. -/
theorem cGuard (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 14 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, c_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide) (RD.initState hcode hg)⟩

/-- `calldatasize < 4`: the size check reverts. -/
theorem cX_short (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := cGuard hF (state := state) (substate := substate) hcode hg hwv
  c_block_48 hF (by rd_ov) (c_block_14_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

/-- Past the size check, at the first selector arm (pc 23). -/
theorem cAtSelector (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 23 [] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := cGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, c_block_14_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

/-- The `f` arm misses: at the `g` arm (pc 38). -/
theorem cAtGArm (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hf : (cFSel == msg.data.extract 0 4) = false) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 38 [solcSelectorWord msg]
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := cAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  ⟨_, c_block_23_fallthrough hF (by rd_ov) ((cFEvmSelector msg hsz).trans (by rw [hf]; rfl)) h⟩

/-- Neither selector matches: the fallthrough reverts. -/
theorem cX_noMatch (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := cAtGArm hF (state := state) (substate := substate) hcode hg hwv hsz hsize hf
  c_block_48 hF (by rd_ov)
    (c_block_38_fallthrough hF (by rd_ov) ((cGEvmSelector msg hsz).trans (by rw [hgm]; rfl)) h)

/-- The `f` wrapper (pc 52): at the decoder with continuation 63 and return address 67. -/
theorem cX_fToDecode (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hf : (cFSel == msg.data.extract 0 4) = true) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 139
      [4, BitVec.ofNat 256 msg.data.size, 63, 67, solcSelectorWord msg] solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := cAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  ⟨_, c_block_52 hF (by rd_ov)
    (c_block_23_taken hF (by rd_ov)
      (ne_of_eq_of_ne (cFEvmSelector msg hsz) (by rw [hf]; decide)) h)⟩

/-- The `g` wrapper (pc 85): at the decoder with continuation 96 and return address 100. -/
theorem cX_gToDecode (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = true) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 139
      [4, BitVec.ofNat 256 msg.data.size, 96, 100, solcSelectorWord msg] solcFreePtrMem .empty
      state C :=
  let ⟨_, h⟩ := cAtGArm hF (state := state) (substate := substate) hcode hg hwv hsz hsize hf
  ⟨_, c_block_85 hF (by rd_ov)
    (c_block_38_taken hF (by rd_ov)
      (ne_of_eq_of_ne (cGEvmSelector msg hsz) (by rw [hgm]; decide)) h)⟩

/-- External `f`, decoded: the shared routine is entered with `v` and return address 67. -/
theorem cX_fTo102 (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = true) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 102
      [calldataWord msg.data 4, 67, solcSelectorWord msg] solcFreePtrMem .empty state C := by
  have hsize : msg.data.size < 2 ^ 256 := by omega
  obtain ⟨_, h⟩ := cX_fToDecode hF (state := state) (substate := substate) hcode hg hwv
    (by omega) hsize hf
  obtain ⟨_, h63⟩ := cDecodeOk hF (by rd_ov) (by jump_dest)
    (solcDecodeLenCheckOk_4_32 hsz36 hbig hsize) h
  exact ⟨_, c_block_63 hF (by rd_ov) h63⟩

/-- External `g`, decoded: `g`'s body (pc 127) calls the shared routine with return address 134. -/
theorem cX_gTo102 (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = true) :
    ∃ C, RD fork cBytecode msg g (startFrame msg state substate g) 102
      [calldataWord msg.data 4, 134, calldataWord msg.data 4, 100, solcSelectorWord msg]
      solcFreePtrMem .empty state C := by
  have hsize : msg.data.size < 2 ^ 256 := by omega
  obtain ⟨_, h⟩ := cX_gToDecode hF (state := state) (substate := substate) hcode hg hwv
    (by omega) hsize hf hgm
  obtain ⟨_, h96⟩ := cDecodeOk hF (by rd_ov) (by jump_dest)
    (solcDecodeLenCheckOk_4_32 hsz36 hbig hsize) h
  exact ⟨_, c_block_127 hF (by rd_ov) (c_block_96 hF (by rd_ov) h96)⟩

/-- External `f`: the short or huge argument area reverts in the decoder. -/
theorem cX_f_badLen (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hf : (cFSel == msg.data.extract 0 4) = true)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := cX_fToDecode hF (state := state) (substate := substate) hcode hg hwv hsz hsize hf
  cDecodeBad hF (by rd_ov) hslt h

/-- External `g`: the short or huge argument area reverts in the decoder. -/
theorem cX_g_badLen (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = true)
    (hslt : signedLessThan (sub (BitVec.ofNat 256 msg.data.size) 4) 32 = 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := cX_gToDecode hF (state := state) (substate := substate) hcode hg hwv hsz hsize hf
    hgm
  cDecodeBad hF (by rd_ov) hslt h

omit hF in
/-- The memory `f` returns from: the result word at the free pointer `128`. -/
theorem cReturnMem (v : U256) : writeWord solcFreePtrMem 128 v = solcReturnMem v := rfl

/-- External `f` happy path: the routine's word is ABI-encoded and returned. -/
theorem cX_f_success (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = true)
    (hbound : 2 * (calldataWord msg.data 4).toNat + 1 < 2 ^ 256) :
    RDret fork msg (startFrame msg state substate g) state
      (wordBytes (cFResult (calldataWord msg.data 4))) := by
  obtain ⟨_, h102⟩ := cX_fTo102 hF (state := state) (substate := substate) hcode hg hwv hsz36 hbig
    hf
  obtain ⟨_, h67⟩ := cFRoutine hF (by rd_ov) hbound (by jump_dest) h102
  exact c_block_67 hF (by rd_ov) solcFreePtrMem_holds64
    (by rw [cReturnMem]; exact solcReturnMem_holds64 _)
    (by rw [cReturnMem]; exact solcReturnMem_holds128 _) (by rw [size_wordBytes]; decide) h67

/-- External `f` overflow path: the shared routine panics. -/
theorem cX_f_overflow (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = true)
    (hover : 2 ^ 256 ≤ 2 * (calldataWord msg.data 4).toNat + 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h102⟩ := cX_fTo102 hF (state := state) (substate := substate) hcode hg hwv hsz36 hbig hf
  cFRoutine_overflow hF (by rd_ov) hover h102

/-- External `g` happy path, non-static: `f`'s routine, then `SSTORE` of its word to slot 0. -/
theorem cX_g_success (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = true)
    (hbound : 2 * (calldataWord msg.data 4).toNat + 1 < 2 ^ 256)
    (hstatic : msg.isStatic = false) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState state msg.currentTarget (U256.toBeBytes 0) (cFResult (calldataWord msg.data 4)))
      .empty := by
  obtain ⟨_, h102⟩ := cX_gTo102 hF (state := state) (substate := substate) hcode hg hwv hsz36 hbig
    hf hgm
  obtain ⟨_, h134⟩ := cFRoutine hF (by rd_ov) hbound (by jump_dest) h102
  obtain ⟨_, _, h100⟩ := c_block_134 hF (by rd_ov) hstatic (by jump_dest) h134
  exact c_block_100 hF h100

/-- External `g` in static mode: the `SSTORE` at pc 136 halts.  Hand-stepped (`JUMPDEST; PUSH0;
    SSTORE`): the generated summary of block 134 covers only the non-static `SSTORE`. -/
theorem cX_g_static (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = true)
    (hbound : 2 * (calldataWord msg.data 4).toNat + 1 < 2 ^ 256)
    (hstatic : msg.isStatic = true) :
    RDstatic fork msg (startFrame msg state substate g) := by
  obtain ⟨_, h102⟩ := cX_gTo102 hF (state := state) (substate := substate) hcode hg hwv hsz36 hbig
    hf hgm
  obtain ⟨_, h134⟩ := cFRoutine hF (by rd_ov) hbound (by jump_dest) h102
  have d0 := Examples.Reuse.Bytecode.decodes_code hF (t := 134) rfl
  have r1 := h134.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by rd_ov)
  have d2 := d1.next 1 rfl
  exact r2.sstoreStatic d2.head hstatic

/-- External `g` overflow path: the internal call to `f`'s routine panics before the store. -/
theorem cX_g_overflow (hcode : msg.code = cBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz36 : 36 ≤ msg.data.size) (hbig : msg.data.size < 2 ^ 255 + 4)
    (hf : (cFSel == msg.data.extract 0 4) = false)
    (hgm : (cGSel == msg.data.extract 0 4) = true)
    (hover : 2 ^ 256 ≤ 2 * (calldataWord msg.data 4).toNat + 1) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h102⟩ := cX_gTo102 hF (state := state) (substate := substate) hcode hg hwv hsz36 hbig
    hf hgm
  cFRoutine_overflow hF (by rd_ov) hover h102

end Runs

/-! ## Refinement -/

/-- A void transition's empty output is its (empty) ABI return encoding. -/
theorem cVoidReturnEquiv : returnEquiv .empty none [] :=
  .fallthrough rfl rfl (by
    simp only [encodeReturnValues?, encodeABIValues?, abiTupleHeadSize?, List.reverse_nil,
      encodeABIValuesFrom?, bind, Option.bind, List.append_nil]
    rfl)

/-- Non-zero call value: the bytecode reverts and every Stele transition body reverts too. -/
theorem cNonPayable {msg : Message fork} {state : TransactionState} {substate : Substate}
    {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}
    (h : RDrev fork msg (startFrame msg state substate g)) (hwv : msg.value ≠ 0) :
    runtimeRefinementFor fork cConfig Reuse.cContract msg state substate g held := by
  by_cases hdisp : dispatchMsg Reuse.cContract msg.data = none
  · exact h.reEquivNoDispatch hdisp
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
    have htmem : t ∈ Reuse.cContract.transitions := by
      rw [dispatchMsg_eq_dispatchList Reuse.cContract msg.data] at ht
      exact dispatchList_some_mem ht
    by_cases hdec : cConfig.externalABI.decodeCalldata? (t.params.map Param.name)
        (transitionSignature t).paramTypes msg.data = none
    · exact h.reEquivDecodingFailed ht hdec
    · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
      simp only [Reuse.cContract, List.mem_cons, List.not_mem_nil, or_false] at htmem
      exact h.reEquivExecutionRevert ht hca
        (by rcases htmem with rfl | rfl <;> exact bodyReverts_nonPayable hwv)

/-- **`callvalue = 0`**: split on calldata size, selectors, argument length, overflow and (for `g`)
    static mode. -/
theorem cReEquiv_callvalueZero {msg : Message fork} {state : TransactionState}
    {substate : Substate} {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}
    (hF : Fork.dencun ≤ fork) (hcode : msg.code = cBytecode) (hwv : msg.value = 0)
    (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork cConfig Reuse.cContract msg state substate g held := by
  have hg : g ≤ msg.gas := held
  have hwv' : (startFrame msg state substate g).message.value = 0 := hwv
  by_cases hsz4 : msg.data.size < 4
  · exact (cX_short hF hcode hg hwv hsz4).reEquivNoDispatch (cDispatch_none_short hsz4)
  rw [Nat.not_lt] at hsz4
  cases hf : (cFSel == msg.data.extract 0 4)
  · cases hgm : (cGSel == msg.data.extract 0 4)
    · exact (cX_noMatch hF hcode hg hwv hsz4 hsize hf hgm).reEquivNoDispatch
        (cDispatch_none_nomatch hf hgm)
    -- `g`
    have hd := cDispatch_g hf hgm
    by_cases hsz36 : msg.data.size < 36
    · exact (cX_g_badLen hF hcode hg hwv hsz4 hsize hf hgm
        (solcDecodeLenCheckShort_4_32 hsz4 hsz36 hsize)).reEquivDecodingFailed hd
        (cDecode_none_short (.inr rfl) hsz36)
    rw [Nat.not_lt] at hsz36
    by_cases hbig : 2 ^ 255 + 4 ≤ msg.data.size
    · exact (cX_g_badLen hF hcode hg hwv hsz4 hsize hf hgm
        (solcDecodeLenCheckHuge_4_32 hbig hsize)).reEquivDecodingFailed hd
        (cDecode_none_huge (.inr rfl) hbig)
    rw [Nat.not_le] at hbig
    have hdec := cDecode_ok (.inr rfl) hsz36 hbig
    by_cases hbound : 2 * (calldataWord msg.data 4).toNat + 1 < 2 ^ 256
    · cases hstatic : msg.isStatic
      · exact (cX_g_success hF hcode hg hwv hsz36 hbig hf hgm hbound hstatic).reEquivExecutionGen
          hd hdec (cGBodyReturns (imms := ∅) _ msg.data hwv' hbound hstatic)
          (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv _ 0 _))
          cVoidReturnEquiv
      · exact (cX_g_static hF hcode hg hwv hsz36 hbig hf hgm hbound hstatic).reEquivStaticHalt
          hd hdec (cGBodyStatic _ msg.data hwv' hbound hstatic)
    · rw [Nat.not_lt] at hbound
      exact (cX_g_overflow hF hcode hg hwv hsz36 hbig hf hgm hbound).reEquivExecutionRevert hd hdec
        (cGBodyReverts_overflow _ msg.data hwv' hbound)
  -- `f`
  have hd := cDispatch_f hf
  by_cases hsz36 : msg.data.size < 36
  · exact (cX_f_badLen hF hcode hg hwv hsz4 hsize hf
      (solcDecodeLenCheckShort_4_32 hsz4 hsz36 hsize)).reEquivDecodingFailed hd
      (cDecode_none_short (.inl rfl) hsz36)
  rw [Nat.not_lt] at hsz36
  by_cases hbig : 2 ^ 255 + 4 ≤ msg.data.size
  · exact (cX_f_badLen hF hcode hg hwv hsz4 hsize hf
      (solcDecodeLenCheckHuge_4_32 hbig hsize)).reEquivDecodingFailed hd
      (cDecode_none_huge (.inl rfl) hbig)
  rw [Nat.not_le] at hbig
  have hdec := cDecode_ok (.inl rfl) hsz36 hbig
  by_cases hbound : 2 * (calldataWord msg.data 4).toNat + 1 < 2 ^ 256
  · exact (cX_f_success hF hcode hg hwv hsz36 hbig hf hbound).reEquivExecution hd hdec
      (cFBodyReturns (imms := ∅) _ hwv' (store_get_self _ _ _) hbound)
      (returnEquiv_of_encode (uint256ReturnEncoding _))
  · rw [Nat.not_lt] at hbound
    exact (cX_f_overflow hF hcode hg hwv hsz36 hbig hf hbound).reEquivExecutionRevert hd hdec
      (cFBodyReverts_overflow _ hwv' (store_get_self _ _ _) hbound)

/-- Every message to `cBytecode` at the meter `Nat` refines the spec. -/
theorem cReEquiv {msg : Message fork} {state : TransactionState} {substate : Substate}
    {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas} (hF : Fork.dencun ≤ fork)
    (hcode : msg.code = cBytecode) (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork cConfig Reuse.cContract msg state substate g held := by
  by_cases hwv : msg.value = 0
  · exact cReEquiv_callvalueZero hF hcode hwv hsize
  · exact cNonPayable (cX_callvalue_ne hF hcode held hwv) hwv

/-- **Runtime refinement of `C`**, at every supported fork, at the meter `Nat`. -/
theorem cCorrect : runtimeRefinementNat cConfig cBytecode Reuse.cContract :=
  runtimeRefinementNatOn.intro fun _ hfork _ _ _ _ _ hcode hsize => cReEquiv hfork hcode hsize

/-! ## Constructor and whole contract -/

/-- The runtime code sits in the initcode at offset 12. -/
theorem cInitcode_holds12 : Holds cInitcode 12 cBytecode :=
  Reasoning.VyperImmutables.holds_append_right (off := 0) (holds_self _)

/-- The initcode copies the runtime code to memory and returns it (the generated summary
    `cInit_block_0`). -/
theorem cInitcodeRun (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
    {substate : Substate} {g : Nat} (hcode : msg.code = cInitcode) (hg : g ≤ msg.gas) :
    RDret fork msg (startFrame msg state substate g) state cBytecode :=
  InitcodeBlocks.cInit_block_0 hF (by rd_ov)
    (Reasoning.VyperImmutables.holds_copy (off := 0) (by decide +kernel) (by decide)
      cInitcode_holds12 (by decide +kernel))
    (by decide +kernel) (RD.initState (state := state) (substate := substate) hcode hg)

/-- The initcode refines the (empty) constructor. -/
theorem cConstructorCorrect :
    typedConstructorRefinementNat cConfig cInitcode Reuse.cContract (fun _ => cBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl
    fun _ _ _ _ hfork hcode hg => cInitcodeRun hfork hcode hg

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime code it
    deploys. -/
theorem cContractCorrect : contractRefinementNat cConfig cInitcode Reuse.cContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl
    (fun _ _ _ _ hfork hcode hg => cInitcodeRun hfork hcode hg) cCorrect

end Examples.Reuse
