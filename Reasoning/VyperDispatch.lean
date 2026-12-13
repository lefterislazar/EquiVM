import Reasoning.WordArithmetic
import Reasoning.Reach
import Reasoning.VyperImmutables
import Reasoning.Storage
import Reasoning.Vyper
import Reasoning.Dispatch
import Stele.VyperLayout

/-!
# Vyper's computed dispatcher

Vyper 0.4 dispatches through a jump table: the selector word is reduced to a bucket index
(`selector % n`, or `selector & mask` when the bucket count is a power of two), the two-byte
entry at `table + 2 * index` is copied into memory, loaded and jumped to.  The lemmas here
turn the bucket index and the table offset into the natural numbers a concrete lookup needs,
and show that the lookup reads the template even when a code suffix (Vyper immutables) is
appended.  `scripts/proof_skeleton.py` instantiates them per contract.

Memory facts are EthLib's `Holds` (see `Reasoning.Memory`): reads around 32-byte writes are
`Holds.writeWord`, `loadWord_writeWord_self` and `memoryReadBytes_writeWord_of_disjoint`, and the
mapping-slot hash over the scratch words is `Reasoning.Theory.holds_writeWord_key_base_vyper`
with `RD.keccakHolds`.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm
open Reasoning.Theory Reasoning.Reach Reasoning.VyperImmutables

namespace Reasoning.VyperDispatch

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## Selectors -/

/-- A match on one table entry (`selIs I a`) is a miss on every other. -/
theorem selIs_exclusive {cd a b : ByteArray} (hne : (a == b) = false)
    (h : (a == cd.extract 0 4) = true) : ¬ (b == cd.extract 0 4) = true := by
  intro h'
  have e : b = cd.extract 0 4 := byteArray_eq_of_beq h'
  have h2 : (a == b) = true := by rw [e]; exact h
  rw [h2] at hne
  cases hne

/-! ## Reverts under a dispatched transition -/

/-- A reverting run refines a dispatched transition whose body reverts for every argument
    store (the `callvalue ≠ 0` case of a non-payable function, where decoding may or may not
    succeed). -/
theorem RDrev.reEquivOfDispatch {cfg : Config} {contract : ContractDecl} {t : TransitionDecl}
    {immutables : Store} {msg : Message fork} {state : EthLib.Execution.State.TransactionState}
    {substate : Substate}
    {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas}
    (hd : dispatchMsg contract msg.data = some t)
    (hbody : ∀ callargs, ExecTransitionBody fork cfg contract (startFrame msg state substate g)
      callargs t.body .reverted immutables)
    (hrev : RDrev fork msg (startFrame msg state substate g))
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables := by
  by_cases hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
      (transitionSignature t).paramTypes msg.data = none
  · exact hrev.reEquivDecodingFailed hd hdec hfallback hreceive
  · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
    exact hrev.reEquivExecutionRevert hd hca (hbody callargs) hfallback hreceive

/-! ## Full-word storage leaves -/

/-- A full-word Vyper leaf reads as the typed view of its storage word. -/
theorem storageLocLoad_vyperWord (s : SlotMap) (slot : U256) (ty : ElemType) :
    storageLocLoad s (vyperWordLoc slot ty) = wordToElem ty (s.load slot) := by
  rw [storageLocLoad_none _ _ rfl]
  simp only [vyperWordLoc]
  rw [ofNat_full_read]

/-! ## Return encodings -/

/-- ABI-encoding an `address` return value is its word. -/
theorem addressReturnEncoding (a : Address) :
    encodeReturnValue? (.elem .address) (.address a) = some (wordBytes a.toU256) :=
  scalarReturnEncoding (t := .address) (w := a.toU256) rfl
    (by simp only [abiTupleHeadSize?, staticABIEncodedSize?, isDynamicABIType, bind, Option.bind]
        decide)
    (by simp [encodeABIValue?, encodeABIWord?])

/-! ## Computed dispatch -/

/-- `sel % n` as the dispatcher computes it, for a nonzero modulus below the word size. -/
theorem mod_eq_ofNat {sel : U256} {n m : Nat} (hn : 0 < n) (hn' : n < 2 ^ 256)
    (hmod : sel.toNat % n = m) :
    mod sel (BitVec.ofNat 256 n) = BitVec.ofNat 256 m := by
  have hnv : (BitVec.ofNat 256 n).toNat = n := ulit_toNat' n hn'
  have hne : BitVec.ofNat 256 n ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hnv] at this
    simp at this
    omega
  unfold mod
  simp only [hne, ↓reduceIte, hnv, hmod]

/-- `sel & mask` with `mask + 1 = n = 2^b` is `sel % n`. -/
theorem land_eq_ofNat {sel : U256} {mask b n m : Nat} (hmask : mask + 1 = 2 ^ b)
    (hn : n = 2 ^ b) (hb : 2 ^ b < 2 ^ 256) (hmod : sel.toNat % n = m) :
    bitwiseAnd sel (BitVec.ofNat 256 mask) = BitVec.ofNat 256 m := by
  subst hn
  apply BitVec.eq_of_toNat_eq
  have hm : m < 2 ^ 256 := by
    have : m < 2 ^ b := by rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos b)
    omega
  rw [ulit_toNat' m hm]
  unfold bitwiseAnd
  rw [BitVec.toNat_and, ulit_toNat' mask (by omega)]
  have hmask' : mask = 2 ^ b - 1 := by omega
  rw [hmask', Nat.and_two_pow_sub_one_eq_mod, hmod]

/-- The table offset `t + 2 * idx` of a bucket index below the word size. -/
theorem offset_toNat {idx : U256} {t m : Nat} (hidx : idx = BitVec.ofNat 256 m)
    (hsize : t + 2 * m < 2 ^ 256) :
    (BitVec.ofNat 256 t + bitwiseShl 1 idx).toNat = t + 2 * m := by
  subst hidx
  rw [shiftLeft1_ofNat_eq (by omega)]
  exact uadd_ofNat_toNat (by omega) (by omega)

/-- The bytes CODECOPY reads from a window of the template ignore the appended code suffix. -/
theorem bufferRead_append_left (a b : ByteArray) (src len : Nat) (h : src + len ≤ a.size) :
    bufferRead (a ++ b) src len = bufferRead a src len := by
  simp only [bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact byteAtOrZero_append_left a b (by omega)

/-- Copying a window of the template into memory ignores the code suffix. -/
theorem codecopy_append_left (a b mem : ByteArray) (src dest len : Nat) (h : src + len ≤ a.size) :
    memoryWrite mem dest ⟨(bufferRead (a ++ b) src len).toArray⟩ =
      memoryWrite mem dest ⟨(bufferRead a src len).toArray⟩ := by
  rw [bufferRead_append_left a b src len h]

/-! ## Branchless `min` -/

/-- `x ^ (x ^ y) = y`. -/
theorem u256_xor_xor_cancel (a b : U256) : bitwiseXor (bitwiseXor a b) a = b := by
  unfold bitwiseXor
  rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `0 ^ x = x`. -/
theorem u256_zero_xor (a : U256) : bitwiseXor 0 a = a := by
  unfold bitwiseXor
  exact BitVec.zero_xor

/-- `1 * x = x`. -/
theorem u256_one_mul (w : U256) : (1 : U256) * w = w := BitVec.one_mul w

/-- Vyper's branchless `min(x1, x0)`: `((x1 < x0) * (x0 ^ x1)) ^ x0`. -/
theorem branchlessMin (x0 x1 : U256) :
    bitwiseXor (lessThan x1 x0 * bitwiseXor x0 x1) x0 =
      if x1.toNat < x0.toNat then x1 else x0 := by
  split
  · rename_i h
    rw [ult_one h, u256_one_mul, u256_xor_xor_cancel]
  · rename_i h
    rw [ult_zero (by omega), u256_mul_zero_left, u256_zero_xor]

/-! ## Validated small words -/

/-- A word below `2` has no bits above bit 0 (Vyper's `bool` calldata validation). -/
theorem u256_shiftRight1_zero_of_lt (w : U256) (h : w.toNat < 2) :
    bitwiseShr 1 w = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold bitwiseShr
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (1 : U256).toNat = 1 from rfl,
    Nat.shiftRight_eq_div_pow, u256_zero_toNat]
  exact Nat.div_eq_of_lt (by simpa using h)

theorem u256_lt_two_of_shiftRight1_zero (w : U256) (h : bitwiseShr 1 w = 0) :
    w.toNat < 2 := by
  have hn := congrArg BitVec.toNat h
  unfold bitwiseShr at hn
  rw [ite_eq_left (by decide), BitVec.toNat_ushiftRight, show (1 : U256).toNat = 1 from rfl,
    Nat.shiftRight_eq_div_pow, u256_zero_toNat] at hn
  omega

/-- A validated bool word is the word of its decoded `Bool` (`valueToWord`'s `bool` arm). -/
theorem bool_toUInt256_decide (w : U256) (h : w.toNat < 2) :
    (if decide (w.toNat = 1) then (1 : U256) else 0) = w := by
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : w.toNat = 0 ∨ w.toNat = 1) with h0 | h1
  · rw [decide_eq_false (by omega), h0]; rfl
  · rw [decide_eq_true h1, h1]; rfl

/-! ## Equality checks through `ISZERO (XOR a b)` -/

theorem u256_xor_self (a : U256) : bitwiseXor a a = 0 := by
  unfold bitwiseXor
  exact BitVec.xor_self

theorem isZero_xor_ne_zero_of_eq {a b : U256} (h : a = b) :
    isZero (bitwiseXor a b) ≠ 0 := by
  subst h
  rw [u256_xor_self]
  decide

theorem isZero_xor_eq_zero_of_ne {a b : U256} (h : a ≠ b) :
    isZero (bitwiseXor a b) = 0 :=
  isZero_eq_zero_of_ne (u256_xor_ne_zero_of_ne h)

/-- Address words are injective. -/
theorem ofNat_addr_inj {x y : Address} (h : x.toU256 = y.toU256) : x = y :=
  Address.toU256_injective h

/-- Stele's address equality is decidable equality of the addresses. -/
theorem value_address_beq (a b : Address) :
    (Value.address a == Value.address b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    rw [decide_eq_true rfl]
    exact beq_self_eq_true _
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr (fun e => h (Value.address.inj e))

/-! ## Full-word stores through the Vyper backend -/

/-- A full-word `bool` leaf stores the `Bool`'s word. -/
theorem storageLocStore_vyperWord_bool (s : SlotMap) (slot : U256) (b : Bool) :
    storageLocStore s (vyperWordLoc slot .bool) (.bool b) =
      some (s.store slot (if b then 1 else 0)) := by
  rw [storageLocStore_none _ _ rfl]
  simp only [vyperWordLoc, valueToWord, pure, Option.map_some]
  rw [show (0 : Fin 32).val = 0 from rfl, show (32 : Fin 33).val = 32 from rfl, replaceBytes_full]

/-- `assignStorageRef_storage_vyper_scalar` for any scalar value (a `bool`, an address). -/
theorem assignStorageRef_storage_vyper_scalar_value {cfg : Config} {layout : StorageLayout}
    {bounds : VyperBounds} {stele : Frame} {evm evm' : Evm fork Meter}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType}
    {loc : StorageLoc} {value : Value}
    (hbase : stele.locals.get? slot.base = none)
    (her : evalStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.storage er = some ty)
    (hbackend : cfg.storageBackend = vyperStorageBackend layout bounds)
    (hcheck : vyperCheckRef? layout bounds (ownStorage evm) er = .ok ())
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore (ownStorage evm) loc value).map (setOwnStorage evm) =
      some evm') :
    assignStorageRef? cfg stele evm .storage slot value = .ok (stele, evm') := by
  cases hs : storageLocStore (ownStorage evm) loc value with
  | none => rw [hs] at hstore; cases hstore
  | some s' =>
      rw [hs] at hstore
      cases hstore
      apply assignStorageRef_storage_of_write hbase her hty
      rw [hbackend]
      rcases hleaf with ⟨t, rfl⟩ | ⟨name, rfl⟩
      · simp [vyperStorageBackend, hcheck, vyperWriteRaw?, vyperLeafLoc?, hloc,
          hs, EvalResult.bind, EvalResult.ofOption, bind]
      · simp [vyperStorageBackend, hcheck, vyperWriteRaw?, vyperLeafLoc?, hloc,
          hs, EvalResult.bind, EvalResult.ofOption, bind]

/-! ## Frame-generic expression evaluation (checked `uint256` arithmetic, environment reads) -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_callvalue {cfg : Config} {stele : Frame} (evm : Evm fork Meter) :
    evalExpr? cfg stele evm (.env .callvalue) = .ok (uint256Value evm.message.value) := by
  rw [evalExpr?]; rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_caller {cfg : Config} {stele : Frame} (evm : Evm fork Meter) :
    evalExpr? cfg stele evm (.env .caller) = .ok (.address evm.message.caller) := by
  rw [evalExpr?]; rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_intLit_word {cfg : Config} {stele : Frame} (evm : Evm fork Meter) (n : Nat)
    (hn : n < 2 ^ 256) :
    evalExpr? cfg stele evm (.intLit n) = .ok (uint256Value (BitVec.ofNat 256 n)) := by
  rw [evalExpr?]
  simp only [uint256Value, ulit_toNat' n hn]
  rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_not_bool {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {e : Expr}
    {b : Bool} (he : evalExpr? cfg stele evm e = .ok (.bool b)) :
    evalExpr? cfg stele evm (.unary .not e) = .ok (.bool (!b)) := by
  simp [evalExpr?, he, EvalResult.bind, bind, evalUnaryOp?, EvalResult.ofOption]

theorem evalExpr_gt_zero {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {e : Expr}
    {a : U256} (ha : evalExpr? cfg stele evm e = .ok (uint256Value a)) :
    evalExpr? cfg stele evm (.binary .gt e (.intLit 0)) = .ok (.bool (decide (0 < a.toNat))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide), ha, evalExpr?]
  simp [EvalResult.bind, bind, pure, evalBinaryOp?, uint256Value]

theorem evalExpr_uint256_add {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {lhs rhs : Expr} {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (uint256Value a))
    (hb : evalExpr? cfg stele evm rhs = .ok (uint256Value b))
    (hfit : a.toNat + b.toNat < 2 ^ 256) :
    evalExpr? cfg stele evm (.inRange (.uint ⟨256, by decide⟩) (.binary .add lhs rhs)) =
      .ok (uint256Value (a + b)) := by
  apply evalExpr_uint256_inRange
  simp only [evalExpr?, ha, hb, EvalResult.bind, bind, uint256Value, evalBinaryOp?]
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]
  simp only [Int.ofNat_eq_natCast, Nat.cast_add]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_uint256_add_overflow {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {lhs rhs : Expr} {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (uint256Value a))
    (hb : evalExpr? cfg stele evm rhs = .ok (uint256Value b))
    (hover : 2 ^ 256 ≤ a.toNat + b.toNat) :
    evalExpr? cfg stele evm (.inRange (.uint ⟨256, by decide⟩) (.binary .add lhs rhs)) =
      .revert := by
  have hge : Int.ofNat (a.toNat + b.toNat) ≥ (2 : Int) ^ 256 := Int.ofNat_le.mpr hover
  simp only [evalExpr?, ha, hb, EvalResult.bind, bind, uint256Value, evalBinaryOp?]
  rw [if_pos]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (by simpa [Nat.cast_add] using hge)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_uint256_div {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {lhs rhs : Expr} {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (uint256Value a))
    (hb : evalExpr? cfg stele evm rhs = .ok (uint256Value b)) (hb0 : b ≠ 0) :
    evalExpr? cfg stele evm (.binary .div lhs rhs) = .ok (uint256Value (div a b)) := by
  have hbNat : ¬ b.toNat = 0 := fun h => hb0 (uint256_toNat_eq_zero h)
  simp [evalExpr?, EvalResult.bind, bind, ha, hb, evalBinaryOp?, hbNat, uint256Value, udiv_toNat]

/-- A reverting left operand reverts a non-short-circuit binary expression. -/
theorem evalExpr_binary_revert_left {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {op : BinaryOp} {lhs rhs : Expr} (hand : op ≠ BinaryOp.and) (hor : op ≠ BinaryOp.or)
    (h : evalExpr? cfg stele evm lhs = .revert) :
    evalExpr? cfg stele evm (.binary op lhs rhs) = .revert := by
  rw [evalExpr_binary_nonshort hand hor, h]
  rfl

/-! ## Comparisons, underflow, empty bytes -/

theorem value_int_beq (x y : Int) : (Value.int x == Value.int y) = decide (x = y) := by
  by_cases h : x = y
  · subst h
    rw [decide_eq_true rfl]
    exact beq_self_eq_true _
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr (fun e => h (Value.int.inj e))

theorem evalExpr_ne_words {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {lhs rhs : Expr}
    {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (uint256Value a))
    (hb : evalExpr? cfg stele evm rhs = .ok (uint256Value b)) :
    evalExpr? cfg stele evm (.binary .ne lhs rhs) = .ok (.bool (!decide (a.toNat = b.toNat))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide), ha, hb]
  simp [EvalResult.bind, bind, evalBinaryOp?, uint256Value, value_int_beq]

theorem evalExpr_ge_words {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {lhs rhs : Expr}
    {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (uint256Value a))
    (hb : evalExpr? cfg stele evm rhs = .ok (uint256Value b)) :
    evalExpr? cfg stele evm (.binary .ge lhs rhs) = .ok (.bool (decide (b.toNat ≤ a.toNat))) := by
  rw [evalExpr_binary_nonshort (by decide) (by decide), ha, hb]
  simp [EvalResult.bind, bind, evalBinaryOp?]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_uint256_sub_underflow {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {lhs rhs : Expr} {a b : U256}
    (ha : evalExpr? cfg stele evm lhs = .ok (uint256Value a))
    (hb : evalExpr? cfg stele evm rhs = .ok (uint256Value b))
    (hlt : a.toNat < b.toNat) :
    evalExpr? cfg stele evm (.inRange (.uint ⟨256, by decide⟩) (.binary .sub lhs rhs)) =
      .revert := by
  simp only [evalExpr?, ha, hb, EvalResult.bind, bind, uint256Value, evalBinaryOp?]
  rw [if_pos]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inl (by simp only [Int.ofNat_eq_natCast]; omega)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem evalExpr_newBytes_zero {cfg : Config} {stele : Frame} (evm : Evm fork Meter) :
    evalExpr? cfg stele evm (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]

end Reasoning.VyperDispatch
