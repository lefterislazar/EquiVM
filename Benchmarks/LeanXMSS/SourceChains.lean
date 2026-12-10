import Benchmarks.LeanXMSS.SourceHash

/-!
# LeanXmssVerifier: the chains and the tree of the specification

`parent`, `fold` and `chainEnds` return their model functions.
-/

open Stele ABI Ethereum
open Benchmarks.LeanXMSS.Model

variable {fork : Ethereum.Fork}

namespace Benchmarks.LeanXMSS

/-! ## Values -/

theorem value_int_beq (a b : Int) : (Value.int a == Value.int b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-! ## `parent` -/

theorem lookup_parent : lookupCallable? contract "parent" = some
    { params := [⟨"parameter", .bytes⟩, ⟨"e", u256⟩, ⟨"level", u256⟩, ⟨"node", .bytes⟩,
        ⟨"sibling", .bytes⟩], returnType := [.bytes], body := fnBody "parent" } := rfl

theorem parent_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P node sib : Bytes}
    {e lvl : Nat} (he : e < 2 ^ 32) (hl : lvl < 32)
    (hP : L["parameter"]? = some (.bytes (bs P))) (hE : L["e"]? = some (.int e))
    (hL : L["level"]? = some (.int lvl)) (hN : L["node"]? = some (.bytes (bs node)))
    (hS : L["sibling"]? = some (.bytes (bs sib))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "parent")
      (.returned s evm (some [.bytes (bs (parent P e lvl node sib))])) := by
  have hsw : (e / 2 ^ lvl) &&& 1 = e / 2 ^ lvl % 2 := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hw3 : e / 2 ^ (lvl + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) he
  refine fb_of_br (br_let (v := .bool (decide (e / 2 ^ lvl % 2 = 1))) ?_
    (br_call (argVals := [.int 2, .int 0, .int ((lvl + 1 : Nat) : Int),
        .int ((e / 2 ^ (lvl + 1) : Nat) : Int)]) ?_ lookup_adrs rfl
      ⟨_, adrs_body (t := 2) (k := 0) (w2 := lvl + 1) (w3 := e / 2 ^ (lvl + 1)) (by decide) (by decide) (by omega) hw3 (by lk) (by lk) (by lk)
        (by lk)⟩
    (br_call (argVals := [.bytes (bs P), .bytes (bs (adrs 2 0 (lvl + 1) (e / 2 ^ (lvl + 1)))),
        .bytes (bs (if e / 2 ^ lvl % 2 = 1 then sib ++ node else node ++ sib))]) ?_ lookup_th rfl
      ⟨_, th_body (P := P) (a := adrs 2 0 (lvl + 1) (e / 2 ^ (lvl + 1)))
        (x := if e / 2 ^ lvl % 2 = 1 then sib ++ node else node ++ sib) (by lk) (by lk) (by lk)⟩
      (br_return ?_))))
  · simp only [leanxmss_ev, hE, hL]
    rw [bo_shr_u 32 _ _ _ he hl, er_ok_bind, show (1 : Int) = ((1 : Nat) : Int) from rfl,
      bo_and_u 32 _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) he) (by decide), er_ok_bind, hsw,
      bo_eq _ _ (by simp) (by simp), value_int_beq]
    simp only [Nat.cast_one]
    exact congrArg (fun b => EvalResult.ok (Value.bool b)) (decide_eq_decide.mpr Int.natCast_inj)
  · simp only [leanxmss_ev]; lk; simp only [hE, hL, leanxmss_ev]
    rw [show (lvl : Int) + 1 = ((lvl + 1 : Nat) : Int) by push_cast; rfl,
      bo_shr_u 64 _ _ _ (by omega) (by omega)]
    rfl
  · simp only [leanxmss_ev]; lk; simp only [hP, hN, hS, collapseReturns, leanxmss_ev]
    by_cases hp : e / 2 ^ lvl % 2 = 1 <;> simp [hp]
  · simp only [leanxmss_ev]; lk; simp [collapseReturns, parent]

/-! ## `fold` -/

theorem lookup_fold : lookupCallable? contract "fold" = some
    { params := [⟨"parameter", .bytes⟩, ⟨"e", u256⟩, ⟨"leaf", .bytes⟩, ⟨"path", .bytes⟩],
      returnType := [.bytes], body := fnBody "fold" } := rfl

theorem fold_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P leaf path : Bytes} {e : Nat}
    (he : e < 2 ^ 32) (hlen : path.length = 576)
    (hP : L["parameter"]? = some (.bytes (bs P))) (hE : L["e"]? = some (.int e))
    (hLf : L["leaf"]? = some (.bytes (bs leaf))) (hPa : L["path"]? = some (.bytes (bs path))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "fold")
      (.returned s evm (some [.bytes (bs (fold P e leaf path 32))])) := by
  refine fb_of_br (br_let (ev_var' hLf) (br_for 32
    (fun k L => L["parameter"]? = some (.bytes (bs P)) ∧ L["e"]? = some (.int e) ∧
      L["path"]? = some (.bytes (bs path)) ∧ L["level"]? = some (.int k) ∧
      L["node"]? = some (.bytes (bs (fold P e leaf path k))))
    (bl_let (ev_intLit 0) bl_nil)
    ⟨by lk; exact hP, by lk; exact hE, by lk; exact hPa, by lk, by lk; rfl⟩ ?_ ?_ ?_))
  · rintro k L' hk ⟨-, -, -, hL, -⟩
    simp only [leanxmss_ev, hL]; simp
  · rintro k L' hk ⟨hP', hE', hPa', hL, hN⟩
    refine ⟨_, bl_call (argVals := [.bytes (bs P), .int e, .int k, .bytes (bs (fold P e leaf path k)),
          .bytes (bs (sl path (18 * k) (18 * k + 18)))]) ?_ lookup_parent rfl
        (parent_body (P := P) (node := fold P e leaf path k) (sib := sl path (18 * k) (18 * k + 18))
          (e := e) (lvl := k) he hk (by lk) (by lk) (by lk) (by lk) (by lk)).choose_spec
        (bl_assign (by lk; exact hN) (by simp only [leanxmss_ev]; lk; rfl) bl_nil),
      _, bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lk; exact hL) ?_ bl_nil,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [leanxmss_ev, hP', hE', hL, hN, hPa']
      rw [slice_ok _ _ _ (by omega) (by omega) (by simp; omega)]
      simp only [bs_extract, er_ok_bind]
      rw [show (18 * (k : Int)).toNat = 18 * k by omega, show (18 * (k : Int) + 18).toNat = 18 * k + 18 by omega]
    · simp only [leanxmss_ev]; lk; simp only [hL, leanxmss_ev]; push_cast; rfl
    · lk; exact hP'
    · lk; exact hE'
    · lk; exact hPa'
    · lk
    · lk; simp [collapseReturns, fold]
  · rintro L' ⟨-, -, -, -, hN⟩
    exact br_return (by simp only [leanxmss_ev, hN])

/-! ## `chainEnds` -/

theorem digit_lt (D : Bytes) (i : Nat) : digit D i < 4 := Nat.mod_lt _ (by decide)

theorem index_digits (D : Bytes) (k : Nat) (hk : k < 72) :
    evalIndex? (.array (digitsArr D 72)) (.int (k : Int)) = .ok (.int (digit D k : Int)) := by
  simp [evalIndex?, digitsArr, hk, lookupNth?_eq, normalizeRawBoolWord?]

theorem chainFrom_step (P : Bytes) (e i pos : Nat) (v : Bytes) (h : pos < 3) :
    chainFrom P e i (pos + 1) (th P (adrs 0 e i pos) v) = chainFrom P e i pos v := by
  conv => rhs; rw [chainFrom]
  simp [h]

theorem chainFrom_three (P : Bytes) (e i : Nat) (v : Bytes) : chainFrom P e i 3 v = v := by
  rw [chainFrom]; simp

theorem lookup_chainEnds : lookupCallable? contract "chainEnds" = some
    { params := [⟨"parameter", .bytes⟩, ⟨"e", u256⟩, ⟨"x", .dynamicArray u256⟩, ⟨"values", .bytes⟩],
      returnType := [.bytes], body := fnBody "chainEnds" } := rfl

theorem chainEnds_body {cfg : Config} {L imms : Store} {evm : EVM.State} {P D V : Bytes} {e : Nat}
    (he : e < 2 ^ 32) (hlen : V.length = 1296)
    (hP : L["parameter"]? = some (.bytes (bs P))) (hE : L["e"]? = some (.int e))
    (hX : L["x"]? = some (.array (digitsArr D 72))) (hV : L["values"]? = some (.bytes (bs V))) :
    ∃ s, ExecFuncBody fork cfg (fr L imms) evm (fnBody "chainEnds")
      (.returned s evm (some [.bytes (bs (ends P e D V 72))])) := by
  refine fb_of_br (br_let (v := .bytes (bs [])) (by simp only [leanxmss_ev]; rfl) (br_for 72
    (fun k L => L["parameter"]? = some (.bytes (bs P)) ∧ L["e"]? = some (.int e) ∧
      L["x"]? = some (.array (digitsArr D 72)) ∧ L["values"]? = some (.bytes (bs V)) ∧
      L["i"]? = some (.int k) ∧ L["ends"]? = some (.bytes (bs (ends P e D V k))))
    (bl_let (ev_intLit 0) bl_nil)
    ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lk; rfl⟩ ?_ ?_ ?_))
  · rintro k L' hk ⟨-, -, -, -, hI, -⟩
    simp only [leanxmss_ev, hI]; simp
  · rintro k L' hk ⟨hP', hE', hX', hV', hI, hEn⟩
    have hd := digit_lt D k
    -- the inner loop walks chain `k` from position `digit D k` to 3
    refine bo_let (v := .bytes (bs (sl V (18 * k) (18 * k + 18)))) ?_
      (bo_for (3 - digit D k) (fun j L => L["parameter"]? = some (.bytes (bs P)) ∧
          L["e"]? = some (.int e) ∧ L["x"]? = some (.array (digitsArr D 72)) ∧
          L["values"]? = some (.bytes (bs V)) ∧ L["i"]? = some (.int k) ∧
          L["ends"]? = some (.bytes (bs (ends P e D V k))) ∧
          L["position"]? = some (.int ((digit D k + j : Nat) : Int)) ∧
          ∃ w, L["value"]? = some (.bytes (bs w)) ∧
            chainFrom P e k (digit D k + j) w =
              chainFrom P e k (digit D k) (sl V (18 * k) (18 * k + 18)))
        (bl_let (v := .int (digit D k : Int)) ?_ bl_nil)
        ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lkx, by lkx, _, by lkx, rfl⟩ ?_ ?_ ?_)
    · simp only [leanxmss_ev, hV', hI]
      rw [slice_ok _ _ _ (by omega) (by omega) (by simp; omega)]
      simp only [bs_extract]
      rw [show (18 * (k : Int)).toNat = 18 * k by omega,
        show (18 * (k : Int) + 18).toNat = 18 * k + 18 by omega]
    · simp only [leanxmss_ev]; lk; simp only [hX', hI, ofOption_some, er_ok_bind, index_digits D k hk]
    · rintro j L'' hj ⟨-, -, -, -, -, -, hPos, -⟩
      simp only [leanxmss_ev, hPos]; simp; omega
    · rintro j L'' hj ⟨hP'', hE'', hX'', hV'', hI'', hEn'', hPos, w, hW, hC⟩
      refine bo_call (argVals := [.int 0, .int e, .int k, .int ((digit D k + j : Nat) : Int)]) ?_
        lookup_adrs rfl ⟨_, adrs_body (t := 0) (k := e) (w2 := k) (w3 := digit D k + j) (by decide)
          he (by omega) (by omega) (by lkx) (by lkx) (by lkx) (by lkx)⟩
        (bo_call (argVals := [.bytes (bs P), .bytes (bs (adrs 0 e k (digit D k + j))), .bytes (bs w)])
          ?_ lookup_th rfl ⟨_, th_body (P := P) (a := adrs 0 e k (digit D k + j)) (x := w)
            (by lkx) (by lkx) (by lkx)⟩
          (bo_assign (by lkx) (by simp only [leanxmss_ev]; lk; rfl)
            (bo_nil (bo_assign (v := .int ((digit D k + (j + 1) : Nat) : Int)) (by lkx) ?_
              (bo_nil ⟨by lkx, by lkx, by lkx, by lkx, by lkx, by lkx, by lkx,
                th P (adrs 0 e k (digit D k + j)) w, by lk; rfl, ?_⟩)))))
      · simp only [leanxmss_ev, hE'', hI'', hPos]
      · simp only [leanxmss_ev]; lk; simp only [leanxmss_ev, hP'', hW, collapseReturns]
      · simp only [leanxmss_ev]; lk; simp only [hPos, leanxmss_ev]; push_cast; ring_nf
      · rw [← Nat.add_assoc, chainFrom_step _ _ _ _ _ (by omega), hC]
    · rintro L'' ⟨hP'', hE'', hX'', hV'', hI'', hEn'', hPos, w, hW, hC⟩
      rw [show digit D k + (3 - digit D k) = 3 by omega, chainFrom_three] at hC
      refine bo_assign (v := .bytes (bs (ends P e D V (k + 1)))) (by lkx) ?_
        (bo_nil ⟨_, bl_assign (v := .int ((k + 1 : Nat) : Int)) (by lkx) ?_ bl_nil,
          by lkx, by lkx, by lkx, by lkx, by lkx, by lkx⟩)
      · simp only [leanxmss_ev, hEn'', hW, enc_bytes, bs_toList, List.append_nil, ends, hC]
      · simp only [leanxmss_ev]; lk; simp only [hI'', leanxmss_ev]; push_cast; rfl
  · rintro L' ⟨-, -, -, -, -, hEn⟩
    exact br_return (by simp only [leanxmss_ev, hEn])

end Benchmarks.LeanXMSS
