import Benchmarks.LeanXMSS.TraceMem

/-!
# The EVM trace, part 1: the size check, the digest and the codeword check (pc 0–209)
-/

open Stele Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Benchmarks.LeanXMSS.Model
open leanXmssVerifierBlocks

namespace Benchmarks.LeanXMSS

variable {fork : Ethereum.Fork}

/-- The 122 bytes the bytecode hashes for the digest: `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`. -/
def dIn (C : Bytes) : Bytes :=
  sl C 76 94 ++ param C ++ pkRoot C ++ frame ++ sl C 36 72 ++ be 4 (leafIdx C)

theorem frame_length : frame.length = 28 := rfl

theorem getD_be (n v t : Nat) (ht : t < n) : (be n v).getD t 0 = UInt8.ofNat (v / 256 ^ (n - 1 - t)) := by
  simp [be, List.getD_eq_getElem?_getD, ht]

theorem u8_ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']

theorem be4_word (e t : Nat) (he : e < 2 ^ 32) (ht : t < 4) :
    UInt8.ofNat (wbyte ((UInt256.ofNat e).shiftLeft (UInt256.ofNat 224)) t) = (be 4 e).getD t 0 := by
  have he' : e < 2 ^ 256 := lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [getD_be _ _ _ ht, wbyte_shl _ 224 28 t rfl (by norm_num) (by omega), if_pos (by omega),
    wbyte_ofNat _ _ he', u8_ofNat_mod, show 31 - (t + 28) = 4 - 1 - t by omega]

theorem leafIdx_lt (C : Bytes) : leafIdx C < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

theorem leafIdx_lt256 (C : Bytes) : leafIdx C < 2 ^ 256 :=
  lt_of_lt_of_le (leafIdx_lt C) (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem leSum_four (l : Bytes) :
    leSum l 4 = (l.getD 0 0).toNat + (l.getD 1 0).toNat * 2 ^ 8 + (l.getD 2 0).toNat * 2 ^ 16 +
      (l.getD 3 0).toNat * 2 ^ 24 := by
  simp [leSum]

/-- The key index `e`, as the bytecode assembles it from calldata bytes 72..75 (pc 82–111). -/
theorem eWord_toNat (cd : ByteArray) :
    (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 24))))).toNat
      = leafIdx cd.toList := by
  rw [show (⟨0⟩ : UInt256) = UInt256.ofNat 0 from rfl, u256_toNat_lit 72 (by norm_num)]
  simp only [u256_lor_toNat_exact, shiftLeft_toNat _ _ (show 8 < 256 by norm_num),
    shiftLeft_toNat _ _ (show 16 < 256 by norm_num), shiftLeft_toNat _ _ (show 24 < 256 by norm_num),
    byteAt_toNat _ _ (show 0 < 32 by norm_num), byteAt_toNat _ _ (show 1 < 32 by norm_num),
    byteAt_toNat _ _ (show 2 < 32 by norm_num), byteAt_toNat _ _ (show 3 < 32 by norm_num),
    wbyte_calldataload _ _ _ (show 0 < 32 by norm_num), wbyte_calldataload _ _ _ (show 1 < 32 by norm_num),
    wbyte_calldataload _ _ _ (show 2 < 32 by norm_num), wbyte_calldataload _ _ _ (show 3 < 32 by norm_num)]
  have b0 := (mb cd (72 + 0)).toNat_lt
  have b1 := (mb cd (72 + 1)).toNat_lt
  have b2 := (mb cd (72 + 2)).toNat_lt
  have b3 := (mb cd (72 + 3)).toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, or4 _ _ _ _ b0 b1 b2]
  unfold leafIdx
  rw [leSum_four, getD_sl, getD_sl, getD_sl, getD_sl]
  simp only [mb_eq_getD, show (0 : Nat) < 76 - 72 by norm_num, show (1 : Nat) < 76 - 72 by norm_num,
    show (2 : Nat) < 76 - 72 by norm_num, show (3 : Nat) < 76 - 72 by norm_num, if_true]
  simp only [mb_eq_getD] at b0 b1 b2 b3
  rw [Nat.mod_eq_of_lt (by omega)]

theorem eWord_eq (cd : ByteArray) :
    (UInt256.lor (UInt256.byteAt (⟨0⟩ : UInt256) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 1) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 8)) (UInt256.lor (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 2) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 16)) (UInt256.shiftLeft (UInt256.byteAt (UInt256.ofNat 3) (uInt256OfByteArray (cd.readBytes (UInt256.ofNat 72).toNat 32))) (UInt256.ofNat 24)))))
      = UInt256.ofNat (leafIdx cd.toList) := by
  apply u256_inj
  rw [eWord_toNat, u256_toNat_lit _ (leafIdx_lt256 _)]

theorem frame_bytes : ∀ t < 28,
    UInt8.ofNat (wbyte (UInt256.shiftLeft (UInt256.ofNat 10869965307645108266049623980086834744854078498336239945937663031) (UInt256.ofNat 32)) t) = frame.getD t 0 := by
  decide +kernel

theorem toNat_lits : (UInt256.ofNat 0).toNat = 0 ∧ (UInt256.ofNat 4).toNat = 4 ∧
    (UInt256.ofNat 18).toNat = 18 ∧ (UInt256.ofNat 36).toNat = 36 ∧ (UInt256.ofNat 54).toNat = 54 ∧
    (UInt256.ofNat 68).toNat = 68 ∧ (UInt256.ofNat 72).toNat = 72 ∧ (UInt256.ofNat 76).toNat = 76 ∧
    (UInt256.ofNat 82).toNat = 82 ∧ (UInt256.ofNat 114).toNat = 114 ∧ (UInt256.ofNat 118).toNat = 118 ∧
    (UInt256.ofNat 122).toNat = 122 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The memory the digest block (pc 9–122) leaves holds the 122 bytes of `dIn`. -/
theorem mem9_read (ee : ExecutionEnv) (m : ByteArray) (hsz : ee.calldata.size = 1966) :
    (leanXmssVerifier_block_9_memory (ee := ee) (mem := m)).readWithPadding 0 122 =
      bs (dIn ee.calldata.toList) := by
  have hl : ee.calldata.toList.length = 1966 := by simp [Reasoning.Theory.byteArray_toList_eq, hsz]
  apply read_eq_bs _ _ _ _ (by simp [dIn, sl_length', hl, frame_length, be_length, param, pkRoot])
  intro j hj
  unfold leanXmssVerifier_block_9_memory
  obtain ⟨t0, t4, t18, t36, t54, t68, t72, t76, t82, t114, t118, -⟩ := toNat_lits
  rw [eWord_eq, show (⟨0⟩ : UInt256) = UInt256.ofNat 0 from rfl]
  simp only [mb_wword, t0, t4, t18, t36, t54, t68, t76, t82, t114, t118, Nat.zero_add]
  simp only [dIn, param, pkRoot, getD_app, sl_length', hl, frame_length, List.length_append,
    show 94 ≤ 1966 by norm_num, show 36 ≤ 1966 by norm_num, show 18 ≤ 1966 by norm_num,
    show 72 ≤ 1966 by norm_num, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero]
  split_ifs <;> first | omega | skip
  all_goals first
    | (rw [u8_cdl _ _ _ (by omega), getD_sl, if_pos (by omega)])
    | ((rw [wbyte_shl _ 112 14 _ rfl (by norm_num) (by omega), if_pos (by omega), u8_cdl _ _ _ (by omega),
        getD_sl, if_pos (by omega)]) <;> (congr 1; omega))
    | ((rw [wbyte_shl _ 224 28 _ rfl (by norm_num) (by omega), if_pos (by omega),
        wbyte_shr _ 224 28 _ rfl (by norm_num) (by omega), if_pos (by omega), u8_cdl _ _ _ (by omega),
        getD_sl, if_pos (by omega)]) <;> (congr 1; omega))
    | (rw [frame_bytes _ (by omega)])
    | exact be4_word _ _ (leafIdx_lt _) (by omega)

/-! ## The head of the trace -/

theorem u256_xor_self (a : UInt256) : UInt256.xor a a = UInt256.ofNat 0 := by
  cases a with
  | mk v =>
    apply u256_inj
    show (v.xor v).val = (UInt256.ofNat 0).toNat
    simp only [Fin.xor]
    show (v.val ^^^ v.val) % UInt256.size = 0 % UInt256.size
    rw [Nat.xor_self]

theorem u256_xor_eq_zero {a b : UInt256} (h : UInt256.xor a b = UInt256.ofNat 0) : a = b := by
  by_contra hne; exact u256_xor_ne_zero_of_ne hne h

/-- The top 18 bytes of the word `w` are `D`. -/
def wtop (w : UInt256) (D : Bytes) : Prop := ∀ j < 18, (D.getD j 0).toNat = wbyte w j

theorem dig_eq (C : Bytes) : dig C = (kec (dIn C)).take 18 := rfl

theorem kec_getD (L : Bytes) (j : Nat) : (kec L).getD j 0 = mb (KEC (bs L)) j := by
  rw [mb_eq_getD]; rfl

/-- The digest word has the digest in its top 18 bytes. -/
theorem wtop_digest (ee : ExecutionEnv) (m : ByteArray) (hsz : ee.calldata.size = 1966) :
    wtop (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) (leanXmssVerifier_block_9_memory (ee := ee) (mem := m)))
      (dig ee.calldata.toList) := by
  intro j hj
  rw [wbyte_keccakWord _ _ _ _ (by omega), u256_zero_toNat', show (UInt256.ofNat 122).toNat = 122 from rfl,
    mem9_read ee m hsz, dig_eq, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj,
    ← List.getD_eq_getElem?_getD, kec_getD]

theorem digitSum_wtop {w : UInt256} {D : Bytes} (h : wtop w D) :
    digitSum D = ((List.range 18).map fun j => Swar.ds (wbyte w j)).sum := by
  rw [Swar.digitSum_eq]
  congr 1; apply List.map_congr_left; intro j hj
  rw [h j (List.mem_range.mp hj)]

theorem codeword_iff {w : UInt256} {D : Bytes} (h : wtop w D) (X : UInt256)
    (hX : X.toNat = ((List.range 18).map fun j => Swar.ds (wbyte w j)).sum) :
    UInt256.xor (UInt256.ofNat 147) X = UInt256.ofNat 0 ↔ digitSum D = 147 := by
  rw [digitSum_wtop h, ← hX]
  constructor
  · intro hx; rw [← u256_xor_eq_zero hx]; rfl
  · intro hx
    have hX147 : X = UInt256.ofNat 147 := u256_inj (by rw [hx]; rfl)
    rw [hX147, u256_xor_self]

/-! ## pc 0 to the chain loop (pc 261) -/

/-- The digest word, the key index and `P` (left-aligned) at pc 123. -/
abbrev kwD (ee : ExecutionEnv) : UInt256 :=
  keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 122) (leanXmssVerifier_block_9_memory (ee := ee) (mem := ByteArray.empty))
abbrev eW (ee : ExecutionEnv) : UInt256 := UInt256.ofNat (leafIdx ee.calldata.toList)
abbrev pW (ee : ExecutionEnv) : UInt256 :=
  UInt256.shiftLeft (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 112)
/-- The memory at the head of the chain loop. -/
abbrev mem261 (ee : ExecutionEnv) : ByteArray :=
  leanXmssVerifier_block_210_memory (mem := leanXmssVerifier_block_9_memory (ee := ee) (mem := ByteArray.empty))
    (x1 := eW ee) (x2 := pW ee)

section
variable {ee : ExecutionEnv} {g : Sat256} {s0 : State} {σ : AccountMap}

theorem trace_badlen
    (h : RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hs : ee.calldata.size ≠ 1966) (hsz : ee.calldata.size < UInt256.size) :
    RDrev fork leanXmssVerifierBytecode g s0 := by
  refine leanXmssVerifier_block_698 (by simp) (leanXmssVerifier_block_0_taken (by simp) ?_ h)
  apply u256_xor_ne_zero_of_ne
  intro he
  have hh := congrArg UInt256.toNat he
  rw [u256_toNat_lit _ (by norm_num), ofNat_toNat_mod, Nat.mod_eq_of_lt hsz] at hh
  exact hs hh.symm

theorem trace_digest
    (h : RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 0) [] ByteArray.empty (UInt256.ofNat 0)
      ByteArray.empty σ 0 0)
    (hs : ee.calldata.size = 1966) :
    ∃ aw k C, RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) [kwD ee, eW ee, pW ee]
      (leanXmssVerifier_block_9_memory (ee := ee) (mem := ByteArray.empty)) aw ByteArray.empty σ k C := by
  have hx : UInt256.xor (UInt256.ofNat 1966) (UInt256.ofNat ee.calldata.size) = UInt256.ofNat 0 := by
    rw [hs]; exact u256_xor_self _
  obtain ⟨aw, k, C, h9⟩ := leanXmssVerifier_block_0_fallthrough_packed (by simp) hx h
  obtain ⟨aw, k, C, h123⟩ := leanXmssVerifier_block_9_packed (by simp) h9
  have hst : leanXmssVerifier_block_9_stack (ee := ee) (mem := ByteArray.empty) (R := []) =
      [kwD ee, eW ee, pW ee] := by
    unfold leanXmssVerifier_block_9_stack
    simp only [List.cons.injEq]
    exact ⟨rfl, eWord_eq _, trivial⟩
  rw [hst] at h123
  exact ⟨aw, k, C, h123⟩

theorem trace_codeword_fail {aw : UInt256} {k C : Nat}
    (h : RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) [kwD ee, eW ee, pW ee]
      (leanXmssVerifier_block_9_memory (ee := ee) (mem := ByteArray.empty)) aw ByteArray.empty σ k C)
    (hs : ee.calldata.size = 1966) (hd : digitSum (dig ee.calldata.toList) ≠ 147) :
    RDrev fork leanXmssVerifierBytecode g s0 :=
  leanXmssVerifier_block_698 (by simp) (leanXmssVerifier_block_123_taken (by simp)
    (fun hx => hd ((codeword_iff (wtop_digest ee _ hs) _ (Swar.codeword_byte _)).mp hx)) h)

theorem trace_to_loop {aw : UInt256} {k C : Nat}
    (h : RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 123) [kwD ee, eW ee, pW ee]
      (leanXmssVerifier_block_9_memory (ee := ee) (mem := ByteArray.empty)) aw ByteArray.empty σ k C)
    (hs : ee.calldata.size = 1966) (hd : digitSum (dig ee.calldata.toList) = 147) :
    ∃ aw k C, RD fork leanXmssVerifierBytecode ee g s0 (UInt256.ofNat 261)
      [⟨0⟩, ⟨0⟩, kwD ee, eW ee, pW ee] (mem261 ee) aw ByteArray.empty σ k C := by
  have h210 := leanXmssVerifier_block_123_fallthrough (by simp)
    ((codeword_iff (wtop_digest ee _ hs) _ (Swar.codeword_byte _)).mpr hd) h
  exact ⟨_, _, _, leanXmssVerifier_block_210 (by simp) h210⟩

end

end Benchmarks.LeanXMSS
