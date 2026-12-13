import Examples.StringStoreLite.SetMem
import Examples.StringStoreLite.ClearCurrent

/-!
# StringStoreLite — `set(string)`: reading the old header and clearing stale words

The storage write (pc 1350) loads the new length from memory, decodes the old header of slot 0
(pc 1384 → 869; a malformed header panics), and — when the old value was long and longer than the
new one — zeroes the old data words past those the new value will use (pc 1200 → 1257, then the
loop at pc 1164, whose body is solc's `update_storage_value(slot, 0)` at pc 1173 → 1184).
-/

namespace StringStoreLite

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Examples.StringStoreLite.RuntimeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The first data word the stale-word clearing starts at: all of them for a short new value,
    past the new value's words for a long one. -/
def cleanStart (lN : Nat) : Nat := if lN < 32 then 0 else (lN + 31) / 32

/-- How many stale data words the write clears. -/
def cleanCount (oN lN : Nat) : Nat :=
  if oN ≤ 31 ∨ oN ≤ lN then 0 else (oN + 31) / 32 - cleanStart lN

/-- The data area of slot 0. -/
abbrev dataBase : U256 := keccak (wordBytes 0)

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {rdata : ByteArray} {st : TransactionState}
include hF

/-- The head of the write (pc 1350 → 1384): the new length is read back from memory. -/
theorem writeTo869 {L : U256} {pay mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 64 ≤ 1024) (hm : SMem mem L pay) (hLmax : L.toNat ≤ ABI.solcMaxU64)
    (h : RD fork stringStoreLiteBytecode msg g e0 1350 (0 :: 128 :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 869 (hdr0 st msg :: 1394 :: L :: 0 :: 128 :: R)
      mem rdata st C' := by
  have r1359 := ssl_block_769 hF (by simp; omega) hm.len (by jump_dest)
    (ssl_block_1350 hF (by simp; omega) h)
  have r1384 := ssl_block_1359_taken hF (by simp; omega) (by
    rw [ugt_zero (by rw [show (0xffffffffffffffff : U256).toNat = ABI.solcMaxU64 by decide]; exact hLmax),
      isZero_zero]; decide) r1359
  obtain ⟨_, -, r⟩ := ssl_block_1384 hF (by simp; omega) r1384
  exact ⟨_, r⟩

/-- One iteration of the stale-word loop (pc 1164 → 1123): the zero value computed for the slot
    `s + i`, about to be stored. -/
theorem cleanTo1123 {i s cnt : U256} {mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 40 ≤ 1024) (hlt : isZero (lessThan i cnt) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (i :: s :: cnt :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 1123
      (0 :: 0 :: (s + i) :: 0 :: 0 :: 1157 :: 0 :: (s + i) :: 0 :: 1184 :: i :: s :: cnt :: R)
      mem rdata st C' := by
  have r1173 := ssl_block_1164_fallthrough hF (by simp; omega) hlt h
  have r1138 := ssl_block_1173 hF (by simp; omega) r1173
  have r1131 := ssl_block_1138 hF (by simp; omega) r1138
  have r1146 := ssl_block_1131 hF (by simp; omega) (by jump_dest) r1131
  have r1094 := ssl_block_1146 hF (by simp; omega) r1146
  have r1052 := ssl_block_1094 hF (by simp; omega) r1094
  have r720 := ssl_block_1052 hF (by simp; omega) r1052
  have r1068 := ssl_block_720 hF (by simp; omega) (by jump_dest) r720
  have r1043 := ssl_block_1068 hF (by simp; omega) r1068
  have r1073 := ssl_block_1043 hF (by simp; omega) (by jump_dest) r1043
  have r720' := ssl_block_1073 hF (by simp; omega) r1073
  have r1078 := ssl_block_720 hF (by simp; omega) (by jump_dest) r720'
  have r1103 := ssl_block_1078 hF (by jump_dest) r1078
  have r1085 := ssl_block_1103 hF (by simp; omega) r1103
  have r1115 := ssl_block_1085 hF (by simp; omega) (by jump_dest) r1085
  obtain ⟨_, -, r962⟩ := ssl_block_1115 hF (by simp; omega) r1115
  have r950 := ssl_block_962 hF (by simp; omega) r962
  have r1009 := ssl_block_950 hF (by simp; omega) (by jump_dest) r950
  have r950' := ssl_block_1009 hF (by simp; omega) r1009
  have r1019 := ssl_block_950 hF (by simp; omega) (by jump_dest) r950'
  have r1123 := ssl_block_1019 hF (by simp; omega) (by jump_dest) r1019
  have hval : ∀ w : U256, bitwiseOr (bitwiseAnd w (bitwiseNot (bitwiseShl ((0 : U256) * 8)
      (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : U256))))
      (bitwiseAnd (bitwiseShl ((0 : U256) * 8) 0) (bitwiseShl ((0 : U256) * 8)
      (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : U256))) = 0 := by
    intro w
    rw [show bitwiseNot (bitwiseShl ((0 : U256) * 8)
      (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : U256)) = 0 by decide,
      show bitwiseShl ((0 : U256) * 8) 0 = 0 by decide, uint256_land_zero_right,
      uint256_land_zero_left, uint256_lor_zero_left]
  simp only [ssl_block_1019_stack, hval] at r1123
  exact ⟨_, r1123⟩

/-- One full iteration of the stale-word loop: slot `s + i` zeroed. -/
theorem cleanBody {i s cnt : U256} {mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 40 ≤ 1024) (hstatic : msg.isStatic = false)
    (hlt : isZero (lessThan i cnt) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (i :: s :: cnt :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 1164 ((i + 1) :: s :: cnt :: R) mem rdata
      (sstoreState st msg.currentTarget (U256.toBeBytes (s + i)) 0) C' := by
  obtain ⟨_, r⟩ := cleanTo1123 hF hR hlt h
  obtain ⟨_, -, r1157⟩ := ssl_block_1123 hF (by simp; omega) hstatic (by jump_dest) r
  have r1184 := ssl_block_1157 hF (by jump_dest) r1157
  exact ⟨_, ssl_block_1184 hF (by simp; omega) r1184⟩

/-- Static mode: the loop's first `SSTORE` (pc 1125) halts. -/
theorem cleanStatic {i s cnt : U256} {mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 40 ≤ 1024) (hstatic : msg.isStatic = true)
    (hlt : isZero (lessThan i cnt) = 0)
    (h : RD fork stringStoreLiteBytecode msg g e0 1164 (i :: s :: cnt :: R) mem rdata st C) :
    RDstatic fork msg e0 := by
  obtain ⟨_, r⟩ := cleanTo1123 hF hR hlt h
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code hF (t := 1123) rfl
  have r1 := r.jumpdest d0.head
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by simp; omega)
  have d2 := d1.next 1 rfl
  exact r2.sstoreStatic d2.head hstatic

/-- The stale-word loop (pc 1164): `cnt` slots from `s` zeroed. -/
theorem cleanLoop {s cnt : U256} {mem : ByteArray} {R : List U256} (hR : R.length + 40 ≤ 1024)
    (hstatic : msg.isStatic = false) (τ0 : TransactionState) :
    ∀ v j C, j + v = cnt.toNat →
      RD fork stringStoreLiteBytecode msg g e0 1164 (BitVec.ofNat 256 j :: s :: cnt :: R) mem
        rdata (clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j) C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 1195
        (BitVec.ofNat 256 cnt.toNat :: s :: cnt :: R) mem rdata
        (clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) cnt.toNat) C' := by
  intro v j C hj h
  have hcnt := cnt.isLt
  have hexit : ∀ j, j + 0 = cnt.toNat → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 1164 (BitVec.ofNat 256 j :: s :: cnt :: R) mem
        rdata (clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j) C →
      ∃ C', RD fork stringStoreLiteBytecode msg g e0 1195 (BitVec.ofNat 256 j :: s :: cnt :: R)
        mem rdata (clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j) C' := by
    intro j hj C h
    exact ⟨_, ssl_block_1164_taken hF (by simp; omega)
      (by rw [ult_zero (by rw [ulit_toNat' _ (by omega)]; omega), isZero_zero]; decide) h⟩
  have hbody : ∀ v j, j + (v + 1) = cnt.toNat → ∀ C,
      RD fork stringStoreLiteBytecode msg g e0 1164 (BitVec.ofNat 256 j :: s :: cnt :: R) mem
        rdata (clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j) C →
      ∃ j' C', j' + v = cnt.toNat ∧ RD fork stringStoreLiteBytecode msg g e0 1164
        (BitVec.ofNat 256 j' :: s :: cnt :: R) mem rdata
        (clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j') C' := by
    intro v j hj C h
    obtain ⟨_, r⟩ := cleanBody hF hR hstatic
      (by rw [ult_one (by rw [ulit_toNat' _ (by omega)]; omega)]; decide) h
    have e := clearDataWordsForwardFrom_succ_last (base := s) (owner := msg.currentTarget)
      (τ := τ0) 0 j
    rw [Nat.zero_add] at e
    rw [← e, BitVec.add_comm (BitVec.ofNat 256 j) 1, u256_one_add_ofNat] at r
    exact ⟨j + 1, _, by omega, r⟩
  obtain ⟨a', C', ha', r⟩ := RD.whileLoopGen (α := Nat) 1164 1195 (fun v j => j + v = cnt.toNat)
    (fun j => BitVec.ofNat 256 j :: s :: cnt :: R) (fun _ => mem) (fun _ => rdata)
    (fun j => clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j)
    (fun j => BitVec.ofNat 256 j :: s :: cnt :: R) (fun _ => mem) (fun _ => rdata)
    (fun j => clearDataWordsForwardFrom msg.currentTarget τ0 s (BitVec.ofNat 256 0) j)
    hexit hbody v j hj C h
  simp only [Nat.add_zero] at ha'
  subst ha'
  exact ⟨C', r⟩

/-- The stale-word clearing (pc 1394 → 1405) when there is nothing to clear. -/
theorem cleanSkip {O L : U256} {mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 64 ≤ 1024) (hskip : O.toNat ≤ 31 ∨ O.toNat ≤ L.toNat)
    (h : RD fork stringStoreLiteBytecode msg g e0 1394 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    ∃ C', RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R) mem rdata st C' := by
  have r1200 := ssl_block_1394 hF (by simp; omega) h
  by_cases h31 : O.toNat ≤ 31
  · have r1278 := ssl_block_1200_taken hF (by simp; omega)
      (by rw [ugt_zero (by rw [show (31 : U256).toNat = 31 from rfl]; omega), isZero_zero]; decide) r1200
    exact ⟨_, ssl_block_1278 hF (by jump_dest) r1278⟩
  · have hle : O.toNat ≤ L.toNat := hskip.resolve_left h31
    have r1210 := ssl_block_1200_fallthrough hF (by simp; omega)
      (by rw [ugt_one (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]; decide) r1200
    have r1277 := ssl_block_1210_taken hF (by simp; omega)
      (by rw [ugt_zero hle, isZero_zero]; decide) r1210
    exact ⟨_, ssl_block_1278 hF (by jump_dest) (ssl_block_1277 hF r1277)⟩

/-- The stale-word clearing when the old value is long and longer than the new: at the loop
    (pc 1164), the slot range computed. -/
theorem cleanTo1164 {O L : U256} {mem : ByteArray} {R : List U256} {C : Nat}
    (hR : R.length + 64 ≤ 1024) (hmod : mem.size % 32 = 0)
    (hO : O.toNat < 2 ^ 255) (hL : L.toNat ≤ ABI.solcMaxU64)
    (h31 : ¬ O.toNat ≤ 31) (hOL : ¬ O.toNat ≤ L.toNat)
    (h : RD fork stringStoreLiteBytecode msg g e0 1394 (O :: L :: 0 :: 128 :: R) mem rdata st C) :
    ∃ (R' : List U256) (C' : Nat), R'.length = R.length + 13 ∧
      (∀ C, RD fork stringStoreLiteBytecode msg g e0 1195
          (BitVec.ofNat 256 (cleanCount O.toNat L.toNat) ::
            (dataBase + BitVec.ofNat 256 (cleanStart L.toNat)) ::
            BitVec.ofNat 256 (cleanCount O.toNat L.toNat) :: R') (writeWord mem 0 0) rdata st C →
        ∃ C', RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R)
          (writeWord mem 0 0) rdata st C') ∧
      (∀ (τ : TransactionState) C (x : U256), RD fork stringStoreLiteBytecode msg g e0 1195
          (x :: (dataBase + BitVec.ofNat 256 (cleanStart L.toNat)) ::
            BitVec.ofNat 256 (cleanCount O.toNat L.toNat) :: R') (writeWord mem 0 0) rdata τ C →
        ∃ C', RD fork stringStoreLiteBytecode msg g e0 1405 (O :: L :: 0 :: 128 :: R)
          (writeWord mem 0 0) rdata τ C') ∧
      RD fork stringStoreLiteBytecode msg g e0 1164
        (0 :: (dataBase + BitVec.ofNat 256 (cleanStart L.toNat)) ::
          BitVec.ofNat 256 (cleanCount O.toNat L.toNat) :: R') (writeWord mem 0 0) rdata st C' := by
  unfold ABI.solcMaxU64 at hL
  have r1200 := ssl_block_1394 hF (by simp; omega) h
  have r1210 := ssl_block_1200_fallthrough hF (by simp; omega)
    (by rw [ugt_one (by rw [show (31 : U256).toNat = 31 from rfl]; omega)]; decide) r1200
  have r1218 := ssl_block_1210_fallthrough hF (by simp; omega)
    (by rw [ugt_one (by omega)]; decide) r1210
  have r917 := ssl_block_1218 hF (by simp; omega) r1218
  have r1226 := ssl_block_917 hF (by simp; omega) (holds_writeWord hmod 0 0) (size_wordBytes _)
    (by jump_dest) r917
  have r935 := ssl_block_1226 hF (by simp; omega) r1226
  have r1235 := ssl_block_935 hF (by simp; omega) (by jump_dest) r935
  have r935' := ssl_block_1235 hF (by simp; omega) r1235
  have r1244 := ssl_block_935 hF (by simp; omega) (by jump_dest) r935'
  have hOw : (div (O + 31) 32).toNat = (O.toNat + 31) / 32 := u256_div_add31_toNat_of_lt_sign hO
  have hLw : (div (L + 31) 32).toNat = (L.toNat + 31) / 32 :=
    u256_div_add31_toNat_of_lt_sign (by omega)
  -- the start word and the count
  have hcnt : ∀ st0 : U256, st0.toNat = cleanStart L.toNat →
      div (O + 31) 32 - st0 = BitVec.ofNat 256 (cleanCount O.toNat L.toNat) := by
    intro st0 hst
    apply BitVec.eq_of_toNat_eq
    have hle : cleanStart L.toNat ≤ (O.toNat + 31) / 32 := by
      unfold cleanStart; split <;> omega
    rw [BitVec.toNat_sub, hOw, hst, ulit_toNat' _ (by unfold cleanCount; split <;> omega)]
    unfold cleanCount
    rw [ite_eq_right (by omega)]
    omega
  by_cases hs : L.toNat < 32
  · have r1254 := ssl_block_1244_fallthrough hF (by simp; omega)
      (by rw [ult_one (by rw [u256_32_toNat]; omega)]; decide) r1244
    have r1257 := ssl_block_1254 hF (by simp; omega) r1254
    have r1162 := ssl_block_1257 hF (by simp; omega) r1257
    have r1164 := ssl_block_1162 hF (by simp; omega) r1162
    have e0' : (0 : U256) = BitVec.ofNat 256 (cleanStart L.toNat) := by
      unfold cleanStart; rw [ite_eq_left hs]; rfl
    dsimp only [ssl_block_1162_stack, ssl_block_1257_stack, ssl_block_1254_stack, ssl_block_935_stack,
      ssl_block_1235_stack, ssl_block_1226_stack, ssl_block_917_stack, ssl_block_917_memory,
      ssl_block_1218_stack, ssl_block_1394_stack] at r1164
    rw [hcnt 0 (by unfold cleanStart; rw [ite_eq_left hs]; rfl),
      show dataBase + (0 : U256) = dataBase + BitVec.ofNat 256 (cleanStart L.toNat) by
        rw [← e0']] at r1164
    refine ⟨_, _, by simp, ?_, ?_, r1164⟩
    · intro C h1195
      exact ⟨_, ssl_block_1278 hF (by jump_dest)
        (ssl_block_1277 hF (ssl_block_1272 hF (ssl_block_1195 hF (by jump_dest) h1195)))⟩
    · intro τ C x h1195
      exact ⟨_, ssl_block_1278 hF (by jump_dest)
        (ssl_block_1277 hF (ssl_block_1272 hF (ssl_block_1195 hF (by jump_dest) h1195)))⟩
  · have r1257 := ssl_block_1244_taken hF (by simp; omega)
      (by rw [ult_zero (by rw [u256_32_toNat]; omega), isZero_zero]; decide) r1244
    have r1162 := ssl_block_1257 hF (by simp; omega) r1257
    have r1164 := ssl_block_1162 hF (by simp; omega) r1162
    have e0' : div (L + 31) 32 = BitVec.ofNat 256 (cleanStart L.toNat) := by
      unfold cleanStart; rw [ite_eq_right hs, ← hLw, u256_ofNat_toNat]
    dsimp only [ssl_block_1162_stack, ssl_block_1257_stack, ssl_block_1254_stack, ssl_block_935_stack,
      ssl_block_1235_stack, ssl_block_1226_stack, ssl_block_917_stack, ssl_block_917_memory,
      ssl_block_1218_stack, ssl_block_1394_stack] at r1164
    rw [hcnt _ (by rw [hLw]; unfold cleanStart; rw [ite_eq_right hs]), e0'] at r1164
    refine ⟨_, _, by simp, ?_, ?_, r1164⟩
    · intro C h1195
      exact ⟨_, ssl_block_1278 hF (by jump_dest)
        (ssl_block_1277 hF (ssl_block_1272 hF (ssl_block_1195 hF (by jump_dest) h1195)))⟩
    · intro τ C x h1195
      exact ⟨_, ssl_block_1278 hF (by jump_dest)
        (ssl_block_1277 hF (ssl_block_1272 hF (ssl_block_1195 hF (by jump_dest) h1195)))⟩

end Runs

end StringStoreLite
