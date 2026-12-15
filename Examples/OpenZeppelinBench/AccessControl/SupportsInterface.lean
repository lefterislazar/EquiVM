import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Reasoning.EVMWord
import Examples.OpenZeppelinBench.AccessControl.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySimpa false

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl `supportsInterface(bytes4)` proof

The body is a pure ERC165 check:
`interfaceId == 0x7965db0b || interfaceId == 0x01ffc9a7`.
-/

abbrev supportsInterfaceWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev supportsInterfaceBytes (I : ExecutionEnv) : List UInt8 :=
  ((I.calldata.toList.drop 4).take 32).take 4

abbrev supportsInterfaceStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "interfaceId" (.fixedBytes bytes4Width (supportsInterfaceBytes I))

abbrev supportsInterfaceMask : UInt256 :=
  UInt256.lnot (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨224⟩) ⟨1⟩)

abbrev iaccessControlIdWord : UInt256 :=
  UInt256.shiftLeft (⟨0x7965db0b⟩ : UInt256) ⟨224⟩

abbrev ierc165IdWord : UInt256 :=
  UInt256.shiftLeft (⟨0x01ffc9a7⟩ : UInt256) ⟨224⟩

abbrev supportsInterfaceResult (I : ExecutionEnv) : Bool :=
  (supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]) ||
    (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7])

abbrev supportsInterfaceResultWord (I : ExecutionEnv) : UInt256 :=
  if supportsInterfaceResult I then ⟨1⟩ else ⟨0⟩


theorem accessControlFixedBytes4_beq (xs ys : List UInt8) :
    (Value.fixedBytes bytes4Width xs == Value.fixedBytes bytes4Width ys) = (xs == ys) := by
  simp [BEq.beq, listUInt8_decide_eq_beq]


theorem supportsInterfaceWord_toNat {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    (supportsInterfaceWord I).toNat =
      fromBytesBigEndian ((I.calldata.toList.drop 4).take 32) := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hlen : ((I.calldata.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have hword :
      ABI.bytesToWord ((I.calldata.toList.drop 4).take 32) = supportsInterfaceWord I := by
    simpa [supportsInterfaceWord, calldataWord] using
      decode_word_at_eq I.calldata 4 (by omega) (by norm_num)
  rw [← hword]
  exact bytesToWord_toNat_of_len _ hlen


theorem supportsInterfaceMask_toNat :
    supportsInterfaceMask.toNat = 2 ^ 256 - 2 ^ 224 := by
  decide

theorem supportsInterfaceClean_of_mod_zero (w : UInt256)
    (hmod : w.toNat % 2 ^ 224 = 0) :
    UInt256.land w supportsInterfaceMask = w := by
  apply u256_inj
  show Nat.land w.toNat supportsInterfaceMask.toNat % UInt256.size = w.toNat
  rw [supportsInterfaceMask_toNat]
  rw [natLandClearLow224 w.toNat (by exact w.val.isLt)]
  have hdiv := Nat.div_add_mod w.toNat (2 ^ 224)
  rw [show w.toNat / 2 ^ 224 * 2 ^ 224 = w.toNat by omega]
  exact Nat.mod_eq_of_lt w.val.isLt

theorem supportsInterfaceModZero_of_padding {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ()) :
    (supportsInterfaceWord I).toNat % 2 ^ 224 = 0 := by
  let xs := (I.calldata.toList.drop 4).take 32
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hxsLen : xs.length = 32 := by
    dsimp [xs]
    rw [List.length_take, List.length_drop, htlen]
    omega
  have htailLen : (xs.drop 4).length = 28 := by
    rw [List.length_drop, hxsLen]
  have htailTake : (xs.drop 4).take 28 = xs.drop 4 :=
    List.take_of_length_le (by rw [htailLen])
  have htailAll : (xs.drop 4).all (· == 0) = true := by
    unfold zeroPadding? readBytes? at hpad
    have hlen : ((xs.drop 4).take 28).length = 28 := by rw [htailTake, htailLen]
    rw [if_pos hlen] at hpad
    rw [htailTake] at hpad
    by_cases hall : (xs.drop 4).all (· == 0) = true
    · exact hall
    · simp [hall] at hpad
      simpa using hpad
  have htailZero : fromBytesBigEndian (xs.drop 4) = 0 :=
    (fromBytesBigEndian_zero_iff_all_zero (xs.drop 4)).mpr htailAll
  have hword := supportsInterfaceWord_toNat (I := I) hsz36
  rw [hword]
  change fromBytesBigEndian xs % 2 ^ 224 = 0
  rw [show xs = xs.take 4 ++ xs.drop 4 from (List.take_append_drop 4 xs).symm]
  rw [fromBytesBigEndian_append, htailLen, htailZero]
  rw [show 8 * 28 = 224 by norm_num, Nat.add_zero]
  exact Nat.mul_mod_left _ _

theorem supportsInterfaceEqOne_of_padding {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ()) :
    UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨1⟩ := by
  have hclean :
      UInt256.land (supportsInterfaceWord I) supportsInterfaceMask = supportsInterfaceWord I :=
    supportsInterfaceClean_of_mod_zero _
      (supportsInterfaceModZero_of_padding hsz36 hpad)
  rw [hclean]
  exact uInt256_eq_self _

theorem supportsInterfaceModNeZero_of_padding_none {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none) :
    (supportsInterfaceWord I).toNat % 2 ^ 224 ≠ 0 := by
  let xs := (I.calldata.toList.drop 4).take 32
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hxsLen : xs.length = 32 := by
    dsimp [xs]
    rw [List.length_take, List.length_drop, htlen]
    omega
  have htailLen : (xs.drop 4).length = 28 := by
    rw [List.length_drop, hxsLen]
  have htailTake : (xs.drop 4).take 28 = xs.drop 4 :=
    List.take_of_length_le (by rw [htailLen])
  have htailAllFalse : (xs.drop 4).all (· == 0) = false := by
    unfold zeroPadding? readBytes? at hpad
    have hlen : ((xs.drop 4).take 28).length = 28 := by rw [htailTake, htailLen]
    rw [if_pos hlen] at hpad
    rw [htailTake] at hpad
    by_cases hall : (xs.drop 4).all (· == 0) = true
    · simp [hall] at hpad
      exfalso
      rcases hpad with ⟨x, hxmem, hxne⟩
      have hallProp : ∀ x ∈ xs.drop 4, x = 0 := by simpa using hall
      exact hxne (hallProp x hxmem)
    · exact Bool.eq_false_iff.mpr hall
  have htailNZ : fromBytesBigEndian (xs.drop 4) ≠ 0 := by
    intro hz
    have hall := (fromBytesBigEndian_zero_iff_all_zero (xs.drop 4)).mp hz
    rw [hall] at htailAllFalse
    contradiction
  have htailBound : fromBytesBigEndian (xs.drop 4) < 2 ^ 224 := by
    have hb := fromBytesBigEndian_bound (xs.drop 4)
    rw [htailLen] at hb
    simpa using hb
  have hword := supportsInterfaceWord_toNat (I := I) hsz36
  rw [hword]
  change fromBytesBigEndian xs % 2 ^ 224 ≠ 0
  rw [show xs = xs.take 4 ++ xs.drop 4 from (List.take_append_drop 4 xs).symm]
  rw [fromBytesBigEndian_append, htailLen]
  intro hmod
  have htailMod : fromBytesBigEndian (xs.drop 4) % 2 ^ 224 = 0 := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hmod
  have htailZero : fromBytesBigEndian (xs.drop 4) = 0 := by
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by omega))
  exact htailNZ htailZero

theorem supportsInterfaceModZero_of_land_eq (w : UInt256)
    (hclean : UInt256.land w supportsInterfaceMask = w) :
    w.toNat % 2 ^ 224 = 0 := by
  have ht := congrArg UInt256.toNat hclean
  change Nat.land w.toNat supportsInterfaceMask.toNat % UInt256.size = w.toNat at ht
  rw [supportsInterfaceMask_toNat] at ht
  have hclear := natLandClearLow224 w.toNat (by exact w.val.isLt)
  rw [hclear] at ht
  have hsmall : w.toNat / 2 ^ 224 * 2 ^ 224 < UInt256.size :=
    lt_of_le_of_lt (by
      simpa [Nat.mul_comm] using! Nat.mul_div_le w.toNat (2 ^ 224)) w.val.isLt
  rw [Nat.mod_eq_of_lt hsmall] at ht
  have hdiv := Nat.div_add_mod w.toNat (2 ^ 224)
  omega


theorem supportsInterfaceEqZero_of_padding_none {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none) :
    UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩ := by
  apply uInt256_eq_zero_of_ne
  intro heq
  have hword :
      supportsInterfaceWord I =
        UInt256.land (supportsInterfaceWord I) supportsInterfaceMask :=
    uInt256_eq_one_eq heq
  exact (supportsInterfaceModNeZero_of_padding_none hsz36 hpad)
    (supportsInterfaceModZero_of_land_eq _ hword.symm)

theorem supportsInterfaceMaskedWord_toNat {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask).toNat =
      fromBytesBigEndian (supportsInterfaceBytes I) * 2 ^ 224 := by
  let xs := (I.calldata.toList.drop 4).take 32
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have hxsLen : xs.length = 32 := by
    dsimp [xs]
    rw [List.length_take, List.length_drop, htlen]
    omega
  have htailLen : (xs.drop 4).length = 28 := by rw [List.length_drop, hxsLen]
  have htailBound : fromBytesBigEndian (xs.drop 4) < 2 ^ 224 := by
    have hb := fromBytesBigEndian_bound (xs.drop 4)
    rw [htailLen] at hb
    simpa using hb
  have hxsBound : fromBytesBigEndian xs < 2 ^ 256 := by
    have hb := fromBytesBigEndian_bound xs
    rw [hxsLen] at hb
    simpa using hb
  have hword := supportsInterfaceWord_toNat (I := I) hsz36
  change Nat.land (supportsInterfaceWord I).toNat supportsInterfaceMask.toNat % UInt256.size = _
  rw [hword]
  change Nat.land (fromBytesBigEndian xs) supportsInterfaceMask.toNat % UInt256.size =
    fromBytesBigEndian (xs.take 4) * 2 ^ 224
  rw [supportsInterfaceMask_toNat]
  rw [natLandClearLow224 (fromBytesBigEndian xs) hxsBound]
  have hsplit :
      fromBytesBigEndian xs =
        fromBytesBigEndian (xs.take 4) * 2 ^ 224 + fromBytesBigEndian (xs.drop 4) := by
    calc
      fromBytesBigEndian xs =
          fromBytesBigEndian (xs.take 4 ++ xs.drop 4) := by
        exact congrArg fromBytesBigEndian (List.take_append_drop 4 xs).symm
      _ = fromBytesBigEndian (xs.take 4) * 2 ^ 224 + fromBytesBigEndian (xs.drop 4) := by
        rw [fromBytesBigEndian_append, htailLen]
  rw [hsplit]
  have hdiv :
      (fromBytesBigEndian (xs.take 4) * 2 ^ 224 + fromBytesBigEndian (xs.drop 4)) /
          2 ^ 224 = fromBytesBigEndian (xs.take 4) := by
    omega
  rw [hdiv]
  have hheadBound : fromBytesBigEndian (xs.take 4) < 2 ^ 32 := by
    have hb := fromBytesBigEndian_bound (xs.take 4)
    have hheadLen : (xs.take 4).length = 4 := by rw [List.length_take, hxsLen]; rfl
    rw [hheadLen] at hb
    simpa using hb
  have hprodLt : fromBytesBigEndian (xs.take 4) * 2 ^ 224 < UInt256.size := by
    have hlt : fromBytesBigEndian (xs.take 4) * 2 ^ 224 < 2 ^ 32 * 2 ^ 224 :=
      Nat.mul_lt_mul_of_pos_right hheadBound (by positivity)
    simpa [UInt256.size, Nat.pow_add] using hlt
  rw [Nat.mod_eq_of_lt hprodLt]

theorem supportsInterfaceBytes_length {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    (supportsInterfaceBytes I).length = 4 := by
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  simp [supportsInterfaceBytes, List.length_take, List.length_drop, htlen]
  omega

theorem iaccessControlIdWord_toNat :
    iaccessControlIdWord.toNat = fromBytesBigEndian [0x79, 0x65, 0xdb, 0x0b] * 2 ^ 224 := by
  decide

theorem ierc165IdWord_toNat :
    ierc165IdWord.toNat = fromBytesBigEndian [0x01, 0xff, 0xc9, 0xa7] * 2 ^ 224 := by
  decide

theorem supportsInterfaceEq_accessControl {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    UInt256.eq iaccessControlIdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) =
      if (supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]) then ⟨1⟩ else ⟨0⟩ := by
  by_cases h : supportsInterfaceBytes I = [0x79, 0x65, 0xdb, 0x0b]
  · have hbeq : (supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]) = true := by
      rw [h]
      decide
    rw [hbeq]
    have heq :
        iaccessControlIdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      apply u256_inj
      rw [iaccessControlIdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36, h]
    rw [heq]
    exact uInt256_eq_self _
  · have hbeq : (supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      exact h (eq_of_beq hb)
    rw [hbeq]
    apply uInt256_eq_zero_of_ne
    intro heq1
    have heq :
        iaccessControlIdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      by_contra hne
      simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, hne, decide_false,
        Bool.false_eq_true, ↓reduceIte] at heq1
      exact absurd heq1 (by decide)
    have hn :
        fromBytesBigEndian (supportsInterfaceBytes I) =
          fromBytesBigEndian [0x79, 0x65, 0xdb, 0x0b] := by
      have ht := congrArg UInt256.toNat heq
      rw [iaccessControlIdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36] at ht
      omega
    exact h (fromBytesBigEndian_inj4 (supportsInterfaceBytes_length hsz36) rfl hn)

theorem supportsInterfaceEq_erc165 {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    UInt256.eq ierc165IdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) =
      if (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) then ⟨1⟩ else ⟨0⟩ := by
  by_cases h : supportsInterfaceBytes I = [0x01, 0xff, 0xc9, 0xa7]
  · have hbeq : (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = true := by
      rw [h]
      decide
    rw [hbeq]
    have heq :
        ierc165IdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      apply u256_inj
      rw [ierc165IdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36, h]
    rw [heq]
    exact uInt256_eq_self _
  · have hbeq : (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      exact h (eq_of_beq hb)
    rw [hbeq]
    apply uInt256_eq_zero_of_ne
    intro heq1
    have heq :
        ierc165IdWord =
          UInt256.land (supportsInterfaceWord I) supportsInterfaceMask := by
      by_contra hne
      simp only [UInt256.eq, UInt256.fromBool, Bool.toUInt256, hne, decide_false,
        Bool.false_eq_true, ↓reduceIte] at heq1
      exact absurd heq1 (by decide)
    have hn :
        fromBytesBigEndian (supportsInterfaceBytes I) =
          fromBytesBigEndian [0x01, 0xff, 0xc9, 0xa7] := by
      have ht := congrArg UInt256.toNat heq
      rw [ierc165IdWord_toNat, supportsInterfaceMaskedWord_toNat hsz36] at ht
      omega
    exact h (fromBytesBigEndian_inj4 (supportsInterfaceBytes_length hsz36) rfl hn)

theorem supportsInterfaceResultWord_norm (I : ExecutionEnv) :
    UInt256.isZero (UInt256.isZero (supportsInterfaceResultWord I)) =
      supportsInterfaceResultWord I := by
  by_cases h : supportsInterfaceResult I <;> simp [supportsInterfaceResultWord, h] <;> decide

theorem supportsInterfaceSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem accessControlDispatch_supportsInterface {cd : ByteArray}
    (hsel : ((⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some supportsInterfaceTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x01, 0xff, 0xc9, 0xa7]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [defaultAdminRoleTransition, getRoleAdminTransition, grantRoleTransition,
      hasRoleTransition, renounceRoleTransition, revokeRoleTransition])
    (post := []) rfl rfl ?_ (by rw [selectorOf, supportsInterfaceSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, defaultAdminRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, getRoleAdminSelectorBytes, hcd]; decide
  · rw [selectorOf, grantRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, hasRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, renounceRoleSelectorBytes, hcd]; decide
  · rw [selectorOf, revokeRoleSelectorBytes, hcd]; decide

theorem accessControlDecode_supportsInterface_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ()) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata =
        some (supportsInterfaceStore I) := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = some (supportsInterfaceStore I)
  simpa [supportsInterfaceStore, supportsInterfaceBytes, calldataBytes4Arg, bytes4, bytes4Width,
    abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_ok (cd := I.calldata) (x := "interfaceId") hsz36 hbig hpad

theorem accessControlDecode_supportsInterface_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = none
  simpa [bytes4, bytes4Width, abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_none_short (cd := I.calldata) (x := "interfaceId") hsz4 hshort

theorem accessControlDecode_supportsInterface_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = none
  simpa [bytes4, bytes4Width, abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_none_huge (cd := I.calldata) (x := "interfaceId") hbig

theorem accessControlDecode_supportsInterface_none_pad {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none) :
    decodeCalldata (supportsInterfaceTransition.params.map Param.name)
      (transitionSignature supportsInterfaceTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["interfaceId"] [bytes4] I.calldata = none
  simpa [bytes4, bytes4Width, abiBytes4, abiBytes4Width] using
    decodeCalldata_bytes4_none_pad (cd := I.calldata) (x := "interfaceId") hsz36 hbig hpad

theorem accessControlSupportsInterfaceBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (supportsInterfaceStore I)
      supportsInterfaceTransition.body
      (.returned { contract := contract, locals := supportsInterfaceStore I } evm
        (some [(.bool (supportsInterfaceResult I))])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine (ABlock.start.requireStep (evalCallvalueEq_true hwv)).returns ?_
  by_cases hac : supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]
  · simp [supportsInterfaceStore, supportsInterfaceResult, iaccessControlId, ierc165Id, evalExpr?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, evalBinaryOp?,
      accessControlFixedBytes4_beq, hac]
  · simp [supportsInterfaceStore, supportsInterfaceResult, iaccessControlId, ierc165Id, evalExpr?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, evalBinaryOp?,
      accessControlFixedBytes4_beq, hac]

/-! ## EVM traces over the block summaries -/

open accessControlBenchBlocks in
/-- The external wrapper (block 126) enters the `bytes4` decoder at pc 853. -/
theorem accessControlSupportsInterfaceX_toDecoder {σ A I} {g : Sat256}
    {sel : UInt256}
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨126⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) (UInt256.ofNat 853)
      [UInt256.ofNat 4, UInt256.ofNat I.calldata.size, UInt256.ofNat 140, UInt256.ofNat 145, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd⟩ := hreach
  exact ⟨_, _, accessControlBench_block_126 (by rd_stack) rd⟩

open accessControlBenchBlocks in
/-- The decoder (blocks 853, 869, 892) and the wrapper (block 140) reach the internal body. -/
theorem accessControlSupportsInterfaceX_decoded {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ())
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨126⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) ⟨299⟩
      [supportsInterfaceWord I, ⟨145⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hclean : UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨1⟩ :=
    supportsInterfaceEqOne_of_padding hsz36 hpad
  obtain ⟨_, _, rd853⟩ := accessControlSupportsInterfaceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  have rd869 := accessControlBench_block_853_taken (by rd_stack)
    (by erw [solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize]; decide) rd853
  have rd892 := accessControlBench_block_869_taken (by rd_stack) (by
    show UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) ≠ ⟨0⟩
    rw [hclean]
    decide) rd869
  have rd140 := accessControlBench_block_892 (by rd_stack) (by jump_dest) rd892
  exact ⟨_, _, accessControlBench_block_140 (by rd_stack) rd140⟩

open accessControlBenchBlocks in
/-- The internal ERC165 check (blocks 299, 326, 347) returns the result word to pc 145. -/
theorem accessControlSupportsInterfaceX_body {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨299⟩
      [supportsInterfaceWord I, ⟨145⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork accessControlBenchBytecode I g (initState σ g A I) ⟨145⟩
      [supportsInterfaceResultWord I, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd299⟩ := hreach
  have hac := supportsInterfaceEq_accessControl (I := I) hsz36
  have herc := supportsInterfaceEq_erc165 (I := I) hsz36
  by_cases hAC : (supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]) = true
  · have hACeq : UInt256.eq iaccessControlIdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨1⟩ := by
      simpa [hAC] using hac
    have hresult : supportsInterfaceResultWord I = ⟨1⟩ := by
      simp [supportsInterfaceResultWord, supportsInterfaceResult, hAC]
    have rd347 := accessControlBench_block_299_taken (by rd_stack) (by
      show UInt256.eq iaccessControlIdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) ≠ ⟨0⟩
      rw [hACeq]
      decide) rd299
    exact ⟨_, _, (accessControlBench_block_347 (by rd_stack) (by jump_dest) rd347).acCast
      (by
        change UInt256.eq iaccessControlIdWord
          (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) :: [sel] = _
        rw [hACeq, hresult]) rfl rfl⟩
  · have hACfalse : (supportsInterfaceBytes I == [0x79, 0x65, 0xdb, 0x0b]) = false :=
      Bool.eq_false_iff.mpr hAC
    have hACeq : UInt256.eq iaccessControlIdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩ := by
      simpa [hACfalse] using hac
    have hresult :
        UInt256.eq ierc165IdWord
            (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) =
          supportsInterfaceResultWord I := by
      by_cases h165 : (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = true
      · simp [supportsInterfaceResultWord, supportsInterfaceResult, hACfalse, h165] at *
        simpa [h165] using herc
      · have h165false :
            (supportsInterfaceBytes I == [0x01, 0xff, 0xc9, 0xa7]) = false :=
          Bool.eq_false_iff.mpr h165
        simp [supportsInterfaceResultWord, supportsInterfaceResult, hACfalse, h165false] at *
        simpa [h165false] using herc
    have rd326 := accessControlBench_block_299_fallthrough (by rd_stack) (by
      show UInt256.eq iaccessControlIdWord
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩
      exact hACeq) rd299
    have rd347 := accessControlBench_block_326 (by rd_stack) rd326
    exact ⟨_, _, (accessControlBench_block_347 (by rd_stack) (by jump_dest) rd347).acCast
      (by
        change UInt256.eq (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask)
          ierc165IdWord :: [sel] = _
        rw [uInt256_eq_comm, hresult]) rfl rfl⟩

theorem accessControlX_supportsInterface {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some ())
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨126⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork accessControlBenchBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (supportsInterfaceResultWord I)) := by
  obtain ⟨_, _, rd145⟩ := accessControlSupportsInterfaceX_body
    (σ := σ) (A := A) (g := g) (sel := sel) hsz36
    (accessControlSupportsInterfaceX_decoded hsz36 hsize hszhi hpad hreach)
  have r := acReturnBool145 rd145 acMem_free (by rd_stack)
  rwa [supportsInterfaceResultWord_norm] at r

open accessControlBenchBlocks in
theorem accessControlSupportsInterfaceX_shortarg {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨126⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd853⟩ := accessControlSupportsInterfaceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact accessControlBench_block_866 (by rd_stack)
    (accessControlBench_block_853_fallthrough (by rd_stack)
      (by erw [solcDecodeLenCheckShort_4_32 hsz4 hshort hsize]; decide) rd853)

open accessControlBenchBlocks in
theorem accessControlSupportsInterfaceX_hugearg {σ A I} {g : Sat256}
    {sel : UInt256}
    (_hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨126⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  obtain ⟨_, _, rd853⟩ := accessControlSupportsInterfaceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  exact accessControlBench_block_866 (by rd_stack)
    (accessControlBench_block_853_fallthrough (by rd_stack)
      (by erw [solcDecodeLenCheckHuge_4_32 hbig hsize]; decide) rd853)

open accessControlBenchBlocks in
theorem accessControlSupportsInterfaceX_badpad {σ A I} {g : Sat256}
    {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = none)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I g
      (initState σ g A I) ⟨126⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork accessControlBenchBytecode g (initState σ g A I) := by
  have hclean : UInt256.eq (supportsInterfaceWord I)
      (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩ :=
    supportsInterfaceEqZero_of_padding_none hsz36 hpad
  obtain ⟨_, _, rd853⟩ := accessControlSupportsInterfaceX_toDecoder
    (σ := σ) (A := A) (g := g) (sel := sel) hreach
  have rd869 := accessControlBench_block_853_taken (by rd_stack)
    (by erw [solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize]; decide) rd853
  exact accessControlBench_block_889 (by rd_stack)
    (accessControlBench_block_869_fallthrough (by rd_stack) (by
      show UInt256.eq (supportsInterfaceWord I)
        (UInt256.land (supportsInterfaceWord I) supportsInterfaceMask) = ⟨0⟩
      exact hclean) rd869)

theorem accessControlSupportsInterfaceBody {σ A I}
    {g : UInt256}
    (hcode : I.code = accessControlBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x01, 0xff, 0xc9, 0xa7]⟩)
    (hreach : ∃ k C, RD fork accessControlBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨126⟩
      [accessControlSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract
      σ g A I := by
  have hsz4 := supportsInterfaceSelector_size (by simpa [selIs] using hsel)
  have hd := accessControlDispatch_supportsInterface (cd := I.calldata) (by
    simpa [selIs] using hsel)
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · cases hpad : zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 with
      | none =>
          have hdec := accessControlDecode_supportsInterface_none_pad
            (I := I) hsz36 hbig hpad
          exact (accessControlSupportsInterfaceX_badpad (g := Sat256.ofUInt256 g)
              hsz36 hsize hbig hpad hreach)
            |>.reEquivDecodingFailed hcode hd hdec
      | some _ =>
          have hpadSome :
              zeroPadding? ((I.calldata.toList.drop 4).take 32) 4 28 = some () := by
            simpa using hpad
          have hdec := accessControlDecode_supportsInterface_ok
            (I := I) hsz36 hbig hpadSome
          have hbody :
              ExecTransitionBody fork config contract
                (initState σ (Sat256.ofUInt256 g) A I)
                (supportsInterfaceStore I)
                supportsInterfaceTransition.body
                (.returned { contract := contract, locals := supportsInterfaceStore I }
                  (initState σ (Sat256.ofUInt256 g) A I)
                  (some [(.bool (supportsInterfaceResult I))])) := by
            exact accessControlSupportsInterfaceBodyReturns
              (initState σ (Sat256.ofUInt256 g) A I) I
              (by simp only [initState]; exact hwv)
          exact (accessControlX_supportsInterface (g := Sat256.ofUInt256 g)
              hsz36 hsize hbig hpadSome hreach)
            |>.reEquivExecution hcode hd hdec hbody
              (returnEquiv_of_encode (by
                by_cases hr : supportsInterfaceResult I
                · simpa [supportsInterfaceResultWord, hr] using boolTrueReturnEncodingAC
                · simpa [boolTy, supportsInterfaceResultWord, hr] using boolFalseReturnEncoding))
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := accessControlDecode_supportsInterface_none_huge (I := I) hbigge
      exact (accessControlSupportsInterfaceX_hugearg (g := Sat256.ofUInt256 g)
          hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 36 := by omega
    have hdec := accessControlDecode_supportsInterface_none_short (I := I) hsz4 hshort
    exact (accessControlSupportsInterfaceX_shortarg (g := Sat256.ofUInt256 g)
        hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end OpenZeppelinBench.AccessControl
