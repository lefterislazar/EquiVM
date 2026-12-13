import Reasoning.ABIComposite
import Reasoning.WordArithmetic

/-!
# ABI word views and compiler bounds

Reusable tuple encoders, raw and padded word views, and bounds connecting compiler calldata
checks to strict and legacy ABI decoders.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

namespace Reasoning.Theory

variable {fork : Fork}

/-- An address taken from a word's low 160 bits ABI-encodes to the masked word. -/
theorem encodeABIValue_maskedAddress (w : U256) :
    encodeABIValue? abiAddress (.address (toAddressMasked (bitwiseAnd w solcAddrMask))) =
      some (U256.toBeBytes (bitwiseAnd w solcAddrMask)).toList := by
  simp only [abiAddress, encodeABIValue?, encodeABIWord?, bind, Option.bind,
    word_of_addressOfNat_eq_mask, solcAddrMask_idem_right]

theorem addrUintUintReturnEncoding (w chop dunk : U256) :
    encodeReturnValues? [abiAddress, abiUInt256, abiUInt256]
      [.address (toAddressMasked (bitwiseAnd w solcAddrMask)),
        .int (Int.ofNat chop.toNat), .int (Int.ofNat dunk.toNat)] =
      some (wordBytes (bitwiseAnd w solcAddrMask) ++
        wordBytes chop ++ wordBytes dunk) := by
  have hencFlip := encodeABIValue_maskedAddress w
  have hencChop := encodeABIValue_uint256 chop
  have hencDunk := encodeABIValue_uint256 dunk
  rw [show wordBytes (bitwiseAnd w solcAddrMask) =
      ((U256.toBeBytes (bitwiseAnd w solcAddrMask)).toList).toByteArray by
    exact toByteArray_eq_toBytesBE (bitwiseAnd w solcAddrMask)]
  rw [show wordBytes chop = ((U256.toBeBytes chop).toList).toByteArray by
    exact toByteArray_eq_toBytesBE chop]
  rw [show wordBytes dunk = ((U256.toBeBytes dunk).toList).toByteArray by
    exact toByteArray_eq_toBytesBE dunk]
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [abiAddress, abiUInt256, abiUInt256] = some 96 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  rw [hencFlip]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiAddress = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencChop]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencDunk]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.append_assoc]

theorem decodeReturnValues_legacyAddressUint256_none_short {out : ByteArray}
    (hshort : out.size < 64) :
    ABI.decodeReturnValuesWithMode? DecodeMode.legacySolc05 [abiAddress, abiUInt256] out =
      none := by
  have hlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  unfold ABI.decodeReturnValuesWithMode?
  rw [abiTupleHeadSize_scalarWords_eq
    (types := [abiAddress, abiUInt256]) (by decide)]
  simp only [bind, Option.bind]
  rw [decodeABIValues_scalarWordsWithMode_eq (mode := DecodeMode.legacySolc05)
    (types := [abiAddress, abiUInt256]) (bytes := out.toList)
    (cursor := 0) (total := 32 * [abiAddress, abiUInt256].length)
    (by decide) (by simp)]
  cases hdec : decodeScalarWordsWithMode? DecodeMode.legacySolc05
      [abiAddress, abiUInt256] out.toList 0 with
  | none => rfl
  | some values =>
      have hlenDecoded :=
        decodeScalarWordsWithMode?_some_length (mode := DecodeMode.legacySolc05)
          (types := [abiAddress, abiUInt256]) (bytes := out.toList)
          (cursor := 0) (values := values) (by omega) hdec
      rw [hlen] at hlenDecoded
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hlenDecoded
      omega

theorem decodeABIValues_legacy_none_short {bytes : List UInt8}
    (hshort : bytes.length < 64) :
    decodeABIValues? [abiBytes32, abiBool] bytes 0 0 64 64 DecodeMode.legacySolc05 =
      none := by
  simp only [decodeABIValues?, abiBytes32, abiBytes32Width, abiBool, isDynamicABIType,
    Bool.false_eq_true, if_false, staticABIEncodedSize?, bind, Option.bind, Nat.zero_add]
  by_cases h32 : bytes.length < 32
  · have hnot : ¬ 32 ≤ bytes.length := by omega
    simp [decodeABIValue?, readBytes?, hnot]
  · have htake0 : (bytes.take 32).length = 32 := by
      rw [List.length_take]
      omega
    have htake32n : ¬ ((bytes.drop 32).take 32).length = 32 := by
      rw [List.length_take, List.length_drop]
      omega
    have hbool : decodeABIValue? abiBool bytes 32 DecodeMode.legacySolc05 = none := by
      rw [decodeABIValue_scalarWordWithMode_eq (mode := DecodeMode.legacySolc05)
        (ty := abiBool) (bytes := bytes) (start := 32) (by decide)]
      exact decodeScalarWordWithMode_legacy_bool_none_short (bytes := bytes) (start := 32)
        htake32n
    simp [decodeABIValue?, readBytes?, htake0, hbool]

theorem decode_none_short_aux {out : ByteArray} (hshort : out.size < 64) :
    ABI.decodeReturnValuesWithMode? DecodeMode.legacySolc05 [abiBytes32, abiBool] out =
      none := by
  have hlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  unfold ABI.decodeReturnValuesWithMode?
  rw [show abiTupleHeadSize? [abiBytes32, abiBool] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  rw [decodeABIValues_legacy_none_short (bytes := out.toList) (by omega)]

theorem decodeReturnValues_legacyFiveUint256_none_short {out : ByteArray} (hshort : out.size < 160)
    :
    ABI.decodeReturnValuesWithMode? DecodeMode.legacySolc05
      [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256] out = none := by
  have hlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  unfold ABI.decodeReturnValuesWithMode?
  rw [abiTupleHeadSize_scalarWords_eq
    (types := [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256]) (by decide)]
  simp only [bind, Option.bind]
  rw [decodeABIValues_scalarWordsWithMode_eq (mode := DecodeMode.legacySolc05)
    (types := [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256]) (bytes := out.toList)
    (cursor := 0) (total := 32 * [abiUInt256, abiUInt256, abiUInt256, abiUInt256,
      abiUInt256].length)
    (by decide) (by simp)]
  cases hdec : decodeScalarWordsWithMode? DecodeMode.legacySolc05
      [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256] out.toList 0 with
  | none => rfl
  | some values =>
      have hlenDecoded :=
        decodeScalarWordsWithMode?_some_length (mode := DecodeMode.legacySolc05)
          (types := [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256])
          (bytes := out.toList) (cursor := 0) (values := values) (by omega) hdec
      rw [hlen] at hlenDecoded
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hlenDecoded
      omega

theorem encodeABIValue_address_word (w : U256) :
    encodeABIValue? abiAddress
        (.address (toAddressMasked (bitwiseAnd w solcAddrMask))) =
      some (wordBytes (bitwiseAnd w solcAddrMask)).toList := by
  rw [encodeABIValue_maskedAddress]
  simp [toByteArray_eq_toBytesBE, byteArray_toList_eq]

theorem eip191ByteArray_toList : (⟨#[25, 1]⟩ : ByteArray).toList = [25, 1] := by
  decide +kernel

theorem encodePacked_dynamic_bytes (bytes : ByteArray) :
    encodePackedValue? ABIType.bytes (.bytes bytes) = some bytes.toList := by
  rfl

theorem addressThreeUint256ReturnEncoding (clip chop hole dirt : U256) :
    encodeReturnValues? [abiAddress, abiUInt256, abiUInt256, abiUInt256]
      [.address (toAddressMasked (bitwiseAnd clip solcAddrMask)),
        .int (Int.ofNat chop.toNat), .int (Int.ofNat hole.toNat),
        .int (Int.ofNat dirt.toNat)] =
        some (wordBytes (bitwiseAnd clip solcAddrMask) ++
          wordBytes chop ++ wordBytes hole ++ wordBytes dirt) := by
  have hencAddr := encodeABIValue_maskedAddress clip
  have hencUint := encodeABIValue_uint256
  rw [show wordBytes (bitwiseAnd clip solcAddrMask) =
      ((U256.toBeBytes (bitwiseAnd clip solcAddrMask)).toList).toByteArray by
    exact toByteArray_eq_toBytesBE (bitwiseAnd clip solcAddrMask)]
  rw [show wordBytes chop = ((U256.toBeBytes chop).toList).toByteArray by
    exact toByteArray_eq_toBytesBE chop]
  rw [show wordBytes hole = ((U256.toBeBytes hole).toList).toByteArray by
    exact toByteArray_eq_toBytesBE hole]
  rw [show wordBytes dirt = ((U256.toBeBytes dirt).toList).toByteArray by
    exact toByteArray_eq_toBytesBE dirt]
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [abiAddress, abiUInt256, abiUInt256, abiUInt256] = some 128 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  rw [hencAddr]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiAddress = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencUint chop]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencUint hole]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencUint dirt]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  simp [ByteArray.data_append]

theorem decode_legacyBytes32_address_ok {cd : ByteArray} {x y : Ident}
    (hsz68 : 68 ≤ cd.size) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x, y] [abiBytes32, abiAddress] cd =
      some (((∅ : Store).insert x
        (.fixedBytes abiBytes32Width ((cd.toList.drop 4).take 32))).insert y
        (.address (ByteOrder.toBE 20 (calldataWord cd 36).toNat))) := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have htake4 : ((cd.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have htake36 : ((cd.toList.drop 36).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have hword36 : ABI.bytesToWord ((cd.toList.drop 36).take 32) = calldataWord cd 36 :=
    decode_word_at_eq cd 36 (by omega)
  unfold decodeCalldataWithMode decodeCalldata
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [if_neg (by simp [abiBytes32, abiBytes32Width, abiAddress, isDynamicABIType])]
  simp only [decodeCalldata.decodeArgs]
  rw [show abiTupleHeadSize? [abiBytes32, abiAddress] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  rw [decodeABIValues_bytes32_address_legacy_ok (bytes := cd.toList.drop 4)
    (by simpa using htake4)
    (by simpa [List.drop_drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htake36)]
  rw [if_neg (by rw [List.length_drop, htlen]; omega : ¬ (cd.toList.drop 4).length < 64)]
  simp [decodeCalldata.insertValues]
  rw [hword36]

theorem decode_legacyBytes32_address_none_short {cd : ByteArray}
    {x y : Ident} (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 68) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x, y] [abiBytes32, abiAddress] cd =
      none := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  unfold decodeCalldataWithMode decodeCalldata
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [if_neg (by simp [abiBytes32, abiBytes32Width, abiAddress, isDynamicABIType])]
  simp only [decodeCalldata.decodeArgs]
  rw [show abiTupleHeadSize? [abiBytes32, abiAddress] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  by_cases hbytes : (cd.toList.drop 4).length < 64
  · rw [if_pos hbytes]
  · rw [if_neg hbytes]
    rw [decodeABIValues_bytes32_address_legacy_none_short (bytes := cd.toList.drop 4) (by
      rw [List.length_drop, htlen]
      omega)]

theorem decode_legacyUint256_ok {cd : ByteArray} {x : Ident}
    (hsz36 : 36 ≤ cd.size) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x] [abiUInt256] cd =
      some ((∅ : Store).insert x (.int (Int.ofNat (calldataWord cd 4).toNat))) := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have htake4 : ((cd.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have hword4 : ABI.bytesToWord ((cd.toList.drop 4).take 32) = calldataWord cd 4 :=
    decode_word_at_eq cd 4 (by omega)
  rw [decodeCalldataWithMode_legacyScalarWords_eq (names := [x]) (types := [abiUInt256])
    (cd := cd) (by decide)]
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  simp only [decodeScalarWordsWithMode?]
  rw [decodeScalarWordWithMode_uint256_ok (mode := DecodeMode.legacySolc05)
    (bytes := cd.toList.drop 4) (start := 0) htake4]
  change decodeCalldata.insertValues [x]
      [.int (Int.ofNat (ABI.bytesToWord ((cd.toList.drop 4).take 32)).toNat)] ∅ =
    some ((∅ : Store).insert x (.int (Int.ofNat (calldataWord cd 4).toNat)))
  rw [hword4]
  simp [decodeCalldata.insertValues]

theorem decode_legacyUint256_none_short {cd : ByteArray} {x : Ident}
    (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 36) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x] [abiUInt256] cd = none := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  rw [decodeCalldataWithMode_legacyScalarWords_eq (names := [x]) (types := [abiUInt256])
    (cd := cd) (by decide)]
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  simp only [decodeScalarWordsWithMode?]
  have htake0n : ¬ ((cd.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  rw [decodeScalarWordWithMode_uint256_none_short (mode := DecodeMode.legacySolc05)
    (start := 0) (by simpa using htake0n)]
  simp only [Option.bind, bind]

theorem decode_legacyBytes32_uint256_ok {cd : ByteArray} {x y : Ident}
    (hsz68 : 68 ≤ cd.size) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x, y] [abiBytes32, abiUInt256] cd =
      some (((∅ : Store).insert x
        (.fixedBytes abiBytes32Width ((cd.toList.drop 4).take 32))).insert y
        (.int (Int.ofNat (calldataWord cd 36).toNat))) := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have htake4 : ((cd.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have htake36 : ((cd.toList.drop 36).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have hword36 : ABI.bytesToWord ((cd.toList.drop 36).take 32) = calldataWord cd 36 :=
    decode_word_at_eq cd 36 (by omega)
  unfold decodeCalldataWithMode decodeCalldata
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [if_neg (by simp [abiBytes32, abiBytes32Width, abiUInt256, isDynamicABIType])]
  simp only [decodeCalldata.decodeArgs]
  rw [show abiTupleHeadSize? [abiBytes32, abiUInt256] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  rw [decodeABIValues_bytes32_uint256_legacy_ok (bytes := cd.toList.drop 4)
    (by simpa using htake4)
    (by simpa [List.drop_drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htake36)]
  rw [if_neg (by rw [List.length_drop, htlen]; omega : ¬ (cd.toList.drop 4).length < 64)]
  simp [decodeCalldata.insertValues]
  rw [hword36]

theorem decode_legacyBytes32_uint256_none_short {cd : ByteArray}
    {x y : Ident} (hsz4 : 4 ≤ cd.size) (hshort : cd.size < 68) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x, y] [abiBytes32, abiUInt256] cd =
      none := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  unfold decodeCalldataWithMode decodeCalldata
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [if_neg (by simp [abiBytes32, abiBytes32Width, abiUInt256, isDynamicABIType])]
  simp only [decodeCalldata.decodeArgs]
  rw [show abiTupleHeadSize? [abiBytes32, abiUInt256] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  by_cases hbytes : (cd.toList.drop 4).length < 64
  · rw [if_pos hbytes]
  · rw [if_neg hbytes]
    rw [decodeABIValues_bytes32_uint256_legacy_none_short (bytes := cd.toList.drop 4) (by
      rw [List.length_drop, htlen]
      omega)]

theorem decodeReturnValues_legacyUint256Pair_none_short {out : ByteArray} (hshort : out.size < 64) :
    ABI.decodeReturnValuesWithMode? DecodeMode.legacySolc05 [abiUInt256, abiUInt256] out =
      none := by
  have hlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  unfold ABI.decodeReturnValuesWithMode?
  rw [abiTupleHeadSize_scalarWords_eq (types := [abiUInt256, abiUInt256]) (by decide)]
  simp only [bind, Option.bind]
  rw [decodeABIValues_scalarWordsWithMode_eq (mode := DecodeMode.legacySolc05)
    (types := [abiUInt256, abiUInt256]) (bytes := out.toList) (cursor := 0)
    (total := 32 * [abiUInt256, abiUInt256].length)
    (by decide) (by simp)]
  simp only [decodeScalarWordsWithMode?]
  by_cases hfirst : ((out.toList.drop 0).take 32).length = 32
  · rw [decodeScalarWordWithMode_uint256_ok (mode := DecodeMode.legacySolc05)
      (bytes := out.toList) (start := 0) hfirst]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have htake32n : ¬ ((out.toList.drop 32).take 32).length = 32 := by
      rw [List.length_take, List.length_drop, hlen]
      omega
    rw [decodeScalarWordWithMode_uint256_none_short (mode := DecodeMode.legacySolc05)
      (bytes := out.toList) (start := 32) htake32n]
    simp
  · rw [decodeScalarWordWithMode_uint256_none_short (mode := DecodeMode.legacySolc05)
      (bytes := out.toList) (start := 0) hfirst]
    simp

theorem encodeABIValue_uint256_word (w : U256) :
    encodeABIValue? abiUInt256 (.int (Int.ofNat w.toNat)) =
      some (wordBytes w).toList := by
  have hlt : w.toNat < EVM.twoPow 256 := w.isLt
  have hword : BitVec.ofNat 256 w.toNat = w := u256_ofNat_toNat w
  simp [abiUInt256, abiUInt256Int, encodeABIValue?, encodeABIWord?, hlt, hword,
    toByteArray_eq_toBytesBE, byteArray_toList_eq]

theorem encodeABIValue_bytes32_word (w : U256) :
    encodeABIValue? abiBytes32 (.fixedBytes abiBytes32Width ((U256.toBeBytes w).toList)) =
      some (wordBytes w).toList := by
  have hlen : ((U256.toBeBytes w).toList).length = 32 := by
    simpa [toByteArray_eq_toBytesBE] using length_toBytesBE w
  have hz : zeroBytes 0 = [] := by decide
  simp [abiBytes32, abiBytes32Width, encodeABIValue?, hlen, hz,
    toByteArray_eq_toBytesBE, byteArray_toList_eq]

theorem encodeABIValue_this_address (I : Message fork) :
    encodeABIValue? abiAddress (.address I.currentTarget) =
      some (wordBytes I.currentTarget.toU256).toList := by
  simp [abiAddress, encodeABIValue?, encodeABIWord?, toByteArray_eq_toBytesBE, byteArray_toList_eq]

theorem encodeABIValue_source_address (I : Message fork) :
    encodeABIValue? abiAddress (.address I.caller) =
      some (wordBytes (solcSourceWord I)).toList := by
  simp [abiAddress, encodeABIValue?, encodeABIWord?, solcSourceWord, toByteArray_eq_toBytesBE,
    byteArray_toList_eq]

theorem uint256PairReturnEncoding (first second : U256) :
    encodeReturnValues? [abiUInt256, abiUInt256]
      [.int (Int.ofNat first.toNat), .int (Int.ofNat second.toNat)] =
        some (wordBytes first ++ wordBytes second) := by
  have hencFirst := encodeABIValue_uint256 first
  have hencSecond := encodeABIValue_uint256 second
  rw [show wordBytes first = ((U256.toBeBytes first).toList).toByteArray by
    exact toByteArray_eq_toBytesBE first]
  rw [show wordBytes second = ((U256.toBeBytes second).toList).toByteArray by
    exact toByteArray_eq_toBytesBE second]
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [abiUInt256, abiUInt256] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  rw [hencFirst]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencSecond]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  simp [ByteArray.data_append]

theorem addressUint256PairReturnEncoding (first second : U256) :
    encodeReturnValues? [abiAddress, abiUInt256]
      [.address (toAddressMasked (bitwiseAnd first solcAddrMask)),
        .int (Int.ofNat second.toNat)] =
        some (wordBytes (bitwiseAnd first solcAddrMask) ++
          wordBytes second) := by
  have hencFirst := encodeABIValue_maskedAddress first
  have hencSecond := encodeABIValue_uint256 second
  rw [show wordBytes (bitwiseAnd first solcAddrMask) =
      ((U256.toBeBytes (bitwiseAnd first solcAddrMask)).toList).toByteArray by
    exact toByteArray_eq_toBytesBE (bitwiseAnd first solcAddrMask)]
  rw [show wordBytes second = ((U256.toBeBytes second).toList).toByteArray by
    exact toByteArray_eq_toBytesBE second]
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [abiAddress, abiUInt256] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  rw [hencFirst]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiAddress = false by decide]
  unfold encodeABIValuesFrom?
  rw [hencSecond]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  simp [ByteArray.data_append]

theorem decodeCalldata_legacyBytes32_legacyAddress_ok {cd : ByteArray} {x y : Stele.Ident}
    (hsz68 : 68 ≤ cd.size) :
    decodeCalldataWithMode DecodeMode.legacySolc05 [x, y] [abiBytes32, abiAddress] cd =
      some (((∅ : Store).insert x
        (.fixedBytes abiBytes32Width ((cd.toList.drop 4).take 32))).insert y
        (.address (ByteOrder.toBE 20 (calldataWord cd 36).toNat))) := by
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  have htake4 : ((cd.toList.drop 4).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have htake36 : ((cd.toList.drop 36).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, htlen]
    omega
  have hword36 : ABI.bytesToWord ((cd.toList.drop 36).take 32) = calldataWord cd 36 :=
    decode_word_at_eq cd 36 (by omega)
  unfold decodeCalldataWithMode decodeCalldata
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [if_neg (by simp [abiBytes32, abiBytes32Width, abiAddress, isDynamicABIType])]
  simp only
  simp only [decodeCalldata.decodeArgs]
  rw [show abiTupleHeadSize? [abiBytes32, abiAddress] = some 64 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  rw [if_neg (by rw [List.length_drop, htlen]; omega :
    ¬ (cd.toList.drop 4).length < 64)]
  rw [decodeABIValues_bytes32_address_legacy_ok
    (bytes := cd.toList.drop 4)
    (by simpa using htake4)
    (by simpa [List.drop_drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using htake36)]
  rw [show ABI.bytesToWord (((cd.toList.drop 4).drop 32).take 32) =
      calldataWord cd 36 from by
    simpa [List.drop_drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hword36]
  simp [decodeCalldata.insertValues]

theorem uint256FiveReturnEncoding (art rate spot line dust : U256) :
    encodeReturnValues? [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256]
      [.int (Int.ofNat art.toNat), .int (Int.ofNat rate.toNat),
        .int (Int.ofNat spot.toNat), .int (Int.ofNat line.toNat),
        .int (Int.ofNat dust.toNat)] =
        some (wordBytes art ++ wordBytes rate ++ wordBytes spot ++
          wordBytes line ++ wordBytes dust) := by
  rw [show wordBytes art = ((U256.toBeBytes art).toList).toByteArray by
    exact toByteArray_eq_toBytesBE art]
  rw [show wordBytes rate = ((U256.toBeBytes rate).toList).toByteArray by
    exact toByteArray_eq_toBytesBE rate]
  rw [show wordBytes spot = ((U256.toBeBytes spot).toList).toByteArray by
    exact toByteArray_eq_toBytesBE spot]
  rw [show wordBytes line = ((U256.toBeBytes line).toList).toByteArray by
    exact toByteArray_eq_toBytesBE line]
  rw [show wordBytes dust = ((U256.toBeBytes dust).toList).toByteArray by
    exact toByteArray_eq_toBytesBE dust]
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [abiUInt256, abiUInt256, abiUInt256, abiUInt256, abiUInt256] = some 160
    by simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256 art]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256 rate]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256 spot]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256 line]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256 dust]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  simp [ByteArray.data_append]

/-- ABI-encoding a `Proposal` getter return list is exactly `name || voteCount`. -/
theorem bytes32Uint256ReturnEncoding (name count : U256) :
    encodeReturnValues? [abiBytes32, abiUInt256]
      [.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes name).toList),
        .int (Int.ofNat count.toNat)] =
      some (wordBytes name ++ wordBytes count) := by
  have hnameLen : ((U256.toBeBytes name).toList).length = 32 := by
    simpa using length_toBytesBE name
  have hword : BitVec.ofNat 256 count.toNat = count := u256_ofNat_toNat count
  have hlt : count.toNat < EVM.twoPow 256 := by
    exact count.isLt
  have hencName :
      encodeABIValue? abiBytes32 (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes name).toList)) =
        some ((U256.toBeBytes name).toList) := by
    simp only [abiBytes32, abiBytes32Width, encodeABIValue?, hnameLen, zeroBytes]
    simp
  have hencCount := encodeABIValue_uint256 count
  have hhead : abiTupleHeadSize? [abiBytes32, abiUInt256] = some 64 := by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]
  have hdynBytes : isDynamicABIType abiBytes32 = false := by decide
  have hdynUint : isDynamicABIType abiUInt256 = false := by decide
  rw [toByteArray_eq_toBytesBE name, toByteArray_eq_toBytesBE count]
  simp only [encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
    hhead, hencName, hencCount, hdynBytes, hdynUint, bind, Option.bind, Bool.false_eq_true,
      if_false,
    List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

theorem bytes32Uint256ReturnEncoding' (blinded deposit : U256) :
    encodeReturnValues? [abiBytes32, abiUInt256]
      [.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes blinded).toList),
        .int (Int.ofNat deposit.toNat)] =
      some (wordBytes blinded ++ wordBytes deposit) := by
  have hblindedLen : ((U256.toBeBytes blinded).toList).length = 32 := by
    simpa using length_toBytesBE blinded
  have hword : BitVec.ofNat 256 deposit.toNat = deposit := u256_ofNat_toNat deposit
  have hlt : deposit.toNat < EVM.twoPow 256 := by
    exact deposit.isLt
  have hencBlinded :
      encodeABIValue? abiBytes32 (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes blinded).toList)) =
        some ((U256.toBeBytes blinded).toList) := by
    simp only [abiBytes32, abiBytes32Width, encodeABIValue?, hblindedLen, zeroBytes]
    simp
  have hencDeposit := encodeABIValue_uint256 deposit
  have hhead : abiTupleHeadSize? [abiBytes32, abiUInt256] = some 64 := by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBytes32, abiBytes32Width, abiBool]
  have hdynBytes : isDynamicABIType abiBytes32 = false := by decide
  have hdynUint : isDynamicABIType abiUInt256 = false := by decide
  rw [toByteArray_eq_toBytesBE blinded, toByteArray_eq_toBytesBE deposit]
  simp only [encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?,
    hhead, hencBlinded, hencDeposit, hdynBytes, hdynUint, bind, Option.bind,
    Bool.false_eq_true, if_false,
    List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

/-- The 32-byte big-endian ABI encoding of `2^N` (for `N < 256`, so it fits a word) is exactly the
    EVM `RETURN` word `BitVec.ofNat 256 (2^N)`. -/
theorem uint256PowerOfTwoReturnEncoding {N : Nat} (hN : N < 256) :
    encodeReturnValue? abiUInt256 (.int (Int.ofNat (2 ^ N)))
      = some (wordBytes (BitVec.ofNat 256 (2 ^ N))) := by
  have hlt : Int.ofNat (2 ^ N) < Int.ofNat (EVM.twoPow 256) := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_lt, EVM.twoPow]
    exact Nat.pow_lt_pow_right (by norm_num) hN
  -- the single ABI value encodes to the 32 big-endian bytes of `ofNat (2^N)`
  have hval : encodeABIValue? abiUInt256 (.int (Int.ofNat (2 ^ N)))
                = some (U256.toBeBytes (BitVec.ofNat 256 (2 ^ N))).toList := by
    simp only [abiUInt256, encodeABIValue?, encodeABIWord?]
    rw [if_neg (by decide), if_pos ⟨Int.natCast_nonneg _, hlt⟩]; rfl
  have hdyn : isDynamicABIType abiUInt256 = false := rfl
  have hhead : abiTupleHeadSize? [abiUInt256] = some 32 := by
    simp only [abiTupleHeadSize?, staticABIEncodedSize?, isDynamicABIType, abiUInt256, bind,
      Option.bind]
    decide
  exact scalarReturnEncoding hdyn hhead hval

theorem decodeCalldata_string_some {cd : ByteArray} {x : Stele.Ident}
    (hsz36 : 36 ≤ cd.size) (hsizeSign : cd.size < 2 ^ 255)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)
    (hpayload :
      (((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat).length =
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    decodeCalldata [x] [ABIType.string] cd =
      some ((∅ : Store).insert x (.bytes (ByteArray.mk
        (((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
          (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat).toArray))) := by
  unfold decodeCalldata
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  rw [if_neg (by rw [htlen]; omega : ¬ cd.toList.length < 4)]
  rw [if_neg (by
    rintro ⟨_, hhuge⟩
    rw [htlen] at hhuge
    omega)]
  rw [if_neg (by
    rintro ⟨_, hhuge⟩
    rw [List.length_drop, htlen] at hhuge
    omega)]
  rw [if_neg (by
    rintro ⟨_, hhuge⟩
    rw [htlen] at hhuge
    omega)]
  have hreadOff := readNat_drop4_zero_eq_calldataWord (cd := cd) hsz36
  have hreadLen := readNat_drop4_dynamic_eq_calldataWord (cd := cd) hlenWord
  have hpayloadRead := readBytes_drop4_string_payload (cd := cd) hpayload
  have hnotHeadShort : ¬ cd.toList.length - 4 < 32 := by
    rw [htlen]
    omega
  simp [decodeCalldata.decodeArgs, decodeCalldata.insertValues, decodeABIValues?,
    decodeABIValue?, isDynamicABIType, abiTupleHeadSize?, ABI.solcMaxLen, hreadOff, hoffMax,
    hreadLen, hlenMax, hpayloadRead, hnotHeadShort]

/-- The calldata offset of a string argument, plus the selector, as a word. -/
theorem calldataStart_toNat
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat) :
    ((4 : U256) + calldataWord cd 4).toNat = 4 + (calldataWord cd 4).toNat := by
  have h := Nat.le_of_not_gt hoffMax
  simp only [ABI.solcMaxU64] at h
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by simp; omega)

theorem calldataLengthWord_eq_abi
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat) :
    loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 =
      calldataWord cd (4 + (calldataWord cd 4).toNat) := by
  rw [calldataStart_toNat cd hoffMax]

theorem calldataStartPlus31_toNat
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat) :
    (((4 : U256) + calldataWord cd 4) + (31 : U256)).toNat =
      4 + (calldataWord cd 4).toNat + 31 := by
  have h := Nat.le_of_not_gt hoffMax
  simp only [ABI.solcMaxU64] at h
  rw [BitVec.toNat_add, calldataStart_toNat cd hoffMax]
  exact Nat.mod_eq_of_lt (by simp; omega)

theorem calldataStart_slt_one
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hsizeSign : cd.size < 2 ^ 255) :
    signedLessThan ((((4 : U256) + calldataWord cd 4) + (31 : U256)))
        (BitVec.ofNat 256 cd.size) = (1 : U256) := by
  apply slt_lit_one_low hsizeSign
  rw [calldataStartPlus31_toNat cd hoffMax]
  omega

theorem calldataStart_slt_zero_of_size_high
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hsize : cd.size < 2 ^ 256)
    (hsizeSign : ¬ cd.size < 2 ^ 255) :
    signedLessThan ((((4 : U256) + calldataWord cd 4) + (31 : U256)))
        (BitVec.ofNat 256 cd.size) = (0 : U256) := by
  have hoffLeMax : (calldataWord cd 4).toNat ≤ ABI.solcMaxU64 :=
    Nat.le_of_not_gt hoffMax
  apply slt_zero_low_high
  · rw [calldataStartPlus31_toNat cd hoffMax]
    norm_num [ABI.solcMaxU64] at hoffLeMax ⊢
    omega
  · rw [ulit_toNat' cd.size hsize]
    omega

theorem calldataPayloadStart_toNat
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat) :
    (((4 : U256) + calldataWord cd 4) + (32 : U256)).toNat =
      4 + (calldataWord cd 4).toNat + 32 := by
  have h := Nat.le_of_not_gt hoffMax
  simp only [ABI.solcMaxU64] at h
  rw [BitVec.toNat_add, calldataStart_toNat cd hoffMax]
  exact Nat.mod_eq_of_lt (by simp; omega)

theorem calldataLengthMaxWord_zero
    (cd : ByteArray)
    (hlenZero :
      loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 = (0 : U256)) :
    greaterThan
        (loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32)
        (18446744073709551615 : U256) = (0 : U256) := by
  rw [hlenZero]
  decide

theorem calldataPayloadWord_zero
    (cd : ByteArray)
    (hsize : cd.size < 2 ^ 256)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenZero :
      loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 = (0 : U256)) :
    greaterThan
      (((((4 : U256) + calldataWord cd 4) + (32 : U256)) +
        loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256)))
      (BitVec.ofNat 256 cd.size) = (0 : U256) := by
  have hmul :
      loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256) =
        (0 : U256) := by
    rw [hlenZero]
    decide
  apply ugt_zero
  rw [hmul]
  rw [setAddZero_toNat]
  rw [calldataPayloadStart_toNat cd hoffMax]
  rw [ulit_toNat' cd.size hsize]
  exact hlenWord

theorem calldataPayloadShort_size_lt
    (cd : ByteArray)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hpayloadList :
      ((((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat).length ≠
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)) :
    cd.size < 4 + (calldataWord cd 4).toNat + 32 +
      (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat := by
  let off := (calldataWord cd 4).toNat
  let n := (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have hdropLen :
      ((cd.toList.drop 4).drop (off + 32)).length =
        cd.size - (4 + (off + 32)) := by
    rw [List.drop_drop, List.length_drop, htlen]
  have htakeLen :
      (((cd.toList.drop 4).drop (off + 32)).take n).length =
        min n (cd.size - (4 + (off + 32))) := by
    rw [List.length_take, hdropLen]
  have hltRemain : cd.size - (4 + (off + 32)) < n := by
    by_contra hnot
    have hge : n ≤ cd.size - (4 + (off + 32)) := Nat.le_of_not_gt hnot
    apply hpayloadList
    have : (((cd.toList.drop 4).drop (off + 32)).take n).length = n := by
      rw [htakeLen, min_eq_left hge]
    simpa [off, n] using this
  omega

theorem calldataPayloadStartLen_le_of_payload
    (cd : ByteArray)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hpayload :
      ((((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat).length =
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)) :
    4 + (calldataWord cd 4).toNat + 32 +
      (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat ≤ cd.size := by
  let off := (calldataWord cd 4).toNat
  let n := (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have hdropLen :
      ((cd.toList.drop 4).drop (off + 32)).length =
        cd.size - (4 + (off + 32)) := by
    rw [List.drop_drop, List.length_drop, htlen]
  have htakeLen :
      (((cd.toList.drop 4).drop (off + 32)).take n).length =
        min n (cd.size - (4 + (off + 32))) := by
    rw [List.length_take, hdropLen]
  have hnle : n ≤ cd.size - (4 + (off + 32)) := by
    by_contra hnot
    have hlt : cd.size - (4 + (off + 32)) < n := Nat.lt_of_not_ge hnot
    have hmin : min n (cd.size - (4 + (off + 32))) = cd.size - (4 + (off + 32)) :=
      min_eq_right (le_of_lt hlt)
    have hpayload' :
        (((cd.toList.drop 4).drop (off + 32)).take n).length = n := by
      simpa [off, n] using hpayload
    rw [htakeLen, hmin] at hpayload'
    omega
  omega

theorem calldataPayloadWord_zero_of_payload
    (cd : ByteArray)
    (hsize : cd.size < 2 ^ 256)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)
    (hpayload :
      ((((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat).length =
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)) :
    greaterThan
      (((((4 : U256) + calldataWord cd 4) + (32 : U256)) +
        loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256)))
      (BitVec.ofNat 256 cd.size) = (0 : U256) := by
  let off := (calldataWord cd 4).toNat
  let n := (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat
  have hpayloadLe :
      4 + off + 32 + n ≤ cd.size := by
    simpa [off, n, Nat.add_assoc] using
      calldataPayloadStartLen_le_of_payload cd hlenWord hpayload
  have hnLeMax : n ≤ ABI.solcMaxU64 := by
    simpa [n] using Nat.le_of_not_gt hlenMax
  have hmulToNat :
      (loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256)).toNat = n := by
    rw [calldataLengthWord_eq_abi cd hoffMax]
    simp [n]
  have hpayloadEndToNat :
      (((((4 : U256) + calldataWord cd 4) + (32 : U256)) +
        loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256))).toNat =
        4 + off + 32 + n := by
    rw [BitVec.toNat_add]
    rw [calldataPayloadStart_toNat cd hoffMax]
    rw [hmulToNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hpayloadLe hsize)
  apply ugt_zero
  rw [hpayloadEndToNat, ulit_toNat' cd.size hsize]
  exact hpayloadLe

theorem calldataPayloadWord_one_of_payload_short
    (cd : ByteArray)
    (hsize : cd.size < 2 ^ 256)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenWord : 4 + (calldataWord cd 4).toNat + 32 ≤ cd.size)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)
    (hpayloadList :
      ((((cd.toList.drop 4).drop ((calldataWord cd 4).toNat + 32)).take
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat).length ≠
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat)) :
    greaterThan
      (((((4 : U256) + calldataWord cd 4) + (32 : U256)) +
        loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256)))
      (BitVec.ofNat 256 cd.size) = (1 : U256) := by
  let off := (calldataWord cd 4).toNat
  let n := (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat
  have hpayloadShortNat :
      cd.size < 4 + off + 32 + n := by
    simpa [off, n, Nat.add_assoc] using
      calldataPayloadShort_size_lt cd hlenWord hpayloadList
  have hoffLeMax : off ≤ ABI.solcMaxU64 := by
    simpa [off] using Nat.le_of_not_gt hoffMax
  have hnLeMax : n ≤ ABI.solcMaxU64 := by
    simpa [n] using Nat.le_of_not_gt hlenMax
  have hmulToNat :
      (loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256)).toNat = n := by
    rw [calldataLengthWord_eq_abi cd hoffMax]
    simp [n]
  have hpayloadEndToNat :
      (((((4 : U256) + calldataWord cd 4) + (32 : U256)) +
        loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32 * (1 : U256))).toNat =
        4 + off + 32 + n := by
    rw [BitVec.toNat_add]
    rw [calldataPayloadStart_toNat cd hoffMax]
    rw [hmulToNat]
    exact Nat.mod_eq_of_lt (by
      apply lt_size_of_lt_sign
      norm_num [ABI.solcMaxU64] at hoffLeMax hnLeMax ⊢
      omega)
  apply ugt_one
  rw [hpayloadEndToNat, ulit_toNat' cd.size hsize]
  exact hpayloadShortNat

theorem calldataLengthMaxWord_of_abi
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    greaterThan
        (loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32)
        (18446744073709551615 : U256) = (0 : U256) := by
  rw [calldataLengthWord_eq_abi cd hoffMax]
  apply ugt_zero
  rw [show (18446744073709551615 : U256).toNat = ABI.solcMaxU64 by decide]
  exact Nat.le_of_not_gt hlenMax

theorem calldataLengthMaxWord_one_of_abi
    (cd : ByteArray)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord cd 4).toNat)
    (hlenHuge :
      ABI.solcMaxU64 <
        (calldataWord cd (4 + (calldataWord cd 4).toNat)).toNat) :
    greaterThan
        (loadWord cd ((4 : U256) + calldataWord cd 4).toNat 32)
        (18446744073709551615 : U256) = (1 : U256) := by
  rw [calldataLengthWord_eq_abi cd hoffMax]
  apply ugt_one
  rw [show (18446744073709551615 : U256).toNat = ABI.solcMaxU64 by decide]
  exact hlenHuge

/-! ## Addresses read from a word

ABI decoding builds `ByteOrder.toBE 20 n`; the EVM masks the word to its low 160 bits. -/

theorem toBE_twenty_masked {n : Nat} (hn : n < 2 ^ 256) :
    ByteOrder.toBE 20 n = toAddressMasked (bitwiseAnd (BitVec.ofNat 256 n) solcAddrMask) := by
  rw [← addressOfNat_eq_of_masked_word]
  have h := Vector.toList_inj.mp (toList_toAddressMasked (BitVec.ofNat 256 n)).symm
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h

theorem toBE_twenty_zero : ByteOrder.toBE 20 0 = toAddressMasked 0 :=
  Vector.toList_inj.mp (toList_toAddressMasked 0).symm

theorem toBE_twenty_ne_zero {n : Nat} (hn : n < 2 ^ 256)
    (hnz : bitwiseAnd (BitVec.ofNat 256 n) solcAddrMask ≠ 0) :
    ByteOrder.toBE 20 n ≠ ByteOrder.toBE 20 0 := by
  rw [toBE_twenty_masked hn, toBE_twenty_zero, Ne, toAddressMasked_eq_zero_iff,
    solcAddrMask_idem_right]
  exact hnz

theorem ofBE_bufferRead32_lt (o : ByteArray) : ByteOrder.ofBE (bufferRead o 0 32) < 2 ^ 256 := by
  have h := ByteOrder.ofBE_lt (bufferRead o 0 32)
  rwa [bufferRead_length] at h

theorem recoveredAddress_masked {o : ByteArray}
    (ho32 : 32 ≤ o.size) :
    (.address (ByteOrder.toBE 20 (ByteOrder.ofBE (o.extract 0 32).toList)) : Value) =
      .address (toAddressMasked
        (bitwiseAnd (BitVec.ofNat 256 (ByteOrder.ofBE (o.extract 0 32).toList)) solcAddrMask)) := by
  rw [toBE_twenty_masked (fromByteArrayBigEndian_extract0_32_lt ho32)]

theorem recoveredAddress_ne_zero_of_mask_ne_zero {o : ByteArray}
    (ho32 : 32 ≤ o.size)
    (hnz :
      bitwiseAnd (BitVec.ofNat 256 (ByteOrder.ofBE (o.extract 0 32).toList)) solcAddrMask ≠
        (0 : U256)) :
    (.address (ByteOrder.toBE 20 (ByteOrder.ofBE (o.extract 0 32).toList)) : Value) ≠
      .address (ByteOrder.toBE 20 0) := by
  intro h
  exact toBE_twenty_ne_zero (fromByteArrayBigEndian_extract0_32_lt ho32) hnz (Value.address.inj h)

theorem recoveredAddress_eq_zero_of_mask_eq_zero {o : ByteArray}
    (ho32 : 32 ≤ o.size)
    (hzero :
      bitwiseAnd (BitVec.ofNat 256 (ByteOrder.ofBE (o.extract 0 32).toList)) solcAddrMask =
        (0 : U256)) :
    (.address (ByteOrder.toBE 20 (ByteOrder.ofBE (o.extract 0 32).toList)) : Value) =
      .address (ByteOrder.toBE 20 0) := by
  rw [toBE_twenty_masked (fromByteArrayBigEndian_extract0_32_lt ho32), hzero, toBE_twenty_zero]

theorem recoveredPaddedAddress_masked {o : ByteArray} :
    (.address (ByteOrder.toBE 20 (ByteOrder.ofBE (bufferRead o 0 32))) : Value) =
      .address (toAddressMasked (bitwiseAnd (loadWord o 0 32) solcAddrMask)) := by
  rw [toBE_twenty_masked (ofBE_bufferRead32_lt o)]
  rfl

theorem recoveredPaddedAddress_ne_zero_of_mask_ne_zero {o : ByteArray}
    (hnz : bitwiseAnd (loadWord o 0 32) solcAddrMask ≠ (0 : U256)) :
    (.address (ByteOrder.toBE 20 (ByteOrder.ofBE (bufferRead o 0 32))) : Value) ≠
      .address (ByteOrder.toBE 20 0) := by
  intro h
  exact toBE_twenty_ne_zero (ofBE_bufferRead32_lt o) hnz (Value.address.inj h)

theorem recoveredPaddedAddress_eq_zero_of_mask_eq_zero {o : ByteArray}
    (hzero : bitwiseAnd (loadWord o 0 32) solcAddrMask = (0 : U256)) :
    (.address (ByteOrder.toBE 20 (ByteOrder.ofBE (bufferRead o 0 32))) : Value) =
      .address (ByteOrder.toBE 20 0) := by
  rw [toBE_twenty_masked (ofBE_bufferRead32_lt o)]
  change Value.address (toAddressMasked (bitwiseAnd (loadWord o 0 32) solcAddrMask)) = _
  rw [hzero, toBE_twenty_zero]

theorem digestPrefix_toList :
    (ByteArray.mk #[0x19, 0x01]).toList = [0x19, 0x01] := by
  decide +kernel

/-- `decodeABIValues?` for the `(abiBytes32, address)` head tuple under `legacySolc05`.
The legacy solc-0.5 decoder does not enforce the address canonical-form check, so `_hcanon` is
retained only for interface parity with the `modern` lemma. -/
theorem decodeABIValues_bytes32_address_legacy {bytes : List UInt8}
    (hlen0 : (bytes.take 32).length = 32)
    (hlen32 : ((bytes.drop 32).take 32).length = 32)
    (_hcanon : (ABI.bytesToWord ((bytes.drop 32).take 32)).toNat < 2 ^ 160) :
    decodeABIValues? [abiBytes32, .elem .address] bytes 0 0 64 64 DecodeMode.legacySolc05 =
      some ([.fixedBytes abiBytes32Width (bytes.take 32),
        .address (ByteOrder.toBE 20
          (ABI.bytesToWord ((bytes.drop 32).take 32)).toNat)], 64) := by
  simp [decodeABIValues?, abiBytes32, abiBytes32Width, isDynamicABIType,
    staticABIEncodedSize?, decodeABIValue?, readBytes?, hlen0]
  simp [readWord?, readBytes?, decodeABIWord?, hlen32]

theorem calldata_first_word_min_length {I : Message fork} (hsz36 : 36 ≤ I.data.size) :
    min 32 (I.data.toList.length - 4) = abiBytes32Width.val + 1 := by
  have htlen : I.data.toList.length = I.data.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  rw [htlen]; simp [abiBytes32Width]; omega

theorem encodeABIValue_bool (b : Bool) :
    encodeABIValue? (.elem .bool) (.bool b) =
      some (U256.toBeBytes (if b then 1 else 0)).toList := by
  cases b <;> simp [encodeABIValue?, encodeABIWord?]

theorem encodeABIValue_addr_masked (w : U256) :
    encodeABIValue? abiAddress
      (.address (toAddressMasked (bitwiseAnd w solcAddrMask))) =
      some ((U256.toBeBytes (bitwiseAnd w solcAddrMask)).toList) :=
  encodeABIValue_maskedAddress w

theorem encodePacked_bytes32_of_length {bytes : List UInt8}
    (hlen : bytes.length = fixedBytesSize abiBytes32Width) :
    encodePackedValue? abiBytes32 (.fixedBytes abiBytes32Width bytes) = some bytes := by
  simp [encodePackedValue?, abiBytes32, abiBytes32Width, fixedBytesSize, hlen]

theorem encodePacked_uint256' (value : U256) :
    encodePackedValue? abiUInt256 (.int (Int.ofNat value.toNat)) =
      some ((U256.toBeBytes value).toList) := by
  have hword : BitVec.ofNat 256 value.toNat = value := u256_ofNat_toNat value
  have hlt : value.toNat < EVM.twoPow 256 := by
    exact value.isLt
  simp [encodePackedValue?, abiUInt256, abiUInt256Int, encodeABIWord?, hword, hlt]

theorem decodeABIValue_legacy_bytes32_ok {bytes : List UInt8} {start : Nat}
    (hlen : ((bytes.drop start).take 32).length = 32) :
    decodeABIValue? (ABIType.elem (ElemType.bytes abiBytes32Width)) bytes start
        DecodeMode.legacySolc05 =
      some (.fixedBytes abiBytes32Width ((bytes.drop start).take 32), start + 32) := by
  simp only [abiBytes32Width, decodeABIValue?, readBytes?, bind, Option.bind]
  rw [if_pos hlen]
  have htake : List.take 32 ((bytes.drop start).take 32) = (bytes.drop start).take 32 :=
    List.take_of_length_le (by rw [hlen])
  simp [htake]

theorem encodeABIValue_address_ofUInt256_of_canonical (w : U256)
    (hcanon : w.toNat < 2 ^ 160) :
    ABI.encodeABIValue? (.elem .address) (.address (toAddressMasked w)) =
      some ((U256.toBeBytes w).toList) := by
  have h : (toAddressMasked w).toU256 = w :=
    BitVec.eq_of_toNat_eq (by rw [toNat_toU256_toAddressMasked]; exact Nat.mod_eq_of_lt hcanon)
  simp [ABI.encodeABIValue?, ABI.encodeABIWord?, h]

theorem valueToWord_bytes32_toBytesBE (ilk : U256) :
    valueToWord (.fixedBytes abiBytes32Width ((U256.toBeBytes ilk).toList)) = some ilk := by
  have hlen : ((U256.toBeBytes ilk).toList).length = 32 := length_toBytesBE ilk
  have hword := bytesToWord_toBytesBE ilk
  unfold ABI.bytesToWord at hword
  simp [valueToWord, abiBytes32Width, hlen, hword]

theorem decodeABIValues_legacy_ok {bytes : List UInt8}
    (hlen0 : (bytes.take 32).length = 32)
    (hlen32 : ((bytes.drop 32).take 32).length = 32) :
    decodeABIValues? [abiBytes32, abiBool] bytes 0 0 64 64 DecodeMode.legacySolc05 =
      some ([.fixedBytes abiBytes32Width (bytes.take 32),
        .bool (ABI.bytesToWord ((bytes.drop 32).take 32) ≠ (0 : U256))], 64) := by
  have hbytes0 : decodeABIValue? abiBytes32 bytes 0 DecodeMode.legacySolc05 =
      some (.fixedBytes abiBytes32Width (bytes.take 32), 32) := by
    simp [decodeABIValue?, abiBytes32, abiBytes32Width, readBytes?, hlen0]
  by_cases hhas : ABI.bytesToWord ((bytes.drop 32).take 32) = (0 : U256)
  · have hbool : decodeABIValue? abiBool bytes 32 DecodeMode.legacySolc05 =
        some (.bool false, 64) := by
      rw [decodeABIValue_scalarWordWithMode_eq (mode := DecodeMode.legacySolc05)
        (ty := abiBool) (bytes := bytes) (start := 32) (by decide)]
      exact decodeScalarWordWithMode_legacy_bool_false (bytes := bytes) (start := 32)
        hlen32 hhas
    simp only [decodeABIValues?, abiBytes32, abiBytes32Width, abiBool, isDynamicABIType,
      Bool.false_eq_true,
      if_false, staticABIEncodedSize?, bind, Option.bind, Nat.zero_add]
    simp only [abiBytes32, abiBytes32Width] at hbytes0
    simp only [abiBool] at hbool
    rw [hbytes0, hbool]
    simp [hhas]
  · have hbool : decodeABIValue? abiBool bytes 32 DecodeMode.legacySolc05 =
        some (.bool true, 64) := by
      rw [decodeABIValue_scalarWordWithMode_eq (mode := DecodeMode.legacySolc05)
        (ty := abiBool) (bytes := bytes) (start := 32) (by decide)]
      exact decodeScalarWordWithMode_legacy_bool_true (bytes := bytes) (start := 32)
        hlen32 hhas
    simp only [decodeABIValues?, abiBytes32, abiBytes32Width, abiBool, isDynamicABIType,
      Bool.false_eq_true,
      if_false, staticABIEncodedSize?, bind, Option.bind, Nat.zero_add]
    simp only [abiBytes32, abiBytes32Width] at hbytes0
    simp only [abiBool] at hbool
    rw [hbytes0, hbool]
    simpa using hhas


theorem calldata_first_word_length {I : Message fork} (hsz36 : 36 ≤ I.data.size) :
    ((I.data.toList.drop 4).take 32).length = ↑abiBytes32Width + 1 := by
  rw [List.length_take, List.length_drop]
  have htlen : I.data.toList.length = I.data.size := by
    rw [byteArray_toList_eq, Array.length_toList]
    rfl
  rw [htlen]
  simp [abiBytes32Width]
  omega

/-- Every successful ABI encoding of a `abiBytes32` value is exactly one 32-byte word. -/
theorem encodeABIValue_bytes32_length {v : Value} {bs : List UInt8}
    (h : ABI.encodeABIValue? abiBytes32 v = some bs) : bs.length = 32 := by
  cases v <;> simp [abiBytes32, abiBytes32Width, ABI.encodeABIValue?, ABI.encodeABIWord?] at h
  case fixedBytes n bytes =>
    rcases h with ⟨⟨rfl, hlen⟩, hbs⟩
    subst bs
    simp [ABI.zeroBytes, hlen]

/-- A successful ABI encoding of a `abiBytes32[]` element tail has one 32-byte word per element. -/
theorem encodeABIStaticArrayElems_bytes32_length {vs : List Value} {elemBytes : List UInt8}
    (h : ABI.encodeABIStaticArrayElems? abiBytes32 vs = some elemBytes) :
    elemBytes.length = 32 * vs.length := by
  induction vs generalizing elemBytes with
  | nil =>
      simp [ABI.encodeABIStaticArrayElems?] at h
      subst elemBytes
      simp
  | cons v rest ih =>
      simp [ABI.encodeABIStaticArrayElems?] at h
      rcases hv : ABI.encodeABIValue? abiBytes32 v with _ | enc <;> simp [hv] at h
      rcases hr : ABI.encodeABIStaticArrayElems? abiBytes32 rest with _ | encRest <;>
        simp [hr] at h
      subst elemBytes
      have henc := encodeABIValue_bytes32_length (v := v) (bs := enc) hv
      have hrest := ih hr
      simp [henc, hrest]
      omega

theorem encodePacked_bytes32' (secret : U256) :
    encodePackedValue? abiBytes32
      (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes secret).toList)) =
        some ((U256.toBeBytes secret).toList) := by
  have hlen := length_toBytesBE secret
  simp [encodePackedValue?, abiBytes32, abiBytes32Width, fixedBytesSize, hlen]

theorem valueToKey_bytes32_of_length {bs : List UInt8}
    (hlen : bs.length = 32) :
    valueToKey? (.fixedBytes abiBytes32Width bs) = some (.fixedBytes abiBytes32Width bs) := by
  simpa [valueToKey?, abiBytes32Width, hlen]

theorem valueToKey_bytes32_toBytesBE (w : U256) :
    valueToKey? (.fixedBytes abiBytes32Width ((U256.toBeBytes w).toList)) =
      some (.fixedBytes abiBytes32Width ((U256.toBeBytes w).toList)) := by
  have hlen : ((U256.toBeBytes w).toList).length = 32 := by
    simpa using length_toBytesBE w
  exact valueToKey_bytes32_of_length hlen

theorem valueToKey_address (a : Address) :
    valueToKey? (.address a) = some (.address a) := by
  rfl

theorem listUInt8_decide_eq_beq (xs ys : List UInt8) :
    decide (xs = ys) = (xs == ys) := by
  by_cases h : xs = ys
  · subst ys
    simp
  · have hb : (xs == ys) = false := by
      exact beq_eq_false_iff_ne.mpr h
    simp [h, hb]

theorem ofBE_zero_iff_all_zero (xs : List UInt8) :
    ByteOrder.ofBE xs = 0 ↔ xs.all (· == 0) = true := by
  induction xs using List.reverseRecOn with
  | nil => simp [ByteOrder.ofBE_eq_foldl]
  | append_singleton xs x ih =>
      rw [ByteOrder.ofBE_append_singleton, List.all_append, Bool.and_eq_true, ← ih]
      simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
      constructor
      · intro h
        exact ⟨by omega, UInt8.toNat_inj.mp (by simp; omega)⟩
      · rintro ⟨h1, rfl⟩
        simp [h1]

theorem bytesToWord_toNat_of_len (xs : List UInt8) (hlen : xs.length = 32) :
    (ABI.bytesToWord xs).toNat = ByteOrder.ofBE xs := by
  unfold ABI.bytesToWord
  have h := ByteOrder.ofBE_lt xs
  rw [hlen] at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using h)]

theorem list_drop_take_full_chunk_succ (xs : List UInt8) (i fuel : Nat) :
    (xs.drop (32 * i)).take (32 * (fuel + 1)) =
      (xs.drop (32 * i)).take 32 ++
        (xs.drop (32 * (i + 1))).take (32 * fuel) := by
  rw [show 32 * (fuel + 1) = 32 + 32 * fuel by omega]
  rw [List.take_add]
  rw [List.drop_drop]
  rw [show 32 * i + 32 = 32 * (i + 1) by omega]

theorem readNat_drop4_eq_calldataWord_add {I : Message fork} {headOff : Nat}
    (h : 4 + headOff + 32 ≤ I.data.size) :
    readNat? (I.data.toList.drop 4) headOff =
      some (calldataWord I.data (4 + headOff)).toNat := by
  rw [byteArray_toList_eq]
  exact readNat_drop4_eq_calldataWord h

theorem decodeReturnValues_legacyUInt256UInt256_none_short {out : ByteArray}
    (hshort : out.size < 64) :
    ABI.decodeReturnValuesWithMode? DecodeMode.legacySolc05 [abiUInt256, abiUInt256] out =
      none := by
  exact Reasoning.Theory.decodeReturnValues_legacyUint256Pair_none_short hshort

/-- The selector word is the big-endian number of the first four bytes of call data. -/
theorem selector_toNat_readBytes4 (cd : ByteArray) :
    (bitwiseShr (224 : U256) (calldataWord cd 0)).toNat = ByteOrder.ofBE (bufferRead cd 0 4) := by
  rw [selector_loadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h := ByteOrder.ofBE_lt (bufferRead cd 0 4)
  rw [bufferRead_length] at h
  exact lt_of_lt_of_le h (by decide)

theorem selectorWord_short_mod_256_zero {cd : ByteArray}
    (hshort : cd.size < 4) :
    (bitwiseShr (224 : U256) (calldataWord cd 0)).toNat % 256 = 0 := by
  rw [selector_toNat_readBytes4, show (4 : Nat) = 3 + 1 from rfl, bufferRead_add]
  have hlast : bufferRead cd (0 + 3) 1 = [0] := by
    rw [bufferRead_eq]
    simp [byteAtOrZero_of_size_le (show cd.size ≤ 0 + 3 + 0 by omega)]
  rw [hlast, ByteOrder.ofBE_append_singleton]
  simp

theorem selectorWord_ne_of_short {cd : ByteArray} {sel : U256}
    (hshort : cd.size < 4) (hlow : sel.toNat % 256 ≠ 0) :
    bitwiseShr (224 : U256) (calldataWord cd 0) ≠ sel := by
  intro heq
  have hmod := selectorWord_short_mod_256_zero (cd := cd) hshort
  rw [heq] at hmod
  exact hlow hmod

theorem selectorWord_ne_of_selector_false
    {cd : ByteArray} {sel : U256} {c0 c1 c2 c3 : UInt8}
    (hsz : 4 ≤ cd.size)
    (hselNat : ByteOrder.ofBE [c0, c1, c2, c3] = sel.toNat)
    (hfalse : ((⟨#[c0, c1, c2, c3]⟩ : ByteArray) == cd.extract 0 4) = false) :
    bitwiseShr (224 : U256) (calldataWord cd 0) ≠ sel := by
  intro heq
  have hread : bufferRead cd 0 4 = (cd.extract 0 4).data.toList := by
    have hb : cd = ⟨cd.data.toList.toArray⟩ := by simp
    rw [hb, bufferRead_of_le (by simpa using hsz)]
    simp
  have hn := selector_toNat_readBytes4 cd
  rw [heq, ← hselNat, hread] at hn
  have hl : (cd.extract 0 4).data.toList.length = [c0, c1, c2, c3].length := by simp; omega
  have hbytes := ByteOrder.ofBE_inj hl hn.symm
  have : (⟨#[c0, c1, c2, c3]⟩ : ByteArray) = cd.extract 0 4 := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa using hbytes.symm
  simp [this] at hfalse

/-! ## `abi.encodePacked(uint256, bool, bytes32)` in memory

solc builds the packed encoding at `fp + 32` with three MSTOREs (the value, the bool shifted to
the top byte, the secret one byte later), stores its length 65 at `fp` and the new free pointer
at `0x40`.  The memories are the `writeWord`s `RD.mstoreW` produces, and the facts are `Holds`. -/

def packedUint256BoolBytes32ValueMem (mem : ByteArray) (base value : U256) : ByteArray :=
  writeWord mem base value

def packedUint256BoolBytes32BoolMem (mem : ByteArray) (base fakeWord : U256) : ByteArray :=
  writeWord mem base (bitwiseShl (248 : U256) (isZero (isZero fakeWord)))

def packedUint256BoolBytes32Bytes32Mem (mem : ByteArray) (base secret : U256) : ByteArray :=
  writeWord mem base secret

def packedUint256BoolBytes32LenMem (mem : ByteArray) (base len : U256) : ByteArray :=
  writeWord mem base len

def packedUint256BoolBytes32FreePtrMem (mem : ByteArray) (freePtr : U256) : ByteArray :=
  writeWord mem 64 freePtr

def packedUint256BoolBytes32Bytes (value : U256) (fake : Bool) (secret : U256) : List UInt8 :=
  (U256.toBeBytes value).toList ++ [if fake then (1 : UInt8) else 0] ++
    (U256.toBeBytes secret).toList

def packedUint256BoolBytes32HashValue (value : U256) (fake : Bool) (secret : U256) : Value :=
  .fixedBytes ⟨31, abiBytes32Width.isLt⟩
    (EthLib.Cryptography.Hash.Exports.keccak256
      (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)).toList

/-- The bytes of the EVM's KECCAK256 word are Stele's `keccak256` digest. -/
theorem toBeBytes_keccak (data : ByteArray) :
    (U256.toBeBytes (keccak data)).toList =
      (EthLib.Cryptography.Hash.Exports.keccak256 data).toList := by
  simp only [keccak, EthLib.Cryptography.Hash.Exports.keccak256, byteArray_toList_eq]
  exact congrArg Vector.toList (U256.toBeBytes_fromBeBytes _)

theorem packedUint256BoolBytes32HashWord_toBytesBE (value : U256) (fake : Bool)
    (secret : U256) :
    (U256.toBeBytes
        (keccak (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray))).toList =
      (EthLib.Cryptography.Hash.Exports.keccak256
        (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)).toList :=
  toBeBytes_keccak _

theorem packedUint256BoolBytes32Hash_ne_of_word_ne {blinded value secret : U256}
    {fake : Bool}
    (hne : blinded ≠ keccak (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)) :
    (U256.toBeBytes blinded).toList ≠
      (EthLib.Cryptography.Hash.Exports.keccak256
        (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)).toList := by
  intro hbytes
  apply hne
  apply U256.toBeBytes_inj
  apply Vector.toList_inj.mp
  rw [hbytes, packedUint256BoolBytes32HashWord_toBytesBE value fake secret]

theorem packedUint256BoolBytes32Hash_eq_of_u256_eq_one {blinded value secret : U256}
    {fake : Bool}
    (h : equal blinded
        (keccak (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)) = 1) :
    (U256.toBeBytes blinded).toList =
      (EthLib.Cryptography.Hash.Exports.keccak256
        (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)).toList := by
  rw [uInt256_eq_one_eq h, packedUint256BoolBytes32HashWord_toBytesBE value fake secret]

theorem packedUint256BoolBytes32Hash_ne_of_u256_eq_zero {blinded value secret : U256}
    {fake : Bool}
    (h : equal blinded
        (keccak (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)) = 0) :
    (U256.toBeBytes blinded).toList ≠
      (EthLib.Cryptography.Hash.Exports.keccak256
        (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray)).toList :=
  packedUint256BoolBytes32Hash_ne_of_word_ne (word_ne_of_u256_eq_zero h)

theorem packedUint256BoolBytes32Bytes_size (value : U256) (fake : Bool) (secret : U256) :
    (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray).size = 65 := by
  simp [packedUint256BoolBytes32Bytes, ByteArray.size]

/-- The offsets of the packed encoding, as numbers. -/
theorem packedUint256BoolBytes32_offsets {fp : U256} (hfit : fp.toNat + 97 < 2 ^ 256) :
    let base := (32 : U256) + fp
    let fakeBase := base + (32 : U256)
    let secretBase := base + (33 : U256)
    let newFree := (65 : U256) + base
    let packedLen := (((newFree - fp)) - (32 : U256))
    base.toNat = fp.toNat + 32 ∧ fakeBase.toNat = fp.toNat + 64 ∧
      secretBase.toNat = fp.toNat + 65 ∧ newFree.toNat = fp.toNat + 97 ∧
      packedLen.toNat = 65 := by
  intro base fakeBase secretBase newFree packedLen
  have hbase : base.toNat = fp.toNat + 32 := by
    simp only [base, BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by simp; omega)]; simp; omega
  have hfake : fakeBase.toNat = fp.toNat + 64 := by
    simp only [fakeBase, BitVec.toNat_add, hbase]; rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
  have hsecret : secretBase.toNat = fp.toNat + 65 := by
    simp only [secretBase, BitVec.toNat_add, hbase]; rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
  have hfree : newFree.toNat = fp.toNat + 97 := by
    simp only [newFree, BitVec.toNat_add, hbase]; rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
    omega
  have hsub : (newFree - fp).toNat = 97 := by
    rw [usub_toNat (by omega), hfree]; omega
  refine ⟨hbase, hfake, hsecret, hfree, ?_⟩
  simp only [packedLen]
  rw [usub_toNat (by rw [hsub]; decide), hsub]
  rfl

/-- The packed bytes sit at `fp + 32` after the five MSTOREs. -/
theorem packedUint256BoolBytes32Mem_holds {mem : ByteArray}
    {fp value fakeWord secret : U256} {fake : Bool}
    (hmod : mem.size % 32 = 0)
    (hfit : fp.toNat + 97 < 2 ^ 256)
    (hfp64 : 64 ≤ fp.toNat)
    (hfake : fakeWord = if fake then (1 : U256) else (0 : U256)) :
    let base := (32 : U256) + fp
    let fakeBase := base + (32 : U256)
    let secretBase := base + (33 : U256)
    let newFree := (65 : U256) + base
    let packedLen := (((newFree - fp)) - (32 : U256))
    let mem1 := packedUint256BoolBytes32ValueMem mem base value
    let mem2 := packedUint256BoolBytes32BoolMem mem1 fakeBase fakeWord
    let mem3 := packedUint256BoolBytes32Bytes32Mem mem2 secretBase secret
    let mem4 := packedUint256BoolBytes32LenMem mem3 fp packedLen
    let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
    Holds mem5 base.toNat (ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray) := by
  intro base fakeBase secretBase newFree packedLen mem1 mem2 mem3 mem4 mem5
  have hoff := packedUint256BoolBytes32_offsets (fp := fp) hfit
  have hbase : base.toNat = fp.toNat + 32 := hoff.1
  have hfakeB : fakeBase.toNat = fp.toNat + 64 := hoff.2.1
  have hsecret : secretBase.toNat = fp.toNat + 65 := hoff.2.2.1
  have h1 : mem1.size % 32 = 0 := size_writeWord_mod hmod _ _
  have h2 : mem2.size % 32 = 0 := size_writeWord_mod h1 _ _
  have h3 : mem3.size % 32 = 0 := size_writeWord_mod h2 _ _
  have h4 : mem4.size % 32 = 0 := size_writeWord_mod h3 _ _
  let fw := bitwiseShl (248 : U256) (isZero (isZero fakeWord))
  let byte : ByteArray := ⟨#[if fake then (1 : UInt8) else 0]⟩
  have hbyte : memoryReadBytes (wordBytes fw) 0 1 = byte := by
    simp only [fw, byte]; subst hfake; cases fake <;> decide +kernel
  have hv : Holds mem3 base.toNat (wordBytes value) :=
    ((holds_writeWord hmod base value).writeWord h1 fw
      (Or.inl (by rw [size_wordBytes, hbase, hfakeB]))).writeWord h2 secret
      (Or.inl (by rw [size_wordBytes, hbase, hsecret]; omega))
  have hf2 : Holds mem2 fakeBase.toNat byte := by
    have := (holds_writeWord h1 fakeBase fw).read (offset := 0) (length := 1)
      (by rw [size_wordBytes]; omega)
    rw [Nat.add_zero, hbyte] at this
    exact this
  have hf : Holds mem3 (base.toNat + (wordBytes value).size) byte := by
    rw [size_wordBytes, show base.toNat + 32 = fakeBase.toNat by omega]
    exact hf2.writeWord h2 secret (Or.inl (by rw [hfakeB, hsecret]; rfl))
  have hs : Holds mem3 (base.toNat + (wordBytes value ++ byte).size) (wordBytes secret) := by
    rw [ByteArray.size_append, size_wordBytes,
      show base.toNat + (32 + byte.size) = secretBase.toNat by
        rw [hbase, hsecret]; rfl]
    exact holds_writeWord h2 secretBase secret
  have hall := (hv.append hf).append hs
  have hbytes : wordBytes value ++ byte ++ wordBytes secret =
      ByteArray.mk (packedUint256BoolBytes32Bytes value fake secret).toArray := by
    apply ByteArray.ext
    simp [byte, wordBytes, packedUint256BoolBytes32Bytes, Vector.toList]
  rw [hbytes] at hall
  have hsz := packedUint256BoolBytes32Bytes_size value fake secret
  exact (hall.writeWord h3 packedLen (Or.inr (by rw [hbase]))).writeWord h4 newFree
    (Or.inr (by rw [hbase]; simp; omega))

/-- The length word 65 sits at `fp` after the five MSTOREs. -/
theorem packedUint256BoolBytes32Mem_len_holds {mem : ByteArray}
    {fp value fakeWord secret : U256}
    (hmod : mem.size % 32 = 0)
    (hfit : fp.toNat + 97 < 2 ^ 256)
    (hfp96 : 96 ≤ fp.toNat) :
    let base := (32 : U256) + fp
    let fakeBase := base + (32 : U256)
    let secretBase := base + (33 : U256)
    let newFree := (65 : U256) + base
    let packedLen := (((newFree - fp)) - (32 : U256))
    let mem1 := packedUint256BoolBytes32ValueMem mem base value
    let mem2 := packedUint256BoolBytes32BoolMem mem1 fakeBase fakeWord
    let mem3 := packedUint256BoolBytes32Bytes32Mem mem2 secretBase secret
    let mem4 := packedUint256BoolBytes32LenMem mem3 fp packedLen
    let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
    Holds mem5 fp.toNat (wordBytes packedLen) := by
  intro base fakeBase secretBase newFree packedLen mem1 mem2 mem3 mem4 mem5
  have h3 : mem3.size % 32 = 0 :=
    size_writeWord_mod (size_writeWord_mod (size_writeWord_mod hmod _ _) _ _) _ _
  exact (holds_writeWord h3 fp packedLen).writeWord (size_writeWord_mod h3 _ _) newFree
    (Or.inr (by simp; omega))

/-- The new free pointer sits at `0x40` after the five MSTOREs. -/
theorem packedUint256BoolBytes32Mem_freePtr_holds {mem : ByteArray}
    {fp value fakeWord secret : U256}
    (hmod : mem.size % 32 = 0) :
    let base := (32 : U256) + fp
    let fakeBase := base + (32 : U256)
    let secretBase := base + (33 : U256)
    let newFree := (65 : U256) + base
    let packedLen := (((newFree - fp)) - (32 : U256))
    let mem1 := packedUint256BoolBytes32ValueMem mem base value
    let mem2 := packedUint256BoolBytes32BoolMem mem1 fakeBase fakeWord
    let mem3 := packedUint256BoolBytes32Bytes32Mem mem2 secretBase secret
    let mem4 := packedUint256BoolBytes32LenMem mem3 fp packedLen
    let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
    Holds mem5 64 (wordBytes newFree) := by
  intro base fakeBase secretBase newFree packedLen mem1 mem2 mem3 mem4 mem5
  exact holds_writeWord (size_writeWord_mod (size_writeWord_mod (size_writeWord_mod
    (size_writeWord_mod hmod _ _) _ _) _ _) _ _) 64 newFree

/-- The five MSTOREs keep memory a whole number of words. -/
theorem packedUint256BoolBytes32Mem_size_mod {mem : ByteArray}
    {fp value fakeWord secret : U256}
    (hmod : mem.size % 32 = 0) :
    let base := (32 : U256) + fp
    let fakeBase := base + (32 : U256)
    let secretBase := base + (33 : U256)
    let newFree := (65 : U256) + base
    let packedLen := (((newFree - fp)) - (32 : U256))
    let mem1 := packedUint256BoolBytes32ValueMem mem base value
    let mem2 := packedUint256BoolBytes32BoolMem mem1 fakeBase fakeWord
    let mem3 := packedUint256BoolBytes32Bytes32Mem mem2 secretBase secret
    let mem4 := packedUint256BoolBytes32LenMem mem3 fp packedLen
    let mem5 := packedUint256BoolBytes32FreePtrMem mem4 newFree
    mem5.size % 32 = 0 := by
  intro base fakeBase secretBase newFree packedLen mem1 mem2 mem3 mem4 mem5
  exact size_writeWord_mod (size_writeWord_mod (size_writeWord_mod (size_writeWord_mod
    (size_writeWord_mod hmod _ _) _ _) _ _) _ _) _ _

/-- The three packing MSTOREs keep the free pointer word at `0x40`. -/
theorem packedUint256BoolBytes32Prefix_preserve_fp {mem : ByteArray}
    {fp value fakeWord secret : U256}
    (hmod : mem.size % 32 = 0)
    (hfit : fp.toNat + 97 < 2 ^ 256)
    (hread : Holds mem 64 (wordBytes fp))
    (hfp64 : 64 ≤ fp.toNat) :
    let base := (32 : U256) + fp
    let fakeBase := base + (32 : U256)
    let secretBase := base + (33 : U256)
    let mem1 := packedUint256BoolBytes32ValueMem mem base value
    let mem2 := packedUint256BoolBytes32BoolMem mem1 fakeBase fakeWord
    let mem3 := packedUint256BoolBytes32Bytes32Mem mem2 secretBase secret
    Holds mem3 64 (wordBytes fp) := by
  intro base fakeBase secretBase mem1 mem2 mem3
  obtain ⟨hbase, hfakeB, hsecret, -, -⟩ := packedUint256BoolBytes32_offsets (fp := fp) hfit
  have h1 : mem1.size % 32 = 0 := size_writeWord_mod hmod _ _
  exact ((hread.writeWord hmod value (Or.inl (by rw [size_wordBytes, hbase]; omega))).writeWord
    h1 _ (Or.inl (by rw [size_wordBytes, hfakeB]; omega))).writeWord
    (size_writeWord_mod h1 _ _) secret (Or.inl (by rw [size_wordBytes, hsecret]; omega))

theorem encodePacked_bool (fake : Bool) :
    encodePackedValue? abiBool (.bool fake) = some [if fake then (1 : UInt8) else 0] := by
  cases fake <;> simp [encodePackedValue?, abiBool]

/-! ## Compiler offset guards -/

theorem readNat_drop4_array_len_eq {I : Message fork} {off len : U256}
    (hoff : off.toNat ≤ solcMaxU64)
    (hbound : 4 + off.toNat + 32 ≤ I.data.size)
    (hlenWord :
      loadWord I.data ((4 : U256) + off).toNat 32 = len) :
    readNat? (List.drop 4 I.data.toList) off.toNat = some len.toNat := by
  have hread :=
    readNat_drop4_eq_calldataWord (cd := I.data) (headOff := off.toNat)
      (by simpa [Nat.add_assoc] using hbound)
  have hstart : ((4 : U256) + off).toNat = 4 + off.toNat :=
    add4_word_toNat off hoff
  have hword : calldataWord I.data (4 + off.toNat) = len := by
    unfold calldataWord
    rw [← hstart]
    exact hlenWord
  rw [byteArray_toList_eq, hread, hword]

/-- The offset bound check `iszero(gt(0x20, 2^64-1))` is taken (offset `0x20 ≤ 2^64-1`). -/
theorem decoderValidOff :
    (isZero (greaterThan (BitVec.ofNat 256 32)
      (((bitwiseShl (0x40 : U256) (1 : U256)) - (1 : U256))))) ≠ (0 : U256) := by
  rw [ugt_zero (by rw [u64mask_toNat, ulit_toNat' _ (by decide : (32:Nat) < 2 ^ 256)]; omega)]
  decide

theorem start_bound_of_slt_one {I : Message fork} {off : U256}
    (hcalldataSign : I.data.size < 2 ^ 255)
    (hoff : off.toNat ≤ solcMaxU64)
    (hstart : signedLessThan (((4 : U256) + off) + (31 : U256))
      (BitVec.ofNat 256 I.data.size) = (1 : U256)) :
    4 + off.toNat + 31 < I.data.size := by
  by_contra hnot
  have hleft :
      (((4 : U256) + off) + (31 : U256)).toNat = 4 + off.toNat + 31 :=
    add4_word_add31_toNat off hoff
  have hhi : (((4 : U256) + off) + (31 : U256)).toNat < 2 ^ 255 := by
    rw [hleft]
    rw [show solcMaxU64 = 18446744073709551615 by rfl] at hoff
    omega
  have hzero :
      signedLessThan (((4 : U256) + off) + (31 : U256))
        (BitVec.ofNat 256 I.data.size) = (0 : U256) := by
    apply slt_lit_zero hcalldataSign
    · rw [hleft]
      omega
    · exact hhi
  rw [hstart] at hzero
  have hnat := congrArg BitVec.toNat hzero
  change (1 : Nat) = 0 at hnat
  omega

theorem array_end_bound_of_ugt_zero {I : Message fork} {off len : U256}
    (hoff : off.toNat ≤ solcMaxU64)
    (hlen : len.toNat ≤ solcMaxU64)
    (hend : greaterThan (((((4 : U256) + off) +
          bitwiseShl (5 : U256) len) + (32 : U256)))
        (BitVec.ofNat 256 I.data.size) = (0 : U256))
    (hsize : I.data.size < 2 ^ 256) :
    4 + off.toNat + 32 + 32 * len.toNat ≤ I.data.size := by
  have h32lenSmall : 32 * len.toNat < 2 ^ 256 := by
    rw [show solcMaxU64 = 18446744073709551615 by rfl] at hlen
    norm_num
    omega
  have hleft :
      (((((4 : U256) + off) + bitwiseShl (5 : U256) len) + (32 : U256))).toNat =
        4 + off.toNat + 32 * len.toNat + 32 := by
    rw [← u256_ofNat_toNat off, ← u256_ofNat_toNat len,
      shiftLeft5_ofNat_eq h32lenSmall]
    have h4off32len :
        ((BitVec.ofNat 256 4 + BitVec.ofNat 256 off.toNat) +
            BitVec.ofNat 256 (32 * len.toNat)).toNat =
          4 + off.toNat + 32 * len.toNat := by
      rw [show solcMaxU64 = 18446744073709551615 by rfl] at hoff hlen
      apply uadd3_ofNat_toNat <;> norm_num <;> omega
    rw [BitVec.toNat_add]
    change
      (((BitVec.ofNat 256 4 + BitVec.ofNat 256 off.toNat) +
            BitVec.ofNat 256 (32 * len.toNat)).toNat + (BitVec.ofNat 256 32).toNat) %
          2 ^ 256 =
        4 + (BitVec.ofNat 256 off.toNat).toNat +
          32 * (BitVec.ofNat 256 len.toNat).toNat + 32
    rw [h4off32len, ulit_toNat' 32 (by norm_num),
      ulit_toNat' off.toNat off.isLt, ulit_toNat' len.toNat len.isLt]
    apply Nat.mod_eq_of_lt
    rw [show solcMaxU64 = 18446744073709551615 by rfl] at hoff hlen
    norm_num
    omega
  by_contra hnot
  have hgt : greaterThan
      (((((4 : U256) + off) + bitwiseShl (5 : U256) len) + (32 : U256)))
      (BitVec.ofNat 256 I.data.size) = (1 : U256) := by
    apply ugt_one
    rw [hleft, ulit_toNat' I.data.size hsize]
    omega
  rw [hend] at hgt
  have hnat := congrArg BitVec.toNat hgt
  change (0 : Nat) = 1 at hnat
  omega

end Reasoning.Theory
