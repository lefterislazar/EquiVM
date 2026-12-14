import Reasoning.Dispatch
import Reasoning.Solc
import Reasoning.SteleBody
import Reasoning.Storage
import Reasoning.ABIViews
import Reasoning.Memory

/-!
# Ballot — generic lemmas not (yet) in `Reasoning`

Contract-independent facts the Ballot proofs need; candidates for promotion to `Reasoning`.  They
live in `namespace Ballot` so they do not clash with the local copies other examples keep of the
same facts (`Examples/ERC20/Lemmas.lean`, `Examples/SimpleAuction/Common.lean`).

* `selIs` / `selWord_of_match` / `equal_selWord_of_miss` / `selIs_size`: a solc dispatcher arm's
  `EQ` against a 4-byte selector (as in `Examples/ERC20/Lemmas.lean`).
* `greaterThan_selWord_of_match`: a binary-search dispatcher's pivot `GT` on a matched selector.
* `storeEquiv` / `loadEquiv`: an `SSTORE` (an `SLOAD`) on a state that reads like a Stele frame is
  that frame's slot-map store (load) (as in `Examples/ERC20/Lemmas.lean`).
* `Holds.snocWord`: a word written right after a held range extends it.
* `encodeABIValue_boolWord`, `uint256BoolAddressUint256ReturnEncoding`: the ABI encoding of a
  packed-storage `bool`, and of the `(uint256, bool, address, uint256)` tuple a struct getter returns.
-/

namespace Ballot

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The first four bytes of call data are `sel`. -/
abbrev selIs (msg : Message fork) (sel : ByteArray) : Prop :=
  (sel == msg.data.extract 0 4) = true

/-- A matched selector puts its number in the selector word. -/
theorem selWord_of_match {msg : Message fork} {sel : ByteArray} (hsz : 4 ≤ msg.data.size)
    (hlen : sel.size = 4) (h : (sel == msg.data.extract 0 4) = true) :
    solcSelectorWord msg = BitVec.ofNat 256 (ByteOrder.ofBE sel.data.toList) := by
  have he := solcSelectorWord_equal msg hsz hlen
  rw [h] at he
  simp only [ite_true, equal] at he
  split at he
  · exact (by assumption : _ = _).symm
  · exact absurd he (by decide)

/-- A missed selector: its arm's `EQ` pushes 0. -/
theorem equal_selWord_of_miss {msg : Message fork} {sel : ByteArray} (hsz : 4 ≤ msg.data.size)
    (hlen : sel.size = 4) (h : (sel == msg.data.extract 0 4) = false) :
    equal (BitVec.ofNat 256 (ByteOrder.ofBE sel.data.toList)) (solcSelectorWord msg) = 0 := by
  rw [solcSelectorWord_equal msg hsz hlen, h]; rfl

theorem selIs_size {msg : Message fork} {sel : ByteArray} (hlen : sel.size = 4)
    (h : (sel == msg.data.extract 0 4) = true) : 4 ≤ msg.data.size := by
  have hs := byteArray_size_eq_of_beq h
  rw [hlen, ByteArray.size_extract] at hs
  omega

/-- An `SSTORE` on a state that reads like a frame reads like the frame's slot-map store. -/
theorem storeEquiv {X : TransactionState} {E : Evm fork Meter} (h : EVM.StateEquiv X E.state)
    (k v : U256) :
    EVM.StateEquiv (sstoreState X E.message.currentTarget (U256.toBeBytes k) v)
      (setOwnStorage E ((ownStorage E).store k v)).state :=
  (StateEquiv.sstoreState h _ _ v).trans
    (StateEquiv.symm (setOwnStorage_storage_store_stateEquiv E k v))

/-- An `SLOAD` on a state that reads like a frame is the frame's slot-map load. -/
theorem loadEquiv {X : TransactionState} {E : Evm fork Meter} (h : EVM.StateEquiv X E.state)
    (k : U256) :
    X.getStorage E.message.currentTarget (U256.toBeBytes k) = (ownStorage E).load k := by
  rw [storage_load_eq_solcSlotWord]; exact h.storage _ _

theorem addressModulus_eq : EVM.addressModulus = 2 ^ 160 := rfl

/-- A word written right after a held range extends it. -/
theorem Holds.snocWord {M bytes : ByteArray} {b : Nat} (h : EthLib.Execution.Evm.Logic.Holds M b bytes)
    (hmod : M.size % 32 = 0) {a : U256} (w : U256) (ha : b + bytes.size = a.toNat) :
    EthLib.Execution.Evm.Logic.Holds (writeWord M a w) b (bytes ++ wordBytes w) :=
  (h.writeWord hmod w (Or.inl (by omega))).append (by rw [ha]; exact holds_writeWord hmod a w)

/-- A packed-storage `bool` encodes as solc's `iszero(iszero(word & 0xff))`. -/
theorem encodeABIValue_boolWord (w : U256) :
    encodeABIValue? abiBool (wordToElem .bool (bitwiseAnd w (255 : U256))) =
      some (wordBytes (isZero (isZero (bitwiseAnd w (255 : U256))))).toList := by
  by_cases hz : bitwiseAnd w (255 : U256) = 0
  · rw [hz]
    simp [abiBool, wordToElem, encodeABIValue?, encodeABIWord?, toByteArray_eq_toBytesBE,
      byteArray_toList_eq]
    decide
  · have hiz : isZero (bitwiseAnd w (255 : U256)) = 0 := isZero_eq_zero_of_ne hz
    have hw : wordToElem .bool (bitwiseAnd w (255 : U256)) = .bool true := by
      simp only [wordToElem]; rw [if_neg (by simpa using hz)]
    rw [hw, hiz, isZero_zero]
    simp [abiBool, encodeABIValue?, encodeABIWord?, toByteArray_eq_toBytesBE, byteArray_toList_eq]

/-- The `(uint256, bool, address, uint256)` tuple of a struct getter encodes as its four words. -/
theorem uint256BoolAddressUint256ReturnEncoding (a p d c : U256) :
    encodeReturnValues? [abiUInt256, abiBool, abiAddress, abiUInt256]
      [.int (Int.ofNat a.toNat), wordToElem .bool (bitwiseAnd p (255 : U256)),
        .address (toAddressMasked (bitwiseAnd d solcAddrMask)), .int (Int.ofNat c.toNat)] =
      some (wordBytes a ++ wordBytes (isZero (isZero (bitwiseAnd p (255 : U256)))) ++
        wordBytes (bitwiseAnd d solcAddrMask) ++ wordBytes c) := by
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [abiUInt256, abiBool, abiAddress, abiUInt256] = some 128 by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiUInt256, abiAddress,
      abiBool]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256_word a]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_boolWord p]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiBool = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_address_word d]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiAddress = false by decide]
  unfold encodeABIValuesFrom?
  rw [encodeABIValue_uint256_word c]
  simp only [bind, Option.bind]
  rw [show isDynamicABIType abiUInt256 = false by decide]
  unfold encodeABIValuesFrom?
  simp only [Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  simp [ByteArray.data_append, byteArray_toList_eq]

/-- A single `bytes32` return value encodes as its word (without the `native_decide` of
    `Reasoning.bytes32ReturnEncoding`). -/
theorem bytes32ReturnEncoding' (w : U256) :
    encodeReturnValues? [abiBytes32] [.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes w).toList)] =
      some (wordBytes w) := by
  have hlen : ((U256.toBeBytes w).toList).length = 32 := by
    simpa using length_toBytesBE w
  have henc :
      encodeABIValue? abiBytes32 (.fixedBytes ⟨31, by decide⟩ ((U256.toBeBytes w).toList)) =
        some ((U256.toBeBytes w).toList) := by
    simp only [abiBytes32, abiBytes32Width, encodeABIValue?, hlen, zeroBytes]
    simp
  have hhead : abiTupleHeadSize? [abiBytes32] = some 32 := by
    simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?, abiBytes32, abiBytes32Width]
  have hdyn : isDynamicABIType abiBytes32 = false := by decide
  rw [toByteArray_eq_toBytesBE w]
  simp only [encodeReturnValues?, encodeABIValues?, encodeABIValuesFrom?, hhead, henc, hdyn, bind,
    Option.bind, Bool.false_eq_true, if_false, List.nil_append, List.append_nil]
  apply congrArg some
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

end Ballot
