import Reasoning.StorageLoops
import Reasoning.ABIViews
import Reasoning.Stepping
import Reasoning.WordArithmetic
import Examples.StringStoreLite.Bytecode
import Examples.StringStoreLite.RuntimeBlocks_001
import Examples.StringStoreLite.RuntimeBlocks_002
import Examples.StringStoreLite.RuntimeBlocks_003
import Examples.StringStoreLite.RuntimeBlocks_004
import Examples.StringStoreLite.RuntimeBlocks_005
import Examples.StringStoreLite.RuntimeBlocks_006
import Examples.StringStoreLite.RuntimeBlocks_007
import Examples.StringStoreLite.RuntimeBlocks_008
import Examples.StringStoreLite.RuntimeBlocks_009
import Examples.StringStoreLite.Selectors
import Examples.StringStoreLite.Initcode
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.EVMWord
import Reasoning.Memory
import Reasoning.Reach
import Reasoning.SteleBody
import Reasoning.Solc
import Reasoning.Storage
import Mathlib.Tactic.IntervalCases

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

/-!
# StringStoreLite — lightweight proof scaffold

The reduced example keeps only one Solidity `string` slot:

* `set(string)` exercises ABI dynamic string input and whole-value storage write;
* `clearCurrent()` exercises whole-value storage read plus clear;
* `currentLength()` exercises the string length read.

This module intentionally stops at cheap Stele-side and dispatch facts. Runtime equivalence proofs
can now be added one function at a time without making the default string smoke test carry the
old `bytes` duplicate path.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace StringStoreLite

/-- The 4-byte selector of `I`'s calldata equals `sel`. -/
abbrev selIs (I : ExecutionEnv) (sel : ByteArray) : Prop :=
  (sel == I.calldata.extract 0 4) = true

/-! ## Dispatch selectors -/

/-- Function selectors, in `stringStoreLiteContract.transitions` order. -/
def stringStoreLiteSelBytes : Nat -> ByteArray
  | 0 => ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ -- set(string)
  | 1 => ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ -- clearCurrent()
  | _ => ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ -- currentLength()

/-- The 4-byte function selector word the dispatcher computes from `calldata[0:32]`. -/
abbrev stringStoreLiteSelWord (I : ExecutionEnv) : UInt256 :=
  UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩

theorem stringStoreLiteTransitions :
    stringStoreLiteContract.transitions =
      [setTransition, clearCurrentTransition, currentLengthGetter] :=
  rfl

/-! ## EVM dispatcher traces

The traces in this file chain the block summaries generated from the runtime bytecode
(`RuntimeBlocks_00*.lean`, `scripts/scaffold.py blocks`); their instruction decodes come from the
kernel-checked disassembly in `Bytecode.lean`.  The arms are tested in the order `set` (pc 25),
`currentLength` (pc 41), `clearCurrent` (pc 52). -/

open stringStoreLiteBlocks

/-- `MLOAD 0x40` over the initial free-pointer memory reads `0x80`. -/
theorem memLoad64_solcFreePtrMem : memLoad (UInt256.ofNat 64) solcFreePtrMem = ⟨128⟩ :=
  solcFreePtrMem_mload64

/-- `MLOAD 0x40` after a return word is stored at `0x80` still reads `0x80`. -/
theorem memLoad64_solcReturnMem (v : UInt256) :
    memLoad (UInt256.ofNat 64) (solcReturnMem v) = ⟨128⟩ :=
  solcReturnMem_mload64 v

/-- Dispatcher prefix: the non-payable guard and the size check pass; the selector arms start at
    pc 25 with the free pointer stored. -/
theorem stringStoreLiteX_toArms {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ k C, RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨25⟩ []
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have r0 : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := stringStoreLite_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact ⟨_, _, stringStoreLite_block_15_fallthrough (by rd_stack)
    (lt_four_eq_zero_of_ge hsz hsize) r1⟩

theorem stringStoreLiteReachCurrentLength {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨115⟩
        [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
        σ k C := by
  obtain ⟨_, _, r⟩ := stringStoreLiteX_toArms (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  have hcd := (byteArray_eq_of_beq hsel).symm
  have r1 := stringStoreLite_block_25_fallthrough (by rd_stack)
    (by erw [evmSelectorDecode hsz 0x4e 0xd3 0x88 0x5e ⟨1322485854⟩ (by decide), hcd]; rfl) r
  exact ⟨_, _, stringStoreLite_block_41_taken (by rd_stack)
    (by erw [evmSelectorDecode hsz 0xa3 0xd3 0x5f 0x36 ⟨2748538678⟩ (by decide), hcd]; decide) r1⟩

theorem stringStoreLiteReachClearCurrent {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨145⟩
        [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
        σ k C := by
  obtain ⟨_, _, r⟩ := stringStoreLiteX_toArms (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  have hcd := (byteArray_eq_of_beq hsel).symm
  have r1 := stringStoreLite_block_25_fallthrough (by rd_stack)
    (by erw [evmSelectorDecode hsz 0x4e 0xd3 0x88 0x5e ⟨1322485854⟩ (by decide), hcd]; rfl) r
  have r2 := stringStoreLite_block_41_fallthrough (by rd_stack)
    (by erw [evmSelectorDecode hsz 0xa3 0xd3 0x5f 0x36 ⟨2748538678⟩ (by decide), hcd]; rfl) r1
  exact ⟨_, _, stringStoreLite_block_52_taken (by rd_stack)
    (by erw [evmSelectorDecode hsz 0xa6 0xdf 0xa2 0x62 ⟨2799673954⟩ (by decide), hcd]; decide) r2⟩

/-- **`set` arm → argument decoder (pc 25 → 645).**  `set`'s wrapper pushes the return addresses
    (`88` after decode, `93` after the body) and `[headStart = 4, dataEnd]`, and jumps into solc's
    `abi_decode_tuple_(string)` at pc 645. -/
theorem stringStoreLiteReachSetDecoder {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨645⟩
      [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨88⟩, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := stringStoreLiteX_toArms (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  have hcd := (byteArray_eq_of_beq hsel).symm
  have r1 := stringStoreLite_block_25_taken (by rd_stack)
    (by erw [evmSelectorDecode hsz 0x4e 0xd3 0x88 0x5e ⟨1322485854⟩ (by decide), hcd]; decide) r
  have r2 := stringStoreLite_block_67 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [uadd_lit_usub_ofNat_lit hsz hsize] at r2
  exact ⟨_, _, r2⟩

theorem stringStoreLiteDispatch_set {cd : ByteArray}
    (hsel : (⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ == cd.extract 0 4) = true) :
    dispatchMsg stringStoreLiteContract cd = some setTransition := by
  refine dispatchMsg_eq_some_of_split
    (contract := stringStoreLiteContract)
    (pre := [])
    (post := [clearCurrentTransition, currentLengthGetter])
    (ti := setTransition)
    (cd := cd) (by rfl) stringStoreLiteTransitions ?_ ?_
  · intro t ht
    simp at ht
  · rw [selectorOf, setSelectorBytes]
    exact hsel

theorem stringStoreLiteDispatch_currentLength {cd : ByteArray}
    (hsel : (⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ == cd.extract 0 4) = true) :
    dispatchMsg stringStoreLiteContract cd = some currentLengthGetter := by
  refine dispatchMsg_eq_some_of_split
    (contract := stringStoreLiteContract)
    (pre := [setTransition, clearCurrentTransition])
    (post := [])
    (ti := currentLengthGetter)
    (cd := cd) (by rfl) stringStoreLiteTransitions ?_ ?_
  · intro t ht
    simp at ht
    rcases ht with ht | ht
    · subst t; rw [selectorOf, setSelectorBytes]
      have hcd := (byteArray_eq_of_beq hsel).symm
      rw [hcd]; decide
    · subst t; rw [selectorOf, clearCurrentSelectorBytes]
      have hcd := (byteArray_eq_of_beq hsel).symm
      rw [hcd]; decide
  · rw [selectorOf, currentLengthSelectorBytes]
    exact hsel

theorem stringStoreLiteDispatch_clearCurrent {cd : ByteArray}
    (hsel : (⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ == cd.extract 0 4) = true) :
    dispatchMsg stringStoreLiteContract cd = some clearCurrentTransition := by
  refine dispatchMsg_eq_some_of_split
    (contract := stringStoreLiteContract)
    (pre := [setTransition])
    (post := [currentLengthGetter])
    (ti := clearCurrentTransition)
    (cd := cd) (by rfl) stringStoreLiteTransitions ?_ ?_
  · intro t ht
    simp at ht
    rcases ht with ht
    · subst t; rw [selectorOf, setSelectorBytes]
      have hcd := (byteArray_eq_of_beq hsel).symm
      rw [hcd]; decide
  · rw [selectorOf, clearCurrentSelectorBytes]
    exact hsel

theorem stringStoreLiteDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg stringStoreLiteContract cd = none := by
  rw [dispatchMsg_eq_dispatchList stringStoreLiteContract cd (by rfl), stringStoreLiteTransitions]
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with ht | ht | ht
    · subst t; rw [selectorOf, setSelectorBytes]; rfl
    · subst t; rw [selectorOf, clearCurrentSelectorBytes]; rfl
    · subst t; rw [selectorOf, currentLengthSelectorBytes]; rfl) h

theorem stringStoreLiteDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 3 → (stringStoreLiteSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg stringStoreLiteContract cd = none := by
  rw [dispatchMsg_eq_dispatchList stringStoreLiteContract cd (by rfl), stringStoreLiteTransitions]
  apply dispatchList_none_of_all_ne
  intro t ht
  simp at ht
  rcases ht with ht | ht | ht
  · subst t
    rw [selectorOf, setSelectorBytes]
    simpa [stringStoreLiteSelBytes] using hnm 0 (by omega)
  · subst t
    rw [selectorOf, clearCurrentSelectorBytes]
    simpa [stringStoreLiteSelBytes] using hnm 1 (by omega)
  · subst t
    rw [selectorOf, currentLengthSelectorBytes]
    simpa [stringStoreLiteSelBytes] using hnm 2 (by omega)

theorem stringStoreLiteDecode_currentLength {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (currentLengthGetter.params.map Param.name)
      (transitionSignature currentLengthGetter).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem stringStoreLiteDecode_clearCurrent {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (clearCurrentTransition.params.map Param.name)
      (transitionSignature clearCurrentTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem decodeCalldata_set_none_headShort {I : ExecutionEnv}
    (hsz : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  unfold decodeCalldata
  have htlen : I.calldata.toList.length = I.calldata.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have hlen4 : ¬ I.calldata.toList.length < 4 := by
    omega
  have hnotRead : ¬ 32 ≤ I.calldata.toList.length - 4 := by
    omega
  have hread : ABI.readNat? (I.calldata.toList.drop 4) 0 = none := by
    unfold ABI.readNat? ABI.readWord? ABI.readBytes?
    simp [hnotRead]
  rw [if_neg hlen4]
  have hnotDyn :
      ¬ ([ABIType.string].any ABI.isDynamicABIType = true ∧
        2 ^ 255 ≤ I.calldata.toList.length) := by
    intro h
    rw [htlen] at h
    omega
  rw [if_neg hnotDyn]
  have hnotHuge :
      ¬ ([ABIType.string].isEmpty = false ∧
          2 ^ 255 ≤ (I.calldata.toList.drop 4).length) := by
    intro h
    rw [List.length_drop, htlen] at h
    omega
  rw [if_neg hnotHuge]
  by_cases htotalHuge :
      ABI.solcTotalSizeDynamicGuard [ABIType.string] = true ∧
        2 ^ 255 ≤ I.calldata.toList.length
  · rw [if_pos htotalHuge]
  · rw [if_neg htotalHuge]
    simp [decodeCalldata.decodeArgs, ABI.abiTupleHeadSize?, ABI.decodeABIValues?,
      ABI.isDynamicABIType, hread, bind, Option.bind_none, Option.bind_some]

theorem decodeCalldata_set_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  exact decodeCalldata_string_none_huge (x := "value") hbig

theorem decodeCalldata_set_none_totalHigh {I : ExecutionEnv}
    (hbig : 2 ^ 255 ≤ I.calldata.size) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  exact decodeCalldata_string_none_total_huge (x := "value") hbig

theorem decodeCalldata_set_none_offsetHuge {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size)
    (hoff : ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  exact decodeCalldata_string_none_offset_huge (x := "value") hsz36 hoff

theorem decodeCalldata_set_none_lengthShort {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hshort : I.calldata.size < 4 + (calldataWord I.calldata 4).toNat + 32) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  exact decodeCalldata_string_none_length_short (x := "value") hsz36 hhi hshort

theorem decodeCalldata_set_none_lengthHuge {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hlenHuge :
      ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  exact decodeCalldata_string_none_length_huge (x := "value") hsz36 hhi hoffMax hlenWord
    hlenHuge

theorem decodeCalldata_set_none_payloadShort {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length ≠
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["value"] [.string] I.calldata = none
  exact decodeCalldata_string_none_payload_short (x := "value") hsz36 hhi hoffMax hlenWord
    hlenMax hpayload

theorem decodeCalldata_set_empty {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (_hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hlenZero :
      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata =
      some ((∅ : Store).insert "value" (.bytes ByteArray.empty)) := by
  show decodeCalldata ["value"] [.string] I.calldata =
    some ((∅ : Store).insert "value" (.bytes ByteArray.empty))
  have hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat := by
    rw [hlenZero]
    norm_num [ABI.solcMaxU64]
  have hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat) := by
    rw [hlenZero]
    rfl
  have hdec := decodeCalldata_string_some (cd := I.calldata) (x := "value")
    hsz36 hsizeSign hoffMax hlenWord hlenMax hpayload
  simpa [hlenZero] using! hdec

def setDecodedValueBytes (I : ExecutionEnv) : ByteArray :=
  ByteArray.mk
    ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).toArray)

theorem setDecodedValueBytes_toList {I : ExecutionEnv} :
    (setDecodedValueBytes I).toList =
      (((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat) := by
  simp [setDecodedValueBytes, byteArray_toList_eq]

theorem setDecodedValueBytes_size {I : ExecutionEnv}
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)) :
    (setDecodedValueBytes I).size =
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat := by
  let payload := (((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
    (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
  change payload.toArray.size =
    (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat
  rw [show payload.toArray.size = payload.length by simp]
  simpa [payload] using hpayload

theorem setDecodedValueBytes_readWithPadding_short_toList {I : ExecutionEnv}
    (hshort :
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32)
    (hnonzero :
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat ≠ 0)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)) :
    ((setDecodedValueBytes I).readWithPadding 0 32).toList =
      (setDecodedValueBytes I).toList ++
        List.replicate
          (32 - (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
          0 := by
  have hsz := setDecodedValueBytes_size (I := I) hpayload
  have hpos : (setDecodedValueBytes I).size ≠ 0 := by
    rw [hsz]
    exact hnonzero
  have hshort' : (setDecodedValueBytes I).size < 32 := by
    rw [hsz]
    exact hshort
  simpa [hsz] using
    readWithPadding_zero_toList_of_size_lt32 (setDecodedValueBytes I) hpos hshort'

theorem decodeCalldata_set_some {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (_hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)) :
    decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata =
      some ((∅ : Store).insert "value" (.bytes (setDecodedValueBytes I))) := by
  show decodeCalldata ["value"] [.string] I.calldata =
      some ((∅ : Store).insert "value" (.bytes (setDecodedValueBytes I)))
  simpa [setDecodedValueBytes] using
    decodeCalldata_string_some (cd := I.calldata) (x := "value")
      hsz36 hsizeSign hoffMax hlenWord hlenMax hpayload

theorem currentLengthSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem clearCurrentSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem setSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

/-! ## Stele-side string length facts -/

theorem currentLengthResolve (evm : EVM.State) :
    resolveStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract, locals := ∅ } evm currentRef =
        .ok ({ base := "current", steps := [] }, .string) := by
  simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
    storageTypeAt?, stringStoreLiteContract, storageDecls, stringSt, EvalResult.ofOption,
    EvalResult.bind, pure, bind]

theorem currentLengthBodyReturns {evm : EVM.State} {n : Nat}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hresolve : resolveStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract, locals := ∅ } evm currentRef =
        .ok ({ base := "current", steps := [] }, .string))
    (hlen : stringLength? stringStoreLiteConfig evm { base := "current" } = .ok n) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ currentLengthGetter.body
      (.returned { contract := stringStoreLiteContract, locals := ∅ } evm (some [(.int n)])) := by
  change stringStoreLiteConfig.storageBackend.length { base := "current" } .string evm =
    .ok n at hlen
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).returns (by
      simp only [evalExpr?, hresolve, EvalResult.bind, bind, hlen, pure])

theorem currentLengthBodyReverts {evm : EVM.State}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hresolve : resolveStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract, locals := ∅ } evm currentRef =
        .ok ({ base := "current", steps := [] }, .string))
    (hlen : stringLength? stringStoreLiteConfig evm { base := "current" } = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ currentLengthGetter.body
      .reverted := by
  change stringStoreLiteConfig.storageBackend.length { base := "current" } .string evm =
    .revert at hlen
  exact ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).run
      (ExecBlock.consRevert (ExecStmt.returnRevert (by
        simp only [Stele.evalExprs?.eq_def, evalExpr?, hresolve,
          EvalResult.bind, bind, hlen, pure])))

theorem currentLengthBodyReturnsOfLength {evm : EVM.State} {n : Nat}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlen : stringLength? stringStoreLiteConfig evm { base := "current" } = .ok n) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ currentLengthGetter.body
      (.returned { contract := stringStoreLiteContract, locals := ∅ } evm (some [(.int n)])) :=
  currentLengthBodyReturns hwv (currentLengthResolve evm) hlen

theorem currentLengthBodyRevertsOfLength {evm : EVM.State}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlen : stringLength? stringStoreLiteConfig evm { base := "current" } = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ currentLengthGetter.body
      .reverted :=
  currentLengthBodyReverts hwv (currentLengthResolve evm) hlen

theorem clearCurrentBodyRevertsOfRead {evm : EVM.State}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlen : stringLength? stringStoreLiteConfig evm { base := "current" } = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ clearCurrentTransition.body
      .reverted := by
  have hresolve := currentLengthResolve evm
  exact ExecFuncBody.execBlockRevert <|
    (ABlock.start.requireStep (evalCallvalueEq_true hwv)).run
      (ExecBlock.consRevert (ExecStmt.letDeclRevert (by
        rw [evalExpr?, hresolve]
        simp [stringLength?, stringStoreLiteConfig, solidityStorageBackend,
          solidityStorageLength?, solidityReadBytesLength?,
          stringStoreLiteLayout, stringStoreLiteGeneratedLayout,
          solidityNatResultToEval, bind] at hlen
        have hdecode :
            solidityDecodeBytesLengthHeader
              (EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) = .revert := by
          cases h :
              solidityDecodeBytesLengthHeader
                (EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) <;>
            simp [h, solidityNatResultToEval] at hlen
          rfl
        simp [solidityReadStorage?, stringStoreLiteConfig, solidityStorageBackend,
          solidityStorageLength?, stringStoreLiteGeneratedLayout, solidityReadBytesValue?,
          solidityBytesBaseSlotAndLength?, solidityValueResultToEval,
          stringStoreLiteLayout, hdecode, EvalResult.bind, bind])))

theorem clearCurrentBodyReturnsZero {evm evm' : EVM.State}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hread :
      evalExpr? stringStoreLiteConfig { contract := stringStoreLiteContract, locals := ∅ }
        evm (.storage currentRef) = .ok (.bytes ByteArray.empty))
    (hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
        evm currentRef = .ok evm')
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ clearCurrentTransition.body
      (.returned
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
        evm' (some [(.int 0)])) := by
  let stele1 : Frame :=
    { contract := stringStoreLiteContract,
      locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
  have hret :
      evalExpr? stringStoreLiteConfig stele1 evm'
        (.arrayLength .localVar { base := "copy" }) = .ok (.int 0) := by
    simp [stele1, evalExpr?, readLocalPath?, EvalResult.bind, bind, pure]
  exact ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl hread) <|
        ExecBlock.consNormal (ExecStmt.delete
          (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
          (by simpa [stele1] using hdel)) <|
          ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton hret))

theorem clearCurrentBodyReturnsBytes {evm evm' : EVM.State} {copy : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hread :
      evalExpr? stringStoreLiteConfig { contract := stringStoreLiteContract, locals := ∅ }
        evm (.storage currentRef) = .ok (.bytes copy))
    (hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes copy) }
        evm currentRef = .ok evm')
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅ clearCurrentTransition.body
      (.returned
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes copy) }
        evm' (some [(.int copy.size)])) := by
  let stele1 : Frame :=
    { contract := stringStoreLiteContract,
      locals := (∅ : Store).insert "copy" (.bytes copy) }
  have hret :
      evalExpr? stringStoreLiteConfig stele1 evm'
        (.arrayLength .localVar { base := "copy" }) = .ok (.int copy.size) := by
    simp [stele1, evalExpr?, readLocalPath?, EvalResult.bind, bind, pure]
  exact ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl hread) <|
        ExecBlock.consNormal (ExecStmt.delete
          (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
          (by simpa [stele1] using hdel)) <|
          ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton hret))

theorem setBodyReturns {evm evmCurrent : EVM.State} {value : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hassignCurrent :
      assignStorageRef? stringStoreLiteConfig
        { contract := stringStoreLiteContract
          locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy" (.bytes value) }
        evm .storage currentRef (.bytes value) =
          .ok ({ contract := stringStoreLiteContract
                 locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy" (.bytes value) },
              evmCurrent))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Store).insert "value" (.bytes value)) setTransition.body
      (.returned
        { contract := stringStoreLiteContract
          locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy" (.bytes value) }
        evmCurrent (some [(.int value.size)])) := by
  let locals0 : Store := (∅ : Store).insert "value" (.bytes value)
  let locals1 : Store := locals0.insert "copy" (.bytes value)
  let stele0 : Frame := { contract := stringStoreLiteContract, locals := locals0 }
  let stele1 : Frame := { contract := stringStoreLiteContract, locals := locals1 }
  have hvalue : evalExpr? stringStoreLiteConfig stele0 evm (.var "value") = .ok (.bytes value) := by
    simp [stele0, locals0, evalExpr?, EvalResult.ofOption]
  have hcopy : evalExpr? stringStoreLiteConfig stele1 evm (.var "copy") = .ok (.bytes value) := by
    simp [stele1, locals1, locals0, evalExpr?, EvalResult.ofOption]
  have hret :
      evalExpr? stringStoreLiteConfig stele1 evmCurrent (.arrayLength .localVar { base := "copy" }) =
        .ok (.int value.size) := by
    simp [stele1, locals1, locals0, evalExpr?, readLocalPath?, EvalResult.bind, bind, pure]
  exact ExecFuncBody.execBlockRet <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl hvalue) <|
        ExecBlock.consNormal (ExecStmt.assign
          (hperm := by first | assumption | exact Or.inr ‹_› | exact Or.inl rfl)
          hcopy (by simpa [stele1, locals1, locals0] using hassignCurrent)) <|
          ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton hret))

theorem assignCurrentOfWrite {evm evmCurrent : EVM.State} {value : ByteArray}
    (hwrite : stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .ok evmCurrent) :
    assignStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract
        locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy" (.bytes value) }
      evm .storage currentRef (.bytes value) =
        .ok
          ({ contract := stringStoreLiteContract
             locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy"
               (.bytes value) },
           evmCurrent) := by
  have hresolve :
      resolveStorageRef? stringStoreLiteConfig
        { contract := stringStoreLiteContract
          locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy"
            (.bytes value) }
        evm currentRef = .ok ({ base := "current", steps := [] }, .string) := by
    simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
      storageTypeAt?, stringStoreLiteConfig, stringStoreLiteContract, storageDecls, stringSt,
      EvalResult.ofOption, EvalResult.bind, bind, pure]
  change stringStoreLiteConfig.storageBackend.write { base := "current" } .string
    (.bytes value) evm = .ok evmCurrent at hwrite
  simp [assignStorageRef?, hresolve, hwrite, EvalResult.bind, bind, pure]

theorem setBodyReturnsOfWrite {evm evmCurrent : EVM.State} {value : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hwrite : stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .ok evmCurrent)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Store).insert "value" (.bytes value)) setTransition.body
      (.returned
        { contract := stringStoreLiteContract
          locals := ((∅ : Store).insert "value" (.bytes value)).insert "copy" (.bytes value) }
        evmCurrent (some [(.int value.size)])) := by
  exact setBodyReturns (hperm := by assumption) (evm := evm) (evmCurrent := evmCurrent) (value := value)
    hwv (assignCurrentOfWrite hwrite)

theorem setRuntimeOfWriteAccountMapEq
    {σ A I} {g : UInt256}
    {value o : ByteArray}
    {acc : AccountMap}
    {evmCurrent : EVM.State}
    (hcode : I.code = stringStoreLiteBytecode)
    (hwv : I.weiValue = ⟨0⟩)
    (hret : RDret fork stringStoreLiteBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) acc o)
    (hd : dispatchMsg stringStoreLiteContract I.calldata = some setTransition)
    (hdec : decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata =
        some ((∅ : Store).insert "value" (.bytes value)))
    (hwrite : stringWrite? stringStoreLiteConfig
      (initState σ (Sat256.ofUInt256 g) A I)
      { base := "current", steps := [] } .string (.bytes value) = .ok evmCurrent)
    (hAccounts : acc = evmCurrent.accountMap)
    (henc : returnEquiv o (some [.int value.size]) setTransition.returnType)
    (hperm : I.perm = true) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  have hbody := setBodyReturnsOfWrite (fork := fork) (hperm := by assumption)
    (evm := evmStele0) (evmCurrent := evmCurrent) (value := value)
    (by simp [evmStele0, initState]; exact hwv)
    (by simpa [evmStele0] using hwrite)
  exact hret.reEquivExecutionGen hcode hd hdec hbody
    hAccounts henc

theorem setRuntimeOfWriteEVMStateEq
    {σ A I} {g : UInt256}
    {value o : ByteArray}
    {acc : AccountMap}
    {evmEvm evmCurrent : EVM.State}
    (hcode : I.code = stringStoreLiteBytecode)
    (hwv : I.weiValue = ⟨0⟩)
    (hret : RDret fork stringStoreLiteBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) acc o)
    (hd : dispatchMsg stringStoreLiteContract I.calldata = some setTransition)
    (hdec : decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata =
        some ((∅ : Store).insert "value" (.bytes value)))
    (hwrite : stringWrite? stringStoreLiteConfig
      (initState σ (Sat256.ofUInt256 g) A I)
      { base := "current", steps := [] } .string (.bytes value) = .ok evmCurrent)
    (hAccounts : acc = evmEvm.accountMap)
    (hPostAccounts : evmEvm.accountMap = evmCurrent.accountMap)
    (henc : returnEquiv o (some [.int value.size]) setTransition.returnType)
    (hperm : I.perm = true) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  have hbody := setBodyReturnsOfWrite (fork := fork) (hperm := by assumption)
    (evm := evmStele0) (evmCurrent := evmCurrent) (value := value)
    (by simp [evmStele0, initState]; exact hwv)
    (by simpa [evmStele0] using hwrite)
  exact hret.reEquivExecutionGen hcode hd hdec hbody
    (hAccounts.trans hPostAccounts) henc

theorem setBodyStaticOfWrite {evm evmCurrent : EVM.State} {value : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hwrite : stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .ok evmCurrent)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Store).insert "value" (.bytes value)) setTransition.body .staticViolation := by
  let locals0 : Store := (∅ : Store).insert "value" (.bytes value)
  let locals1 : Store := locals0.insert "copy" (.bytes value)
  let stele0 : Frame := { contract := stringStoreLiteContract, locals := locals0 }
  let stele1 : Frame := { contract := stringStoreLiteContract, locals := locals1 }
  have hvalue : evalExpr? stringStoreLiteConfig stele0 evm (.var "value") = .ok (.bytes value) := by
    simp [stele0, locals0, evalExpr?, EvalResult.ofOption]
  have hcopy : evalExpr? stringStoreLiteConfig stele1 evm (.var "copy") = .ok (.bytes value) := by
    simp [stele1, locals1, locals0, evalExpr?, EvalResult.ofOption]
  exact ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl hvalue) <|
        ExecBlock.consStatic (ExecStmt.assignStatic hcopy
          (by simpa [stele1, locals1, locals0] using assignCurrentOfWrite hwrite) hperm)

theorem setRuntimeStaticOfWrite
    {σ A I} {g : UInt256} {value : ByteArray} {evmCurrent : EVM.State}
    (hcode : I.code = stringStoreLiteBytecode)
    (hwv : I.weiValue = ⟨0⟩)
    (hpf : I.perm = false)
    (hstatic : RDstatic fork stringStoreLiteBytecode (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I))
    (hd : dispatchMsg stringStoreLiteContract I.calldata = some setTransition)
    (hdec : decodeCalldata (setTransition.params.map Param.name)
      (transitionSignature setTransition).paramTypes I.calldata =
        some ((∅ : Store).insert "value" (.bytes value)))
    (hwrite : stringWrite? stringStoreLiteConfig
      (initState σ (Sat256.ofUInt256 g) A I)
      { base := "current", steps := [] } .string (.bytes value) = .ok evmCurrent) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I :=
  hstatic.reEquivStaticHalt hcode hd hdec
    (setBodyStaticOfWrite (by simp [initState]; exact hwv) hwrite
      (by simp [initState]; exact hpf))

theorem clearCurrentBodyStatic {evm evm' : EVM.State} {copy : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hread :
      evalExpr? stringStoreLiteConfig { contract := stringStoreLiteContract, locals := ∅ }
        evm (.storage currentRef) = .ok (.bytes copy))
    (hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes copy) }
        evm currentRef = .ok evm')
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm ∅
      clearCurrentTransition.body .staticViolation :=
  ExecFuncBody.execBlockStatic <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl hread) <|
        ExecBlock.consStatic (ExecStmt.deleteStatic (by simpa using hdel) hperm)

theorem setBodyRevertsOfWrite {evm : EVM.State} {value : ByteArray}
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hwrite : stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .revert) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm
      ((∅ : Store).insert "value" (.bytes value)) setTransition.body .reverted := by
  let locals0 : Store := (∅ : Store).insert "value" (.bytes value)
  let locals1 : Store := locals0.insert "copy" (.bytes value)
  let stele0 : Frame := { contract := stringStoreLiteContract, locals := locals0 }
  let stele1 : Frame := { contract := stringStoreLiteContract, locals := locals1 }
  have hvalue : evalExpr? stringStoreLiteConfig stele0 evm (.var "value") = .ok (.bytes value) := by
    simp [stele0, locals0, evalExpr?, EvalResult.ofOption]
  have hcopy : evalExpr? stringStoreLiteConfig stele1 evm (.var "copy") = .ok (.bytes value) := by
    simp [stele1, locals1, locals0, evalExpr?, EvalResult.ofOption]
  have hresolve :
      resolveStorageRef? stringStoreLiteConfig stele1 evm currentRef =
        .ok ({ base := "current", steps := [] }, .string) := by
    simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
      storageTypeAt?, stringStoreLiteConfig, stringStoreLiteContract, storageDecls, stringSt,
      EvalResult.ofOption, EvalResult.bind, bind, pure, stele1, locals1, locals0]
  change stringStoreLiteConfig.storageBackend.write { base := "current" } .string
    (.bytes value) evm = .revert at hwrite
  have hassign :
      assignStorageRef? stringStoreLiteConfig stele1 evm .storage currentRef (.bytes value) =
        .revert := by
    simp [assignStorageRef?, hresolve, hwrite, EvalResult.bind, bind, pure]
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consNormal (ExecStmt.letDecl hvalue) <|
        ExecBlock.consRevert (ExecStmt.assignStoreRevert hcopy hassign)

/-! ## Solidity string length decoding helpers -/

def currentLengthHeaderWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

theorem currentLengthBaseSlot :
    stringStoreLiteLayout { base := "current" } = some (.anchor ⟨0⟩) :=
  stringStoreLiteLayout_current

theorem deleteCurrentShortZero {evm : EVM.State}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = ⟨0⟩) :
    deleteStorage? stringStoreLiteConfig
      { contract := stringStoreLiteContract,
        locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
      evm currentRef =
        .ok (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ ⟨0⟩) := by
  let stele : Frame :=
    { contract := stringStoreLiteContract, locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
  have hresolve :
      resolveStorageRef? stringStoreLiteConfig stele evm currentRef =
        .ok ({ base := "current", steps := [] }, .string) := by
    simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
      storageTypeAt?, stringStoreLiteConfig, stringStoreLiteContract, storageDecls, stringSt,
      EvalResult.ofOption, EvalResult.bind, bind, pure, stele]
  exact deleteSolidityStringShortZero
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (stele := stele)
    (evm := evm) (ref := currentRef) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) rfl hresolve currentLengthBaseSlot hload

theorem deleteCurrentShortPacked {evm : EVM.State} {header len : UInt256} {copy : ByteArray}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hpacked : checkBytesPacked ⟨0⟩ evm = true)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hlen : len = UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    deleteStorage? stringStoreLiteConfig
      { contract := stringStoreLiteContract,
        locals := (∅ : Store).insert "copy" (.bytes copy) }
      evm currentRef =
        .ok (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ ⟨0⟩) := by
  let stele : Frame :=
    { contract := stringStoreLiteContract, locals := (∅ : Store).insert "copy" (.bytes copy) }
  have hresolve :
      resolveStorageRef? stringStoreLiteConfig stele evm currentRef =
        .ok ({ base := "current", steps := [] }, .string) := by
    simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
      storageTypeAt?, stringStoreLiteConfig, stringStoreLiteContract, storageDecls, stringSt,
      EvalResult.ofOption, EvalResult.bind, bind, pure, stele]
  exact deleteSolidityStringShortPacked
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (stele := stele)
    (evm := evm) (ref := currentRef) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len)
    rfl hresolve currentLengthBaseSlot hload hpacked hflag hlen hvalid

theorem deleteCurrentLongPrepared {evm : EVM.State} {header len : UInt256} {copy : ByteArray}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div header ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    deleteStorage? stringStoreLiteConfig
      { contract := stringStoreLiteContract,
        locals := (∅ : Store).insert "copy" (.bytes copy) }
      evm currentRef =
        .ok (clearSolidityBytesDataWordsFrom
          (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ ⟨0⟩)
          ⟨0⟩ 0 ((len.toNat + 31) / 32)) := by
  let stele : Frame :=
    { contract := stringStoreLiteContract, locals := (∅ : Store).insert "copy" (.bytes copy) }
  have hresolve :
      resolveStorageRef? stringStoreLiteConfig stele evm currentRef =
        .ok ({ base := "current", steps := [] }, .string) := by
    simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
      storageTypeAt?, stringStoreLiteConfig, stringStoreLiteContract, storageDecls, stringSt,
      EvalResult.ofOption, EvalResult.bind, bind, pure, stele]
  exact deleteSolidityStringLongPrepared
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (stele := stele)
    (evm := evm) (ref := currentRef) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len)
    rfl hresolve currentLengthBaseSlot hload hflag hlen hvalid

theorem writeCurrentShortPacked {evm : EVM.State} {header len : UInt256}
    {value : ByteArray}
    (hvalueSize : value.size < 32)
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hpacked : checkBytesPacked ⟨0⟩ evm = true)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hlen : len = UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) =
        .ok (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩
          (solidityShortBytesWord value)) := by
  exact writeSolidityStringShortPacked
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len) (value := value)
    rfl currentLengthBaseSlot hvalueSize hload hpacked hflag hlen hvalid

theorem writeCurrentShortFromLongPrepared {evm : EVM.State} {header len : UInt256}
    {value : ByteArray}
    (hvalueSize : value.size < 32)
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div header ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) =
        .ok (Stele.EVM.storageStore
          (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0 ((len.toNat + 31) / 32))
          (clearSolidityBytesDataWordsFrom evm ⟨0⟩ 0
            ((len.toNat + 31) / 32)).executionEnv.codeOwner
          ⟨0⟩ (solidityShortBytesWord value)) := by
  exact writeSolidityStringShortFromLongPrepared
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len) (value := value)
    rfl currentLengthBaseSlot hvalueSize hload hflag hlen hvalid

theorem writeCurrentLongPacked {evm : EVM.State} {header len : UInt256}
    {value : ByteArray}
    (hvalueSize : ¬ value.size < 32)
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hpacked : checkBytesPacked ⟨0⟩ evm = true)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hlen : len = UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) =
        .ok (Stele.EVM.storageStore
          (writeSolidityBytesDataWordsFrom evm ⟨0⟩ value 0
            (solidityBytesDataWordCount value.size))
          (writeSolidityBytesDataWordsFrom evm ⟨0⟩ value 0
            (solidityBytesDataWordCount value.size)).executionEnv.codeOwner
          ⟨0⟩ (solidityBytesHeaderWord value.size)) := by
  exact writeSolidityStringLongPacked
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len) (value := value)
    rfl currentLengthBaseSlot hvalueSize hload hpacked hflag hlen hvalid

theorem writeCurrentLongPackedAbsent {evm : EVM.State} {header len : UInt256}
    {value : ByteArray}
    (hvalueSize : ¬ value.size < 32)
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hpacked : checkBytesPacked ⟨0⟩ evm = true)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hlen : len = UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩)
    (hmissing : evm.accountMap.get? evm.executionEnv.codeOwner = none) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .ok evm := by
  exact writeSolidityStringLongPackedAbsent
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len) (value := value)
    rfl currentLengthBaseSlot hvalueSize hload hpacked hflag hlen hvalid hmissing

theorem writeCurrentLongFromLongPrepared {evm : EVM.State} {header len : UInt256}
    {value : ByteArray}
    (hvalueSize : ¬ value.size < 32)
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div header ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) =
        .ok (Stele.EVM.storageStore
          (writeSolidityBytesDataWordsFrom
            (clearSolidityBytesDataWordsFrom evm ⟨0⟩
              (solidityBytesDataWordCount value.size)
              (solidityBytesDataWordCount len.toNat - solidityBytesDataWordCount value.size))
            ⟨0⟩ value 0 (solidityBytesDataWordCount value.size))
          (writeSolidityBytesDataWordsFrom
              (clearSolidityBytesDataWordsFrom evm ⟨0⟩
                (solidityBytesDataWordCount value.size)
                (solidityBytesDataWordCount len.toNat - solidityBytesDataWordCount value.size))
              ⟨0⟩ value 0 (solidityBytesDataWordCount value.size)).executionEnv.codeOwner
          ⟨0⟩ (solidityBytesHeaderWord value.size)) := by
  exact writeSolidityStringLongFromLongPrepared
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len) (value := value)
    rfl currentLengthBaseSlot hvalueSize hload hflag hlen hvalid

theorem writeCurrentMalformedLong {evm : EVM.State} {header : UInt256} {value : ByteArray}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.div header ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .revert := by
  have hbase :
      stringStoreLiteLayout { base := "current" } = some (.anchor ⟨0⟩) :=
    currentLengthBaseSlot
  exact writeSolidityStringMalformedLong
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (value := value)
    rfl hbase hload hflag hbad

theorem writeCurrentMalformedShort {evm : EVM.State} {header : UInt256} {value : ByteArray}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes value) = .revert := by
  have hbase :
      stringStoreLiteLayout { base := "current" } = some (.anchor ⟨0⟩) :=
    currentLengthBaseSlot
  exact writeSolidityStringMalformedShort
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (value := value)
    rfl hbase hload hflag hbad

theorem writeCurrentEmptyFromZero {evm : EVM.State}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = ⟨0⟩) :
    stringWrite? stringStoreLiteConfig evm { base := "current", steps := [] }
      .string (.bytes ByteArray.empty) =
        .ok (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ ⟨0⟩) := by
  exact writeSolidityStringEmptyFromZero
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (evm := evm) (er := { base := "current", steps := [] }) (baseSlot := ⟨0⟩)
    rfl currentLengthBaseSlot hload

theorem assignCurrentEmptyFromZero {evm : EVM.State}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = ⟨0⟩) :
    assignStorageRef? stringStoreLiteConfig
      { contract := stringStoreLiteContract
        locals := ((∅ : Store).insert "value" (.bytes ByteArray.empty)).insert "copy"
          (.bytes ByteArray.empty) }
      evm .storage currentRef (.bytes ByteArray.empty) =
        .ok
          ({ contract := stringStoreLiteContract
             locals := ((∅ : Store).insert "value" (.bytes ByteArray.empty)).insert "copy"
               (.bytes ByteArray.empty) },
           Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩ ⟨0⟩) := by
  let stele : Frame :=
    { contract := stringStoreLiteContract
      locals := ((∅ : Store).insert "value" (.bytes ByteArray.empty)).insert "copy"
        (.bytes ByteArray.empty) }
  have hresolve :
      resolveStorageRef? stringStoreLiteConfig stele evm currentRef =
        .ok ({ base := "current", steps := [] }, .string) := by
    simp [resolveStorageRef?, evalStorageRef, evalStorageRefSteps, currentRef,
      storageTypeAt?, stringStoreLiteConfig, stringStoreLiteContract, storageDecls, stringSt,
      EvalResult.ofOption, EvalResult.bind, bind, pure, stele]
  exact assignSolidityStringEmptyFromZero
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (stele := stele)
    (evm := evm) (ref := currentRef) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) rfl hresolve currentLengthBaseSlot hload

theorem setDecodedValueBytes_size_ne_zero {I : ExecutionEnv}
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat))
    (hnonzero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) ≠ ⟨0⟩) :
    (setDecodedValueBytes I).size ≠ 0 := by
  rw [setDecodedValueBytes_size hpayload]
  intro hzero
  apply hnonzero
  rw [calldataLengthWord_eq_abi I.calldata hoffMax]
  exact uint256_toNat_eq_zero hzero

def currentLengthZeroAllocMem : ByteArray :=
  (⟨160⟩ : UInt256).toByteArray.write 0 solcFreePtrMem 64 32

def currentLengthZeroMem : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0 currentLengthZeroAllocMem 128 32

def currentLengthZeroReturnMem : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0 currentLengthZeroMem 160 32

def setEmptyReturnMem : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0 currentLengthZeroReturnMem 160 32

def currentLengthAllocSize (len : UInt256) : UInt256 :=
  ⟨32⟩ + (((⟨31⟩ + len) / ⟨32⟩) * ⟨32⟩)

def currentLengthFreePtr (len : UInt256) : UInt256 :=
  ⟨128⟩ + currentLengthAllocSize len

def currentLengthAllocMem (len : UInt256) : ByteArray :=
  (currentLengthFreePtr len).toByteArray.write 0 solcFreePtrMem 64 32

def currentLengthMem (len : UInt256) : ByteArray :=
  len.toByteArray.write 0 (currentLengthAllocMem len) 128 32

def currentLengthPayloadWord (header : UInt256) : UInt256 :=
  (header / ⟨256⟩) * ⟨256⟩

def currentLengthPayloadMem (len header : UInt256) : ByteArray :=
  (currentLengthPayloadWord header).toByteArray.write 0 (currentLengthMem len) 160 32

def currentLengthPayloadReturnMem (len header : UInt256) : ByteArray :=
  len.toByteArray.write 0 (currentLengthPayloadMem len header) 192 32

theorem currentLengthAllocMem_size (len : UInt256) : (currentLengthAllocMem len).size = 96 := by
  exact solcBytesReturnAllocMem_size len

theorem currentLengthMem_size (len : UInt256) : (currentLengthMem len).size = 160 := by
  exact solcBytesReturnLengthMem_size len

theorem currentLengthMem_read128 (len : UInt256) :
    (currentLengthMem len).readWithPadding 128 32 = UInt256.toByteArray len := by
  exact solcBytesReturnLengthMem_read128 len

theorem currentLengthAllocMem_read64 (len : UInt256) :
    (currentLengthAllocMem len).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  exact solcBytesReturnAllocMem_read64 len

theorem currentLengthMem_read64 (len : UInt256) :
    (currentLengthMem len).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  exact solcBytesReturnLengthMem_read64 len

theorem currentLengthPayloadMem_read128 (len header : UInt256) :
    (currentLengthPayloadMem len header).readWithPadding 128 32 = UInt256.toByteArray len := by
  exact solcBytesReturnPayloadMem_read128 len (currentLengthPayloadWord header)

theorem currentLengthPayloadMem_size (len header : UInt256) :
    (currentLengthPayloadMem len header).size = 192 := by
  exact solcBytesReturnPayloadMem_size len (currentLengthPayloadWord header)

theorem currentLengthPayloadMem_read64 (len header : UInt256) :
    (currentLengthPayloadMem len header).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  exact solcBytesReturnPayloadMem_read64 len (currentLengthPayloadWord header)

theorem currentLengthPayloadMem_mload64 (len header freePtr : UInt256)
    (hfree : currentLengthFreePtr len = freePtr) :
    (if (⟨64⟩ : UInt256).toNat ≥ (currentLengthPayloadMem len header).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((currentLengthPayloadMem len header).readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        freePtr := by
  exact solcBytesReturnPayloadMem_mload64 len (currentLengthPayloadWord header) freePtr
    hfree

theorem currentLengthPayloadMem_mload128 (len header : UInt256) :
    (if (⟨128⟩ : UInt256).toNat ≥ (currentLengthPayloadMem len header).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((currentLengthPayloadMem len header).readWithPadding (⟨128⟩ : UInt256).toNat 32))) =
        len := by
  exact solcBytesReturnPayloadMem_mload128 len (currentLengthPayloadWord header)

theorem currentLengthPayloadReturnMem_size (len header : UInt256) :
    (currentLengthPayloadReturnMem len header).size = 224 := by
  exact solcBytesReturnPayloadReturnMem_size len (currentLengthPayloadWord header)

theorem currentLengthPayloadReturnMem_read64 (len header : UInt256) :
    (currentLengthPayloadReturnMem len header).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  exact solcBytesReturnPayloadReturnMem_read64 len (currentLengthPayloadWord header)

theorem currentLengthPayloadReturnMem_mload64 (len header freePtr : UInt256)
    (hfree : currentLengthFreePtr len = freePtr) :
    (if (⟨64⟩ : UInt256).toNat ≥ (currentLengthPayloadReturnMem len header).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((currentLengthPayloadReturnMem len header).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = freePtr := by
  exact solcBytesReturnPayloadReturnMem_mload64 len (currentLengthPayloadWord header) freePtr
    hfree

theorem currentLengthPayloadReturnMem_read192 (len header : UInt256) :
    (currentLengthPayloadReturnMem len header).readWithPadding 192 32 =
      UInt256.toByteArray len := by
  exact solcBytesReturnPayloadReturnMem_read192 len (currentLengthPayloadWord header)

theorem currentLengthFreePtr_eq_192_of_short_nonzero {len : UInt256}
    (hnonzero : len ≠ ⟨0⟩) (hlt32 : len.toNat < 32) :
    currentLengthFreePtr len = ⟨192⟩ := by
  exact solcBytesReturnFreePtr_eq_192_of_short_nonzero hnonzero hlt32

theorem readCurrentShortPackedExists {evm : EVM.State} {header len : UInt256}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hlen : len = UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    ∃ copy : ByteArray,
      evalExpr? stringStoreLiteConfig { contract := stringStoreLiteContract, locals := ∅ }
        evm (.storage currentRef) = .ok (.bytes copy) ∧ copy.size = len.toNat := by
  exact evalSolidityStringShortPackedExists
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (stele := { contract := stringStoreLiteContract, locals := ∅ })
    (evm := evm) (ref := currentRef) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len)
    rfl (currentLengthResolve evm) currentLengthBaseSlot hload hflag hlen hvalid

theorem readCurrentLongExists {evm : EVM.State} {header len : UInt256}
    (hload : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩ = header)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hlen : len = UInt256.div header ⟨2⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩) (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    ∃ copy : ByteArray,
      evalExpr? stringStoreLiteConfig { contract := stringStoreLiteContract, locals := ∅ }
        evm (.storage currentRef) = .ok (.bytes copy) ∧ copy.size = len.toNat := by
  exact evalSolidityStringLongExists
    (cfg := stringStoreLiteConfig) (layout := stringStoreLiteLayout)
    (stele := { contract := stringStoreLiteContract, locals := ∅ })
    (evm := evm) (ref := currentRef) (er := { base := "current", steps := [] })
    (baseSlot := ⟨0⟩) (header := header) (len := len)
    rfl (currentLengthResolve evm) currentLengthBaseSlot hload hflag hlen hvalid

theorem currentLengthZeroAllocMem_eq :
    currentLengthZeroAllocMem =
      solcFreePtrMem.extract 0 64 ++ UInt256.toByteArray ⟨160⟩ ++
        solcFreePtrMem.extract 96 solcFreePtrMem.size := by
  rw [currentLengthZeroAllocMem,
    write32_eq (UInt256.toByteArray ⟨160⟩) solcFreePtrMem 64
      (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; decide)]
  rw [toByteArray_extract_all]

theorem currentLengthZeroAllocMem_size : currentLengthZeroAllocMem.size = 96 := by
  rw [currentLengthZeroAllocMem_eq, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size, solcFreePtrMem_size]
  omega

theorem currentLengthZeroAllocMem_read64 :
    currentLengthZeroAllocMem.readWithPadding 64 32 = UInt256.toByteArray ⟨160⟩ := by
  rw [currentLengthZeroAllocMem]
  rw [write32_read_back (UInt256.toByteArray ⟨160⟩) solcFreePtrMem 64
    (by rw [toByteArray_size])
    (by rw [solcFreePtrMem_size]; decide)]
  rw [toByteArray_extract_all]

theorem currentLengthZeroMem_eq :
    currentLengthZeroMem =
      (currentLengthZeroAllocMem ++ ByteArray.zeroes 32) ++
        UInt256.toByteArray ⟨0⟩ := by
  rw [currentLengthZeroMem,
    toByteArray_write_eq _ _ _ (by rw [currentLengthZeroAllocMem_size]; decide)
      (by rw [currentLengthZeroAllocMem_size]; exact lt_usize _ (by norm_num))]
  norm_num [currentLengthZeroAllocMem_size]

theorem currentLengthZeroMem_size : currentLengthZeroMem.size = 160 := by
  rw [currentLengthZeroMem_eq, ByteArray.size_append, ByteArray.size_append,
    currentLengthZeroAllocMem_size, zeroes_ofNat_size _ (by norm_num), toByteArray_size]

theorem currentLengthZeroMem_read128 :
    currentLengthZeroMem.readWithPadding 128 32 = UInt256.toByteArray ⟨0⟩ := by
  rw [readWithPadding_eq_extract _ _ (by have := currentLengthZeroMem_size; omega),
    currentLengthZeroMem_eq,
    extract_append_right' _ _ _ _
      (by
        rw [ByteArray.size_append, currentLengthZeroAllocMem_size,
          zeroes_ofNat_size _ (by norm_num)])
      (by
        rw [ByteArray.size_append, currentLengthZeroAllocMem_size,
          zeroes_ofNat_size _ (by norm_num), toByteArray_size])]

theorem currentLengthZeroMem_read64 :
    currentLengthZeroMem.readWithPadding 64 32 = UInt256.toByteArray ⟨160⟩ := by
  rw [readWithPadding_eq_extract _ _ (by have := currentLengthZeroMem_size; omega),
    currentLengthZeroMem_eq,
    extract_append_left _ _ _ _
      (by
        rw [ByteArray.size_append, currentLengthZeroAllocMem_size,
          zeroes_ofNat_size _ (by norm_num)]
        omega),
    extract_append_left _ _ _ _
      (by rw [currentLengthZeroAllocMem_size]),
    ← readWithPadding_eq_extract _ _ (by have := currentLengthZeroAllocMem_size; omega),
    currentLengthZeroAllocMem_read64]
theorem currentLengthZeroMem_mload128 :
    (if (⟨128⟩ : UInt256).toNat ≥ currentLengthZeroMem.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          (currentLengthZeroMem.readWithPadding (⟨128⟩ : UInt256).toNat 32))) = ⟨0⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256)) (v := (⟨0⟩ : UInt256))
    (by rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide, currentLengthZeroMem_size]; decide)
    (by simpa [show (⟨128⟩ : UInt256).toNat = 128 from by decide] using
      currentLengthZeroMem_read128)

theorem currentLengthZeroMem_mload64 :
    (if (⟨64⟩ : UInt256).toNat ≥ currentLengthZeroMem.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          (currentLengthZeroMem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = ⟨160⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256)) (v := (⟨160⟩ : UInt256))
    (by rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, currentLengthZeroMem_size]; decide)
    (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
      currentLengthZeroMem_read64)

theorem currentLengthZeroReturnMem_eq :
    currentLengthZeroReturnMem =
      (currentLengthZeroMem ++ ByteArray.zeroes 0) ++
        UInt256.toByteArray ⟨0⟩ := by
  rw [currentLengthZeroReturnMem,
    toByteArray_write_eq _ _ _ (by rw [currentLengthZeroMem_size])
      (by rw [currentLengthZeroMem_size]; exact lt_usize _ (by norm_num))]
  norm_num [currentLengthZeroMem_size]

theorem currentLengthZeroReturnMem_size : currentLengthZeroReturnMem.size = 192 := by
  rw [currentLengthZeroReturnMem_eq, ByteArray.size_append, ByteArray.size_append,
    currentLengthZeroMem_size, zeroes_ofNat_size _ (by norm_num), toByteArray_size]

theorem currentLengthZeroReturnMem_read64 :
    currentLengthZeroReturnMem.readWithPadding 64 32 = UInt256.toByteArray ⟨160⟩ := by
  rw [currentLengthZeroReturnMem]
  rw [write32_read_below (UInt256.toByteArray ⟨0⟩) currentLengthZeroMem 160 64
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroMem_size])
    (by decide)]
  exact currentLengthZeroMem_read64

theorem currentLengthZeroReturnMem_mload64 :
    (if (⟨64⟩ : UInt256).toNat ≥ currentLengthZeroReturnMem.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          (currentLengthZeroReturnMem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = ⟨160⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256)) (v := (⟨160⟩ : UInt256))
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, currentLengthZeroReturnMem_size]
      decide)
    (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
      currentLengthZeroReturnMem_read64)

theorem currentLengthZeroReturnMem_read160 :
    currentLengthZeroReturnMem.readWithPadding 160 32 = UInt256.toByteArray ⟨0⟩ := by
  rw [readWithPadding_eq_extract _ _ (by have := currentLengthZeroReturnMem_size; omega),
    currentLengthZeroReturnMem_eq,
    extract_append_right' _ _ _ _
      (by
        rw [ByteArray.size_append, currentLengthZeroMem_size,
          zeroes_ofNat_size _ (by norm_num)])
      (by
        rw [ByteArray.size_append, currentLengthZeroMem_size,
          zeroes_ofNat_size _ (by norm_num), toByteArray_size])]

theorem currentLengthZeroReturnMem_read128 :
    currentLengthZeroReturnMem.readWithPadding 128 32 = UInt256.toByteArray ⟨0⟩ := by
  rw [currentLengthZeroReturnMem]
  rw [write32_read_below (UInt256.toByteArray ⟨0⟩) currentLengthZeroMem 160 128
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroMem_size])
    (by decide)]
  exact currentLengthZeroMem_read128

theorem currentLengthZeroReturnMem_mload128 :
    (if (⟨128⟩ : UInt256).toNat ≥ currentLengthZeroReturnMem.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          (currentLengthZeroReturnMem.readWithPadding (⟨128⟩ : UInt256).toNat 32))) = ⟨0⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256)) (v := (⟨0⟩ : UInt256))
    (by
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide,
        currentLengthZeroReturnMem_size]
      decide)
    (by simpa [show (⟨128⟩ : UInt256).toNat = 128 from by decide] using
      currentLengthZeroReturnMem_read128)

theorem setEmptyReturnMem_size : setEmptyReturnMem.size = 192 := by
  rw [setEmptyReturnMem,
    write32_eq (UInt256.toByteArray ⟨0⟩) currentLengthZeroReturnMem 160
      (by rw [toByteArray_size])
      (by rw [currentLengthZeroReturnMem_size]; decide)]
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size,
    currentLengthZeroReturnMem_size]
  omega

theorem setEmptyReturnMem_read64 :
    setEmptyReturnMem.readWithPadding 64 32 = UInt256.toByteArray ⟨160⟩ := by
  rw [setEmptyReturnMem]
  rw [write32_read_below (UInt256.toByteArray ⟨0⟩) currentLengthZeroReturnMem 160 64
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroReturnMem_size]; decide)
    (by decide)]
  exact currentLengthZeroReturnMem_read64

theorem setEmptyReturnMem_mload64 :
    (if (⟨64⟩ : UInt256).toNat ≥ setEmptyReturnMem.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          (setEmptyReturnMem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) = ⟨160⟩ := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256)) (v := (⟨160⟩ : UInt256))
    (by rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, setEmptyReturnMem_size]; decide)
    (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
      setEmptyReturnMem_read64)

theorem setEmptyReturnMem_read160 :
    setEmptyReturnMem.readWithPadding 160 32 = UInt256.toByteArray ⟨0⟩ := by
  rw [setEmptyReturnMem]
  rw [write32_read_back (UInt256.toByteArray ⟨0⟩) currentLengthZeroReturnMem 160
    (by rw [toByteArray_size])
    (by rw [currentLengthZeroReturnMem_size]; decide)]
  rw [toByteArray_extract_all]

/-! ## Shared runtime revert paths -/

theorem stringStoreLiteBodyReverts_nonPayable (t : TransitionDecl)
    (ht : t ∈ stringStoreLiteContract.transitions) (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evm locals t.body .reverted := by
  simp [stringStoreLiteContract] at ht
  rcases ht with rfl | rfl | rfl <;> exact bodyReverts_nonPayable h

theorem stringStoreLiteX_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r0 : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact stringStoreLite_block_12 (by rd_stack)
    (stringStoreLite_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

theorem stringStoreLiteX_short {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : I.calldata.size < 4) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r0 : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := stringStoreLite_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  exact stringStoreLite_block_63 (by rd_stack)
    (stringStoreLite_block_15_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1)

theorem stringStoreLiteX_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 3 → (stringStoreLiteSelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r⟩ := stringStoreLiteX_toArms (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  have h0 := hnm 0 (by omega)
  have h1 := hnm 1 (by omega)
  have h2 := hnm 2 (by omega)
  simp only [stringStoreLiteSelBytes] at h0 h1 h2
  have r1 := stringStoreLite_block_25_fallthrough (by rd_stack)
    (by erw [evmSelectorDecode hsz 0x4e 0xd3 0x88 0x5e ⟨1322485854⟩ (by decide), h0]; rfl) r
  have r2 := stringStoreLite_block_41_fallthrough (by rd_stack)
    (by erw [evmSelectorDecode hsz 0xa3 0xd3 0x5f 0x36 ⟨2748538678⟩ (by decide), h2]; rfl) r1
  have r3 := stringStoreLite_block_52_fallthrough (by rd_stack)
    (by erw [evmSelectorDecode hsz 0xa6 0xdf 0xa2 0x62 ⟨2799673954⟩ (by decide), h1]; rfl) r2
  exact stringStoreLite_block_63 (by rd_stack) r3

theorem stringStoreLiteNonPayable {σ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode)
    (_hsize : I.calldata.size < UInt256.size)
        (hwv : I.weiValue ≠ ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  exact (stringStoreLiteX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivElim hcode
    fun _ _ hrev => by
      by_cases hdisp : dispatchMsg stringStoreLiteContract I.calldata = none
      · exact reEquiv_noDispatch hdisp hrev
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
        have htmem : t ∈ stringStoreLiteContract.transitions := by
          rw [dispatchMsg_eq_dispatchList stringStoreLiteContract I.calldata (by rfl)] at ht
          exact dispatchList_some_mem ht
        by_cases hdec : decodeCalldata (t.params.map Param.name)
            (transitionSignature t).paramTypes I.calldata = none
        · exact reEquiv_decodingFailed ht hdec hrev
        · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
          exact reEquiv_execution ht hca
            (stringStoreLiteBodyReverts_nonPayable t htmem
              (initState σ (Sat256.ofUInt256 g) A I)
              callargs (by simp only [initState]; exact hwv))
            (by rw [hrev]; exact execResultsEquiv.revert rfl rfl)

theorem stringStoreLiteShortRevert {σ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  exact (stringStoreLiteX_short (g := Sat256.ofUInt256 g) hcode hwv hsz).reEquivNoDispatch
    hcode (stringStoreLiteDispatch_none_short hsz)

theorem stringStoreLiteNoDispatch {σ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hnm : ∀ i, i < 3 → (stringStoreLiteSelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  by_cases hsz : 4 ≤ I.calldata.size
  · exact (stringStoreLiteX_noMatch (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hnm)
      |>.reEquivNoDispatch hcode (stringStoreLiteDispatch_none_nomatch hnm)
  · have hshort : I.calldata.size < 4 := by omega
    exact (stringStoreLiteX_short (g := Sat256.ofUInt256 g) hcode hwv hshort)
      |>.reEquivNoDispatch hcode (stringStoreLiteDispatch_none_short hshort)

/-! ## `currentLength()` EVM paths -/

theorem stringStoreLiteX_currentLengthReachDecoder {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      [currentLengthHeaderWord σ I, ⟨286⟩, ⟨0⟩, ⟨0⟩, ⟨123⟩,
        stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_273 (by rd_stack)
    (stringStoreLite_block_115 (by rd_stack) r)
  exact ⟨_, _, r1⟩

theorem stringStoreLiteX_bytesLengthDecoderLongValid {σ A I} {g : Sat256}
    {header ret : UInt256} {rest : List UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      (header :: ret :: rest) solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.div header ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ret
      (UInt256.div header ⟨2⟩ :: rest)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_869_taken (by rd_stack) hflag r
  have r2 := stringStoreLite_block_892_taken (by rd_stack) hvalid r1
  exact ⟨_, _, stringStoreLite_block_911 (by rd_stack) hret r2⟩

theorem stringStoreLiteX_bytesLengthDecoderLongValidMem {σ A I} {g : Sat256}
    {header ret : UInt256} {rest : List UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      (header :: ret :: rest) mem aw rdata σ k C)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.div header ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ret
      (UInt256.div header ⟨2⟩ :: rest)
      mem aw rdata σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_869_taken (by rd_stack) hflag r
  have r2 := stringStoreLite_block_892_taken (by rd_stack) hvalid r1
  exact ⟨_, _, stringStoreLite_block_911 (by rd_stack) hret r2⟩

theorem stringStoreLiteX_bytesLengthDecoderShortValid {σ A I} {g : Sat256}
    {header ret : UInt256} {rest : List UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      (header :: ret :: rest) solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ret
      (UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩ :: rest)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_886 (by rd_stack)
    (stringStoreLite_block_869_fallthrough (by rd_stack) hflag r)
  have r2 := stringStoreLite_block_892_taken (by rd_stack) hvalid r1
  exact ⟨_, _, stringStoreLite_block_911 (by rd_stack) hret r2⟩

theorem stringStoreLiteX_bytesLengthDecoderShortValidMem {σ A I} {g : Sat256}
    {header ret : UInt256} {rest : List UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      (header :: ret :: rest) mem aw rdata σ k C)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ret
      (UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩ :: rest)
      mem aw rdata σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_886 (by rd_stack)
    (stringStoreLite_block_869_fallthrough (by rd_stack) hflag r)
  have r2 := stringStoreLite_block_892_taken (by rd_stack) hvalid r1
  exact ⟨_, _, stringStoreLite_block_911 (by rd_stack) hret r2⟩

theorem stringStoreLiteX_currentLengthDecoderLongValid {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨286⟩
      [UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩, ⟨0⟩, ⟨0⟩, ⟨123⟩,
        stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  exact stringStoreLiteX_bytesLengthDecoderLongValid
    (stringStoreLiteX_currentLengthReachDecoder hreach) hflag hvalid (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_currentLengthDecoderShortValid {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨286⟩
      [UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩,
        ⟨0⟩, ⟨0⟩, ⟨123⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  exact stringStoreLiteX_bytesLengthDecoderShortValid
    (stringStoreLiteX_currentLengthReachDecoder hreach) hflag hvalid (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_currentLengthReturnFromDecoded {σ A I} {g : Sat256}
    {len : UInt256}
    (hdecoded : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨286⟩
      [len, ⟨0⟩, ⟨0⟩, ⟨123⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ
      (UInt256.toByteArray len) := by
  obtain ⟨_, _, r⟩ := hdecoded
  have r1 := stringStoreLite_block_123 (by rd_stack)
    (stringStoreLite_block_286 (by rd_stack) (by jump_dest) r)
  simp only [rd_block] at r1
  rw [memLoad64_solcFreePtrMem] at r1
  have r2 := stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_729 (by rd_stack) <| stringStoreLite_block_744 (by rd_stack) r1
  have r3 := stringStoreLite_block_763 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_738 (by rd_stack) (by jump_dest) r2
  have r4 := stringStoreLite_block_136 (by rd_stack) r3
  simp only [rd_block] at r4
  rw [show len.toByteArray.write 0 solcFreePtrMem ((⟨128⟩ : UInt256) + ⟨0⟩).toNat 32
      = solcReturnMem len from rfl, memLoad64_solcReturnMem] at r4
  rw [← solcReturnMem_read128]
  exact r4

theorem stringStoreLiteX_currentLengthLongValid {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ
      (UInt256.toByteArray (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)) := by
  exact stringStoreLiteX_currentLengthReturnFromDecoded
    (stringStoreLiteX_currentLengthDecoderLongValid hreach hflag hvalid)

theorem stringStoreLiteX_currentLengthShortValid {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ
      (UInt256.toByteArray
        (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)) := by
  exact stringStoreLiteX_currentLengthReturnFromDecoded
    (stringStoreLiteX_currentLengthDecoderShortValid hreach hflag hvalid)

theorem stringStoreLiteX_bytesLengthDecoderLongMalformed {σ A I} {g : Sat256} {mem rdata : ByteArray} {aw : UInt256}
    {header ret : UInt256} {rest : List UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      (header :: ret :: rest) mem aw rdata
      σ k C)
    (hflag : UInt256.land header ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.div header ⟨2⟩) ⟨32⟩) = ⟨0⟩)
    (hov : rest.length + 8 ≤ 1024) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_869_taken (by rd_stack) hflag r
  have r2 := stringStoreLite_block_892_fallthrough (by rd_stack) hbad r1
  exact stringStoreLite_block_824 (by rd_stack) (stringStoreLite_block_903 (by rd_stack) r2)

theorem stringStoreLiteX_bytesLengthDecoderShortMalformed {σ A I} {g : Sat256} {mem rdata : ByteArray} {aw : UInt256}
    {header ret : UInt256} {rest : List UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      (header :: ret :: rest) mem aw rdata
      σ k C)
    (hflag : UInt256.land header ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land header ⟨1⟩)
        (UInt256.lt (UInt256.land (UInt256.div header ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩)
    (hov : rest.length + 8 ≤ 1024) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_886 (by rd_stack)
    (stringStoreLite_block_869_fallthrough (by rd_stack) hflag r)
  have r2 := stringStoreLite_block_892_fallthrough (by rd_stack) hbad r1
  exact stringStoreLite_block_824 (by rd_stack) (stringStoreLite_block_903 (by rd_stack) r2)

theorem stringStoreLiteX_currentLengthLongMalformed {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  exact stringStoreLiteX_bytesLengthDecoderLongMalformed
    (stringStoreLiteX_currentLengthReachDecoder hreach) hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_currentLengthShortMalformed {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨115⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  exact stringStoreLiteX_bytesLengthDecoderShortMalformed
    (stringStoreLiteX_currentLengthReachDecoder hreach) hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_clearCurrentReachDecoder {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨145⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      [currentLengthHeaderWord σ I, ⟨307⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩,
        stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := hreach
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_293 (by rd_stack)
    (stringStoreLite_block_145 (by rd_stack) r)
  exact ⟨_, _, r1⟩

theorem stringStoreLiteX_clearCurrentLongMalformed {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨145⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  exact stringStoreLiteX_bytesLengthDecoderLongMalformed
    (hreach := stringStoreLiteX_clearCurrentReachDecoder hreach)
    (header := currentLengthHeaderWord σ I) (ret := ⟨307⟩)
    (rest := [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I])
    hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_clearCurrentShortMalformed {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨145⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  exact stringStoreLiteX_bytesLengthDecoderShortMalformed
    (hreach := stringStoreLiteX_clearCurrentReachDecoder hreach)
    (header := currentLengthHeaderWord σ I) (ret := ⟨307⟩)
    (rest := [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I])
    hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_setDecoderHeadShort {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hshort : I.calldata.size < 36) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv hsz hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz hshort hsize
  exact stringStoreLite_block_540 (by rd_stack) <| stringStoreLite_block_659 (by rd_stack) <|
    stringStoreLite_block_645_fallthrough (by rd_stack) (by erw [hslt]; decide) hdec

theorem stringStoreLiteX_setDecoderHeadHuge {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv hsz hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  exact stringStoreLite_block_540 (by rd_stack) <| stringStoreLite_block_659 (by rd_stack) <|
    stringStoreLite_block_645_fallthrough (by rd_stack) (by erw [hslt]; decide) hdec

theorem stringStoreLiteX_setDecoderOffsetHuge {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hoff : ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv (by omega) hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hhi hsize
  have hgt :
      UInt256.gt (calldataWord I.calldata 4) ⟨18446744073709551615⟩ = ⟨1⟩ := by
    exact ugt_one (by simpa [ABI.solcMaxU64] using! hoff)
  have hgt' :
      UInt256.gt
          (uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + ⟨0⟩).toNat 32))
          ⟨18446744073709551615⟩ = ⟨1⟩ := by
    simpa [calldataWord] using! hgt
  have r1 := stringStoreLite_block_645_taken (by rd_stack) (by erw [hslt]; decide) hdec
  have r2 := stringStoreLite_block_667_fallthrough (by rd_stack) (by erw [hgt']; decide) r1
  exact stringStoreLite_block_544 (by rd_stack) (stringStoreLite_block_688 (by rd_stack) r2)

theorem stringStoreLiteX_stringDecoder560LengthShort {σ A I} {g : Sat256}
    {k C : Nat} {start ennd ret headOff : UInt256} {R : List UInt256}
    (rd : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨560⟩
      (start :: ennd :: ret :: headOff :: R) solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C)
    (hstart : UInt256.slt (start + ⟨31⟩) ennd = ⟨0⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  exact stringStoreLite_block_548 (by rd_stack) <| stringStoreLite_block_573 (by rd_stack) <|
    stringStoreLite_block_560_fallthrough (by rd_stack) hstart rd

theorem stringStoreLiteX_stringDecoder560LengthHuge {σ A I} {g : Sat256}
    {k C : Nat} {start ennd ret headOff : UInt256} {R : List UInt256}
    (rd : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨560⟩
      (start :: ennd :: ret :: headOff :: R) solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C)
    (hstart : UInt256.slt (start + ⟨31⟩) ennd = ⟨1⟩)
    (hlenMax :
      UInt256.gt (uInt256OfByteArray (I.calldata.readBytes start.toNat 32))
        ⟨18446744073709551615⟩ = ⟨1⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r1 := stringStoreLite_block_560_taken (by rd_stack) (by erw [hstart]; decide) rd
  have r2 := stringStoreLite_block_581_fallthrough (by rd_stack) (by erw [hlenMax]; decide) r1
  exact stringStoreLite_block_552 (by rd_stack) (stringStoreLite_block_602 (by rd_stack) r2)

theorem stringStoreLiteX_stringDecoder560PayloadShort {σ A I} {g : Sat256}
    {k C : Nat} {start ennd ret headOff : UInt256} {R : List UInt256}
    (rd : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨560⟩
      (start :: ennd :: ret :: headOff :: R) solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C)
    (hstart : UInt256.slt (start + ⟨31⟩) ennd = ⟨1⟩)
    (hlenMax :
      UInt256.gt (uInt256OfByteArray (I.calldata.readBytes start.toNat 32))
        ⟨18446744073709551615⟩ = ⟨0⟩)
    (hpayload :
      UInt256.gt ((start + ⟨32⟩) +
          UInt256.mul (uInt256OfByteArray (I.calldata.readBytes start.toNat 32)) ⟨1⟩)
        ennd = ⟨1⟩)
    (hov : R.length + 12 ≤ 1024) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r1 := stringStoreLite_block_560_taken (by rd_stack) (by erw [hstart]; decide) rd
  have r2 := stringStoreLite_block_581_taken (by rd_stack) (by erw [hlenMax]; decide) r1
  have r3 := stringStoreLite_block_610_fallthrough (by rd_stack) (by erw [hpayload]; decide) r2
  exact stringStoreLite_block_556 (by rd_stack) (stringStoreLite_block_630 (by rd_stack) r3)

theorem stringStoreLiteX_stringDecoder560Ok {σ A I} {g : Sat256}
    {k C : Nat} {start ennd ret headOff : UInt256} {R : List UInt256}
    (rd : RD fork stringStoreLiteBytecode I g (initState σ g A I) ⟨560⟩
      (start :: ennd :: ret :: headOff :: R) solcFreePtrMem (UInt256.ofNat 3)
      ByteArray.empty σ k C)
    (hstart : UInt256.slt (start + ⟨31⟩) ennd = ⟨1⟩)
    (hlenMax :
      UInt256.gt (uInt256OfByteArray (I.calldata.readBytes start.toNat 32))
        ⟨18446744073709551615⟩ = ⟨0⟩)
    (hpayload :
      UInt256.gt ((start + ⟨32⟩) +
          UInt256.mul (uInt256OfByteArray (I.calldata.readBytes start.toNat 32)) ⟨1⟩)
        ennd = ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : R.length + 12 ≤ 1024) :
    ∃ k' C', RD fork stringStoreLiteBytecode I g (initState σ g A I) ret
      (uInt256OfByteArray (I.calldata.readBytes start.toNat 32) ::
        (start + ⟨32⟩) :: headOff :: R)
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have r1 := stringStoreLite_block_560_taken (by rd_stack) (by erw [hstart]; decide) rd
  have r2 := stringStoreLite_block_581_taken (by rd_stack) (by erw [hlenMax]; decide) r1
  have r3 := stringStoreLite_block_610_taken (by rd_stack) (by erw [hpayload]; decide) r2
  exact ⟨_, _, stringStoreLite_block_638 (by rd_stack) hret r3⟩

set_option maxHeartbeats 1200000 in
theorem stringStoreLiteX_setDecoderLengthShort {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenShort : I.calldata.size < 4 + (calldataWord I.calldata 4).toNat + 32) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv (by omega) hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hhi hsize
  have hgt :
      UInt256.gt (calldataWord I.calldata 4) ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 by rfl]
    exact Nat.le_of_not_gt hoffMax
  have hgt' :
      UInt256.gt
          (uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + ⟨0⟩).toNat 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ := by
    simpa [calldataWord] using! hgt
  have hoffLeMax : (calldataWord I.calldata 4).toNat ≤ 18446744073709551615 := by
    simpa [ABI.solcMaxU64] using Nat.le_of_not_gt hoffMax
  have hoffSmall : (calldataWord I.calldata 4).toNat < 2 ^ 255 := by
    omega
  have hstart31ToNat :
      ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩).toNat) =
        4 + (calldataWord I.calldata 4).toNat + 31 := by
    have hoffSize : (calldataWord I.calldata 4).toNat < UInt256.size :=
      (calldataWord I.calldata 4).val.isLt
    have hoffOfNat :
        (UInt256.ofNat (calldataWord I.calldata 4).toNat).toNat =
          (calldataWord I.calldata 4).toNat :=
      ulit_toNat' _ hoffSize
    rw [← u256_ofNat_toNat (calldataWord I.calldata 4)]
    simpa [hoffOfNat] using! (uadd3_ofNat_toNat (a := 4)
      (b := (calldataWord I.calldata 4).toNat)
      (c := 31)
      (by norm_num [UInt256.size])
      (lt_size_of_lt_sign hoffSmall)
      (by norm_num [UInt256.size])
      (lt_size_of_lt_sign (by omega : 4 + (calldataWord I.calldata 4).toNat < 2 ^ 255))
      (lt_size_of_lt_sign (by omega :
        4 + (calldataWord I.calldata 4).toNat + 31 < 2 ^ 255)))
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨0⟩ := by
    by_cases hsizeSign : I.calldata.size < 2 ^ 255
    · apply slt_lit_zero hsizeSign
      · rw [hstart31ToNat]
        omega
      · rw [hstart31ToNat]
        omega
    · apply slt_zero_low_high
      · rw [hstart31ToNat]
        omega
      · rw [ulit_toNat' I.calldata.size hsize]
        omega
  have r1 := stringStoreLite_block_645_taken (by rd_stack) (by erw [hslt]; decide) hdec
  have rd560 := stringStoreLite_block_696 (by rd_stack) <|
    stringStoreLite_block_667_taken (by rd_stack) (by erw [hgt']; decide) r1
  simp only [rd_block] at rd560
  exact stringStoreLiteX_stringDecoder560LengthShort rd560
    (by simpa [calldataWord] using! hstart) (by evm_ov)

theorem stringStoreLiteX_setDecoderSignedStartHigh {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hsizeSign : ¬ I.calldata.size < 2 ^ 255) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv (by omega) hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hhi hsize
  have hgt :
      UInt256.gt (calldataWord I.calldata 4) ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 by rfl]
    exact Nat.le_of_not_gt hoffMax
  have hgt' :
      UInt256.gt
          (uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + ⟨0⟩).toNat 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ := by
    simpa [calldataWord] using! hgt
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataStart_slt_zero_of_size_high I.calldata hoffMax hsize hsizeSign
  have r1 := stringStoreLite_block_645_taken (by rd_stack) (by erw [hslt]; decide) hdec
  have rd560 := stringStoreLite_block_696 (by rd_stack) <|
    stringStoreLite_block_667_taken (by rd_stack) (by erw [hgt']; decide) r1
  simp only [rd_block] at rd560
  exact stringStoreLiteX_stringDecoder560LengthShort rd560
    (by simpa [calldataWord] using! hstart) (by evm_ov)

theorem stringStoreLiteX_setDecoderLengthHuge {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hlenMax :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨1⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv (by omega) hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hhi hsize
  have hgt :
      UInt256.gt (calldataWord I.calldata 4) ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 by rfl]
    exact Nat.le_of_not_gt hoffMax
  have hgt' :
      UInt256.gt
          (uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + ⟨0⟩).toNat 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ := by
    simpa [calldataWord] using! hgt
  have r1 := stringStoreLite_block_645_taken (by rd_stack) (by erw [hslt]; decide) hdec
  have rd560 := stringStoreLite_block_696 (by rd_stack) <|
    stringStoreLite_block_667_taken (by rd_stack) (by erw [hgt']; decide) r1
  simp only [rd_block] at rd560
  exact stringStoreLiteX_stringDecoder560LengthHuge rd560
    (by simpa [calldataWord] using! hstart)
    (by simpa [calldataWord] using! hlenMax)
    (by evm_ov)

theorem stringStoreLiteX_setDecoderPayloadShort {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hlenMax :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩)
    (hpayload :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨1⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv (by omega) hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hhi hsize
  have hgt :
      UInt256.gt (calldataWord I.calldata 4) ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 by rfl]
    exact Nat.le_of_not_gt hoffMax
  have hgt' :
      UInt256.gt
          (uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + ⟨0⟩).toNat 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ := by
    simpa [calldataWord] using! hgt
  have r1 := stringStoreLite_block_645_taken (by rd_stack) (by erw [hslt]; decide) hdec
  have rd560 := stringStoreLite_block_696 (by rd_stack) <|
    stringStoreLite_block_667_taken (by rd_stack) (by erw [hgt']; decide) r1
  simp only [rd_block] at rd560
  exact stringStoreLiteX_stringDecoder560PayloadShort rd560
    (by simpa [calldataWord] using! hstart)
    (by simpa [calldataWord] using! hlenMax)
    (by simpa [calldataWord] using! hpayload)
    (by evm_ov)

theorem stringStoreLiteX_setDecoderOkCore {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩)
    (hlenMax :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩)
    (hpayload :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨175⟩
      [ uInt256OfByteArray
          (I.calldata.readBytes
            ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32),
        (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩),
        ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, hdec⟩ := stringStoreLiteReachSetDecoder (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv (by omega) hsize hsel
  have hslt :
      UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hhi hsize
  have hgt :
      UInt256.gt (calldataWord I.calldata 4) ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 by rfl]
    exact Nat.le_of_not_gt hoffMax
  have hgt' :
      UInt256.gt
          (uInt256OfByteArray (I.calldata.readBytes ((⟨4⟩ : UInt256) + ⟨0⟩).toNat 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ := by
    simpa [calldataWord] using! hgt
  have r1 := stringStoreLite_block_645_taken (by rd_stack) (by erw [hslt]; decide) hdec
  have rd560 := stringStoreLite_block_696 (by rd_stack) <|
    stringStoreLite_block_667_taken (by rd_stack) (by erw [hgt']; decide) r1
  simp only [rd_block] at rd560
  obtain ⟨_, _, rd708⟩ := stringStoreLiteX_stringDecoder560Ok rd560
    (by simpa [calldataWord] using! hstart)
    (by simpa [calldataWord] using! hlenMax)
    (by simpa [calldataWord] using! hpayload)
    (by jump_dest)
    (by evm_ov)
  have r175 := stringStoreLite_block_88 (by rd_stack) <|
    stringStoreLite_block_708 (by rd_stack) (by jump_dest) rd708
  exact ⟨_, _, by simpa [calldataWord] using! r175⟩

def setCalldataMem
    (cd : ByteArray) (len payloadStart : UInt256) : ByteArray :=
  cd.write payloadStart.toNat (currentLengthMem len) 160 len.toNat

def setPaddedMem
    (cd : ByteArray) (len payloadStart : UInt256) : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0
    (setCalldataMem cd len payloadStart) (((⟨160⟩ : UInt256) + len).toNat) 32

def setHelperEntryAw (len : UInt256) : UInt256 :=
  UInt256.ofNat
    (MachineState.M
      (UInt256.ofNat
        (MachineState.M (UInt256.ofNat 5).toNat 160 len.toNat)).toNat
      (((⟨160⟩ : UInt256) + len).toNat) 32)

def setHelperPayloadAw (len : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M (setHelperEntryAw len).toNat 160 32)

def setHelperPayloadWord
    (cd : ByteArray) (len payloadStart : UInt256) : UInt256 :=
  if (⟨160⟩ : UInt256).toNat ≥ (setPaddedMem cd len payloadStart).size then
    ⟨0⟩
  else
    UInt256.ofNat (fromByteArrayBigEndian
      ((setPaddedMem cd len payloadStart).readWithPadding (⟨160⟩ : UInt256).toNat 32))

def setShortPackedHeader (payloadWord lenWord : UInt256) : UInt256 :=
  UInt256.lor
    (UInt256.land payloadWord
      (UInt256.lnot (UInt256.shiftRight (UInt256.lnot ⟨0⟩) (UInt256.mul ⟨8⟩ lenWord))))
    (UInt256.mul ⟨2⟩ lenWord)

theorem stringStoreLiteX_setReachStorageWriteMem {σ A I} {g : Sat256}
    {len payloadStart : UInt256} {k C : Nat}
    (rd : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨175⟩
      [len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨1350⟩
        [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart,
          ⟨93⟩, stringStoreLiteSelWord I]
        (setPaddedMem I.calldata len payloadStart)
        (setHelperEntryAw len)
        ByteArray.empty σ k' C' := by
  have r1 := stringStoreLite_block_247 (by rd_stack) (stringStoreLite_block_175 (by rd_stack) rd)
  simp only [rd_block] at r1
  rw [memLoad64_solcFreePtrMem] at r1
  have haw : M (M (M (UInt256.ofNat 3) (UInt256.ofNat 64) ⟨32⟩) (UInt256.ofNat 64) ⟨32⟩)
      ⟨128⟩ ⟨32⟩ = UInt256.ofNat 5 := by decide
  rw [haw] at r1
  exact ⟨_, _, r1⟩

theorem setCalldataMem_read128
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setCalldataMem cd len payloadStart).readWithPadding 128 32 =
      UInt256.toByteArray len := by
  exact solcBytesSetCalldataMem_read128 cd len payloadStart hlen hsrc

theorem setCalldataMem_read64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setCalldataMem cd len payloadStart).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  exact solcBytesSetCalldataMem_read64 cd len payloadStart hlen hsrc

theorem setCalldataMem_size
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setCalldataMem cd len payloadStart).size = 160 + len.toNat := by
  exact solcBytesSetCalldataMem_size cd len payloadStart hlen hsrc

set_option maxHeartbeats 800000 in
theorem setCalldataMem_extract_payload
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setCalldataMem cd len payloadStart).extract 160 (160 + len.toNat) =
      cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat) := by
  exact solcBytesSetCalldataMem_extract_payload cd len payloadStart hlen hsrc

theorem setPaddedMem_read128
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hadd : (((⟨160⟩ : UInt256) + len).toNat) = 160 + len.toNat) :
    (setPaddedMem cd len payloadStart).readWithPadding 128 32 =
      UInt256.toByteArray len := by
  exact solcBytesSetPaddedMem_read128 cd len payloadStart hlen hsrc hadd

theorem setPaddedMem_read64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hadd : (((⟨160⟩ : UInt256) + len).toNat) = 160 + len.toNat) :
    (setPaddedMem cd len payloadStart).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  exact solcBytesSetPaddedMem_read64 cd len payloadStart hlen hsrc hadd

theorem setPaddedMem_size_ge160
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hadd : (((⟨160⟩ : UInt256) + len).toNat) = 160 + len.toNat) :
    160 ≤ (setPaddedMem cd len payloadStart).size := by
  exact solcBytesSetPaddedMem_size_ge160 cd len payloadStart hlen hsrc hadd

theorem setPaddedMem_size
    (cd : ByteArray) (len payloadStart : UInt256)
    (hlen : len.toNat ≠ 0)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size)
    (hadd : (((⟨160⟩ : UInt256) + len).toNat) = 160 + len.toNat) :
    (setPaddedMem cd len payloadStart).size = 192 + len.toNat := by
  exact solcBytesSetPaddedMem_size cd len payloadStart hlen hsrc hadd

theorem setDecodedValueBytes_eq_extract {I : ExecutionEnv} {len payloadStart : UInt256}
    (hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart :
      payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    setDecodedValueBytes I =
      I.calldata.extract payloadStart.toNat (payloadStart.toNat + len.toNat) := by
  apply byteArray_eq_of_toList_eq
  rw [setDecodedValueBytes_toList]
  rw [byteArray_toList_eq (I.calldata.extract payloadStart.toNat
    (payloadStart.toNat + len.toNat))]
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [← byteArray_toList_eq I.calldata]
  have hstart :
      payloadStart.toNat = 4 + (calldataWord I.calldata 4).toNat + 32 := by
    rw [hpayloadStart, calldataPayloadStart_toNat I.calldata hoffMax]
  have hlen :
      len.toNat =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat := by
    rw [hlenAbi]
  rw [hstart, hlen]
  rw [List.drop_drop]
  rw [show 4 + ((calldataWord I.calldata 4).toNat + 32) =
      4 + (calldataWord I.calldata 4).toNat + 32 by omega]
  rw [show 4 + (calldataWord I.calldata 4).toNat + 32 +
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat -
        (4 + (calldataWord I.calldata 4).toNat + 32) =
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat by omega]

set_option maxHeartbeats 800000 in
theorem setPaddedMem_read160_short_toList
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    ((setPaddedMem cd len payloadStart).readWithPadding 160 32).toList =
      (cd.extract payloadStart.toNat (payloadStart.toNat + len.toNat)).toList ++
        List.replicate (32 - len.toNat) 0 := by
  exact solcBytesSetPaddedMem_read160_short_toList cd len payloadStart hnz hshort hsrc

theorem setHelperEntryAw_eq_7_of_short_nonzero {len : UInt256}
    (hnz : len.toNat ≠ 0) (hshort : len.toNat < 32) :
    setHelperEntryAw len = ⟨7⟩ := by
  apply u256_inj
  dsimp [setHelperEntryAw]
  simp only [MachineState.M]
  rw [solcBytesSetDataEnd_toNat_of_short hshort]
  have hcopy : (160 + len.toNat + 31) / 32 = 6 := by omega
  have hpad : (160 + len.toNat + 32 + 31) / 32 = 7 := by omega
  rw [hcopy, hpad]
  decide

theorem setHelperEntryAw_mload128_of_short_nonzero {len : UInt256}
    (hnz : len.toNat ≠ 0) (hshort : len.toNat < 32) :
    ¬ (⟨128⟩ : UInt256) ≥ setHelperEntryAw len * ⟨32⟩ := by
  rw [setHelperEntryAw_eq_7_of_short_nonzero hnz hshort]
  decide

theorem setHelperEntryAw_ge5_of_u64 {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    5 ≤ (setHelperEntryAw len).toNat := by
  let copyWords := MachineState.M (UInt256.ofNat 5).toNat 160 len.toNat
  have hcopyNoWrap : copyWords * 32 < UInt256.size := by
    dsimp [copyWords]
    apply machineState_M_mul32_lt_of_bounds
    · change 5 * 32 < UInt256.size
      norm_num [UInt256.size]
    · have hmax : 160 + ABI.solcMaxU64 + 31 < UInt256.size := by
        norm_num [ABI.solcMaxU64, UInt256.size]
      omega
  have hcopySize : copyWords < UInt256.size := by
    have hle : copyWords ≤ copyWords * 32 := by
      simpa using Nat.mul_le_mul_left copyWords (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hcopyNoWrap
  have hcopyToNat : (UInt256.ofNat copyWords).toNat = copyWords :=
    ulit_toNat' copyWords hcopySize
  have hentryNoWrap :
      MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 * 32 <
        UInt256.size := by
    apply machineState_M_mul32_lt_of_bounds
    · exact hcopyNoWrap
    · rw [solcBytesSetDataEnd_toNat_of_u64 hlenMax]
      have hmax : 160 + ABI.solcMaxU64 + 32 + 31 < UInt256.size := by
        norm_num [ABI.solcMaxU64, UInt256.size]
      omega
  have hentrySize :
      MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 < UInt256.size := by
    have hle :
        MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 ≤
          MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 * 32 := by
      simpa using Nat.mul_le_mul_left
        (MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32)
        (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hentryNoWrap
  dsimp [setHelperEntryAw]
  change 5 ≤
    (UInt256.ofNat
      (MachineState.M (UInt256.ofNat copyWords).toNat (((⟨160⟩ : UInt256) + len).toNat)
        32)).toNat
  rw [hcopyToNat, ulit_toNat' _ hentrySize]
  exact le_trans (by
      dsimp [copyWords]
      change 5 ≤ MachineState.M 5 160 len.toNat
      exact machineState_M_ge_left)
    (machineState_M_ge_left (s := copyWords)
      (f := (((⟨160⟩ : UInt256) + len).toNat)) (l := 32))

theorem setHelperEntryAw_mul32_lt_of_u64 {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    (setHelperEntryAw len).toNat * 32 < UInt256.size := by
  let copyWords := MachineState.M (UInt256.ofNat 5).toNat 160 len.toNat
  have hcopyNoWrap : copyWords * 32 < UInt256.size := by
    dsimp [copyWords]
    apply machineState_M_mul32_lt_of_bounds
    · change 5 * 32 < UInt256.size
      norm_num [UInt256.size]
    · have hmax : 160 + ABI.solcMaxU64 + 31 < UInt256.size := by
        norm_num [ABI.solcMaxU64, UInt256.size]
      omega
  have hcopySize : copyWords < UInt256.size := by
    have hle : copyWords ≤ copyWords * 32 := by
      simpa using Nat.mul_le_mul_left copyWords (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hcopyNoWrap
  have hcopyToNat : (UInt256.ofNat copyWords).toNat = copyWords :=
    ulit_toNat' copyWords hcopySize
  have hentryNoWrap :
      MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 * 32 <
        UInt256.size := by
    apply machineState_M_mul32_lt_of_bounds
    · exact hcopyNoWrap
    · rw [solcBytesSetDataEnd_toNat_of_u64 hlenMax]
      have hmax : 160 + ABI.solcMaxU64 + 32 + 31 < UInt256.size := by
        norm_num [ABI.solcMaxU64, UInt256.size]
      omega
  have hentrySize :
      MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 < UInt256.size := by
    have hle :
        MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 ≤
          MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32 * 32 := by
      simpa using Nat.mul_le_mul_left
        (MachineState.M copyWords (((⟨160⟩ : UInt256) + len).toNat) 32)
        (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hentryNoWrap
  dsimp [setHelperEntryAw]
  change
    (UInt256.ofNat
      (MachineState.M (UInt256.ofNat copyWords).toNat (((⟨160⟩ : UInt256) + len).toNat)
        32)).toNat * 32 < UInt256.size
  rw [hcopyToNat, ulit_toNat' _ hentrySize]
  exact hentryNoWrap

theorem setHelperEntryAw_mload128_of_u64 {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    ¬ (⟨128⟩ : UInt256) ≥ setHelperEntryAw len * ⟨32⟩ :=
  set_Mul32_not_le128_of_ge5
    (setHelperEntryAw_ge5_of_u64 (len := len) hlenMax)
    (setHelperEntryAw_mul32_lt_of_u64 (len := len) hlenMax)

theorem setHelperEntryAw_mload64_of_u64 {len : UInt256}
    (hlenMax : len.toNat ≤ ABI.solcMaxU64) :
    ¬ (⟨64⟩ : UInt256) ≥ setHelperEntryAw len * ⟨32⟩ :=
  set_Mul32_not_le64_of_ge5
    (setHelperEntryAw_ge5_of_u64 (len := len) hlenMax)
    (setHelperEntryAw_mul32_lt_of_u64 (len := len) hlenMax)

theorem setHelperEntryAw_mload160_of_short_nonzero {len : UInt256}
    (hnz : len.toNat ≠ 0) (hshort : len.toNat < 32) :
    ¬ (⟨160⟩ : UInt256) ≥ setHelperEntryAw len * ⟨32⟩ := by
  rw [setHelperEntryAw_eq_7_of_short_nonzero hnz hshort]
  decide

theorem setHelperPayloadWord_eq_mload160_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    setHelperPayloadWord cd len payloadStart =
      UInt256.ofNat (fromByteArrayBigEndian
        ((setPaddedMem cd len payloadStart).readWithPadding 160 32)) := by
  unfold setHelperPayloadWord
  rw [if_neg]
  · rfl
  · have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
      (solcBytesSetDataEnd_toNat_of_short hshort)
    rw [show (⟨160⟩ : UInt256).toNat = 160 from by decide]
    omega

theorem setHelperPayloadWord_eq_decodedPayloadWord {I : ExecutionEnv}
    {len payloadStart : UInt256}
    (hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart :
      payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)) :
    setHelperPayloadWord I.calldata len payloadStart =
      uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding 0 32) := by
  rw [setHelperPayloadWord_eq_mload160_short_nonzero I.calldata len payloadStart hnz hshort hsrc]
  rw [uInt256OfByteArray_eq]
  apply congrArg UInt256.ofNat
  apply congrArg fromByteArrayBigEndian
  apply byteArray_eq_of_toList_eq
  rw [setPaddedMem_read160_short_toList I.calldata len payloadStart hnz hshort hsrc]
  rw [setDecodedValueBytes_readWithPadding_short_toList
    (I := I)
    (by simpa [← hlenAbi] using hshort)
    (by simpa [← hlenAbi] using hnz)
    hpayload]
  rw [setDecodedValueBytes_eq_extract hlenAbi hpayloadStart hoffMax]
  rw [show (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat =
      len.toNat by rw [hlenAbi]]

theorem setShortPackedHeader_eq_solidityShortBytesWord {I : ExecutionEnv}
    {len payloadStart : UInt256}
    (hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat))
    (hpayloadStart :
      payloadStart = (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩))
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)) :
    setShortPackedHeader (setHelperPayloadWord I.calldata len payloadStart) len =
      solidityShortBytesWord (setDecodedValueBytes I) := by
  have hpayloadWord :=
    setHelperPayloadWord_eq_decodedPayloadWord (I := I) (len := len)
      (payloadStart := payloadStart) hlenAbi hpayloadStart hoffMax hnz hshort hsrc hpayload
  have hsize : (setDecodedValueBytes I).size = len.toNat := by
    rw [setDecodedValueBytes_size hpayload]
    rw [hlenAbi]
  have hvalueShort : (setDecodedValueBytes I).size < 32 := by
    rw [hsize]
    exact hshort
  have hvalueNonzero : (setDecodedValueBytes I).size ≠ 0 := by
    rw [hsize]
    exact hnz
  have hlow₀ :=
    uInt256OfByteArray_readWithPadding_zero_low_zero
      (setDecodedValueBytes I) hvalueNonzero hvalueShort
  have hlow :
      (uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding 0 32)).toNat %
        2 ^ (256 - 8 * len.toNat) = 0 := by
    rw [show 256 - 8 * len.toNat = 8 * (32 - (setDecodedValueBytes I).size) by
      rw [hsize]
      omega]
    exact hlow₀
  have htag :
      UInt256.mul ⟨2⟩ len = UInt256.ofNat ((setDecodedValueBytes I).size * 2) := by
    apply u256_inj
    rw [u256_mul_toNat]
    change (2 * len.toNat) % UInt256.size =
      ((setDecodedValueBytes I).size * 2) % UInt256.size
    rw [hsize, Nat.mul_comm]
  rw [setShortPackedHeader, solidityShortBytesWord, hpayloadWord,
    shortPackedHeader_mask_of_short hshort]
  rw [u256_land_high_mask_eq_self (w :=
    uInt256OfByteArray ((setDecodedValueBytes I).readWithPadding 0 32))
    (k := 256 - 8 * len.toNat) (by omega) hlow]
  rw [htag]

theorem setHelperPayloadAw_eq_7_of_short_nonzero {len : UInt256}
    (hnz : len.toNat ≠ 0) (hshort : len.toNat < 32) :
    setHelperPayloadAw len = ⟨7⟩ := by
  apply u256_inj
  dsimp [setHelperPayloadAw]
  rw [setHelperEntryAw_eq_7_of_short_nonzero hnz hshort]
  decide

theorem setPaddedMem_mload128_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨128⟩ : UInt256).toNat ≥ (setPaddedMem cd len payloadStart).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((setPaddedMem cd len payloadStart).readWithPadding
            (⟨128⟩ : UInt256).toNat 32))) = len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256)) (v := len)
    (by
      have hge := setPaddedMem_size_ge160 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
      omega)
    (by
      simpa [show (⟨128⟩ : UInt256).toNat = 128 from by decide] using
        setPaddedMem_read128 cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort))

theorem setPaddedMem_mload128_nonzero_u64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨128⟩ : UInt256).toNat ≥ (setPaddedMem cd len payloadStart).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((setPaddedMem cd len payloadStart).readWithPadding
            (⟨128⟩ : UInt256).toNat 32))) = len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨128⟩ : UInt256)) (v := len)
    (by
      have hge := setPaddedMem_size_ge160 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_u64 hlenMax)
      rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
      omega)
    (by
      simpa [show (⟨128⟩ : UInt256).toNat = 128 from by decide] using
        setPaddedMem_read128 cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_u64 hlenMax))

theorem setPaddedMem_mload64_short_nonzero
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (setPaddedMem cd len payloadStart).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((setPaddedMem cd len payloadStart).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = currentLengthFreePtr len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := currentLengthFreePtr len)
    (by
      have hge := setPaddedMem_size_ge160 cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]
      omega)
    (by
      simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
        setPaddedMem_read64 cd len payloadStart hnz hsrc
          (solcBytesSetDataEnd_toNat_of_short hshort))

def setShortReturnMem
    (cd : ByteArray) (len payloadStart : UInt256) : ByteArray :=
  len.toByteArray.write 0 (setPaddedMem cd len payloadStart) 192 32

theorem setShortReturnMem_read64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setShortReturnMem cd len payloadStart).readWithPadding 64 32 =
      UInt256.toByteArray (currentLengthFreePtr len) := by
  rw [setShortReturnMem]
  rw [write32_read_below (UInt256.toByteArray len)
    (setPaddedMem cd len payloadStart) 192 64
    (by rw [toByteArray_size])
    (by
      rw [setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)]
      omega)
    (by decide)]
  exact setPaddedMem_read64 cd len payloadStart hnz hsrc
    (solcBytesSetDataEnd_toNat_of_short hshort)

theorem setShortReturnMem_mload64
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (if (⟨64⟩ : UInt256).toNat ≥ (setShortReturnMem cd len payloadStart).size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian
          ((setShortReturnMem cd len payloadStart).readWithPadding
            (⟨64⟩ : UInt256).toNat 32))) = currentLengthFreePtr len := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256))
    (v := currentLengthFreePtr len)
    (by
      rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide, setShortReturnMem]
      have hsize := setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)
      rw [write32_eq (UInt256.toByteArray len) (setPaddedMem cd len payloadStart) 192
        (by rw [toByteArray_size])
        (by rw [hsize]; omega)]
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
        ByteArray.size_extract, toByteArray_size, hsize]
      omega)
    (by
      simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using
        setShortReturnMem_read64 cd len payloadStart hnz hshort hsrc)

theorem setShortReturnMem_read192
    (cd : ByteArray) (len payloadStart : UInt256)
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ cd.size) :
    (setShortReturnMem cd len payloadStart).readWithPadding 192 32 =
      UInt256.toByteArray len := by
  rw [setShortReturnMem]
  rw [write32_read_back (UInt256.toByteArray len)
    (setPaddedMem cd len payloadStart) 192
    (by rw [toByteArray_size])
    (by
      rw [setPaddedMem_size cd len payloadStart hnz hsrc
        (solcBytesSetDataEnd_toNat_of_short hshort)]
      omega)]
  rw [toByteArray_extract_all]

theorem stringStoreLiteX_setEmptyReachStorageWrite {σ A I} {g : Sat256}
    {payloadStart : UInt256} {k C : Nat}
    (rd : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨175⟩
      [⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨1350⟩
        [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
          ⟨93⟩, stringStoreLiteSelWord I]
        currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k' C' := by
  have r1 := stringStoreLite_block_247 (by rd_stack) (stringStoreLite_block_175 (by rd_stack) rd)
  simp only [rd_block] at r1
  rw [memLoad64_solcFreePtrMem, show (⟨0⟩ : UInt256).toNat = 0 from rfl,
    byteArray_write_zero_length] at r1
  exact ⟨_, _, r1⟩

/-- Static mode at pc 1446 (`JUMPDEST; DUP7; SSTORE`, the short-string header store): the
    `SSTORE` halts. -/
theorem stringStoreLiteX_static1446 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 1446)
      (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    (hpf : ee.perm = false) (hov : R.length + 8 ≤ 1024) :
    RDstatic fork stringStoreLiteBytecode g s0 := by
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 1446) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup7 d1.head (by evm_ov)
  exact RD.sstoreStatic r2 hpf (d1.next 1 rfl).head (by evm_ov)

theorem stringStoreLiteX_setWriteShortPackedFrom1436 {σinit A I}
    {g : Sat256} {τ : AccountMap} {payloadStart len oldLen payloadWord aw : UInt256}
    {mem rdata : ByteArray} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1436⟩
      [payloadWord, UInt256.gt len ⟨31⟩, ⟨32⟩, oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        mem aw rdata
        (sstoreAccountMap I.codeOwner τ ⟨0⟩
          (setShortPackedHeader payloadWord len)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  have r1 := stringStoreLite_block_1283 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1295 (by rd_stack) <| stringStoreLite_block_1323 (by rd_stack) <|
    stringStoreLite_block_1436 (by rd_stack) hreach
  have r2 := stringStoreLite_block_1334 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1310 (by rd_stack) (by jump_dest) r1
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static1446 r2 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r3⟩ := stringStoreLite_block_1446 (by rd_stack) hperm r2
  exact ⟨_, _, stringStoreLite_block_1549 (by rd_stack) (by jump_dest) r3⟩

theorem stringStoreLiteX_setWriteShortPayloadLoadedFrom1405 {σinit A I}
    {g : Sat256} {τ : AccountMap} {payloadStart len oldLen : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
      ByteArray.empty τ k C) :
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨1436⟩
        [setHelperPayloadWord I.calldata len payloadStart, UInt256.gt len ⟨31⟩, ⟨32⟩,
          oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
          payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (setPaddedMem I.calldata len payloadStart) (setHelperPayloadAw len)
        ByteArray.empty τ k' C' := by
  have hnotGt31 : UInt256.gt len ⟨31⟩ = ⟨0⟩ := u256_gt31_eq_zero_of_lt32 hshort
  have hnonzero : len ≠ ⟨0⟩ := by
    intro hzero
    exact hnz (by rw [hzero]; rfl)
  have r1 := stringStoreLite_block_1405_fallthrough (by rd_stack)
    (by erw [hnotGt31]; decide) hreach
  have r2 := stringStoreLite_block_1430 (by rd_stack) <|
    stringStoreLite_block_1423_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hnonzero) r1
  exact ⟨_, _, r2⟩

theorem stringStoreLiteX_setWriteShortNonemptyFrom1405 {σinit A I}
    {g : Sat256} {τ : AccountMap} {payloadStart len oldLen : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨1405⟩
      [oldLen, len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len,
        payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
      ByteArray.empty τ k C) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σinit g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (setPaddedMem I.calldata len payloadStart) (setHelperPayloadAw len)
        ByteArray.empty
        (sstoreAccountMap I.codeOwner τ ⟨0⟩
          (setShortPackedHeader (setHelperPayloadWord I.calldata len payloadStart) len)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σinit g A I)) := by
  obtain ⟨_, _, rd1436⟩ :=
    stringStoreLiteX_setWriteShortPayloadLoadedFrom1405 (σinit := σinit) (τ := τ)
      hnz hshort hreach
  exact stringStoreLiteX_setWriteShortPackedFrom1436 (σinit := σinit) (τ := τ)
    (payloadWord := setHelperPayloadWord I.calldata len payloadStart)
    rd1436

theorem stringStoreLiteX_setWriteShortNonemptyValid {σ A I} {g : Sat256}
    {payloadStart len oldLen : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (holdLen :
      oldLen = UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        (setPaddedMem I.calldata len payloadStart) (setHelperPayloadAw len)
        ByteArray.empty
        (sstoreAccountMap I.codeOwner σ ⟨0⟩
          (setShortPackedHeader (setHelperPayloadWord I.calldata len payloadStart) len)) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) hreach
  simp only [rd_block] at r1
  have hm : memLoad ⟨128⟩ (setPaddedMem I.calldata len payloadStart) = len :=
    setPaddedMem_mload128_short_nonzero I.calldata len payloadStart hnz hshort hsrc
  have haw : M (setHelperEntryAw len) ⟨128⟩ ⟨32⟩ = setHelperEntryAw len := by
    rw [setHelperEntryAw_eq_7_of_short_nonzero hnz hshort]; decide
  rw [hm, haw] at r1
  have hgtMax : UInt256.gt len ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 from rfl]
    norm_num [ABI.solcMaxU64]
    omega
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by erw [hgtMax]; decide) r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← holdLen] using hvalid
  obtain ⟨_, _, r3⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem
    (hreach := ⟨_, _, r2⟩)
    (header := currentLengthHeaderWord σ I) (ret := ⟨1394⟩)
    (rest := [len, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩,
      len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I])
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← holdLen] at r3
  have hvalid0 : UInt256.sub ⟨0⟩ (UInt256.lt oldLen ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have holdNotGt31 : UInt256.gt oldLen ⟨31⟩ = ⟨0⟩ :=
    u256_gt31_eq_zero_of_lt32 (solidityShortBytesValid_lt32 hvalid0)
  have r4 := stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1200_taken (by rd_stack) (by erw [holdNotGt31]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r3
  exact stringStoreLiteX_setWriteShortNonemptyFrom1405 (σinit := σ) (τ := σ) hnz hshort r4

theorem stringStoreLiteX_setEmptyWriteShortValid {σ A I} {g : Sat256}
    {payloadStart len : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hlen :
      len = UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty
        (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) hreach
  simp only [rd_block] at r1
  have hm : memLoad ⟨128⟩ currentLengthZeroReturnMem = ⟨0⟩ := currentLengthZeroReturnMem_mload128
  have haw : M (UInt256.ofNat 6) ⟨128⟩ ⟨32⟩ = UInt256.ofNat 6 := by decide
  rw [hm, haw] at r1
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by decide) r1
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠
        ⟨0⟩ := by
    simpa [← hlen] using hvalid
  obtain ⟨_, _, r3⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem
    (hreach := ⟨_, _, r2⟩)
    (header := currentLengthHeaderWord σ I) (ret := ⟨1394⟩)
    (rest := [⟨0⟩, ⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩,
      payloadStart, ⟨93⟩, stringStoreLiteSelWord I])
    hflag hvalidHeader (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← hlen] at r3
  have hvalid0 : UInt256.sub ⟨0⟩ (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have hnotGt31 : UInt256.gt len ⟨31⟩ = ⟨0⟩ :=
    u256_gt31_eq_zero_of_lt32 (solidityShortBytesValid_lt32 hvalid0)
  have r4 := stringStoreLite_block_1278 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1200_taken (by rd_stack) (by erw [hnotGt31]; decide) <|
    stringStoreLite_block_1394 (by rd_stack) r3
  have r5 := stringStoreLite_block_1423_taken (by rd_stack) (by decide) <|
    stringStoreLite_block_1405_fallthrough (by rd_stack) (by decide) r4
  rcases stringStoreLiteX_setWriteShortPackedFrom1436 (payloadWord := ⟨0⟩) (len := ⟨0⟩) r5 with
    ⟨hp, k', C', r⟩ | h
  · rw [show setShortPackedHeader ⟨0⟩ ⟨0⟩ = ⟨0⟩ by decide] at r
    exact Or.inl ⟨hp, k', C', r⟩
  · exact Or.inr h

theorem stringStoreLiteX_setEmptyWriteShortZero {σ A I} {g : Sat256}
    {payloadStart : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hheader : currentLengthHeaderWord σ I = ⟨0⟩) :
    (I.perm = true ∧
    ∃ k' C',
      RD fork stringStoreLiteBytecode I g
        (initState σ g A I) ⟨261⟩
        [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
        currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty
        (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩) k' C') ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  exact stringStoreLiteX_setEmptyWriteShortValid (len := ⟨0⟩) hreach
    (by rw [hheader]; decide) (by rw [hheader]; decide) (by rw [hheader]; decide)

theorem stringStoreLiteX_setEmptyWriteLongMalformed {σ A I} {g : Sat256}
    {payloadStart : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) hreach
  simp only [rd_block] at r1
  rw [show memLoad ⟨128⟩ currentLengthZeroReturnMem = ⟨0⟩ from
    currentLengthZeroReturnMem_mload128] at r1
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by decide) r1
  exact stringStoreLiteX_bytesLengthDecoderLongMalformed ⟨_, _, r2⟩
    (header := currentLengthHeaderWord σ I) hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_setEmptyWriteShortMalformed {σ A I} {g : Sat256}
    {payloadStart : UInt256} {k C : Nat}
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) =
        ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) hreach
  simp only [rd_block] at r1
  rw [show memLoad ⟨128⟩ currentLengthZeroReturnMem = ⟨0⟩ from
    currentLengthZeroReturnMem_mload128] at r1
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by decide) r1
  exact stringStoreLiteX_bytesLengthDecoderShortMalformed ⟨_, _, r2⟩
    (header := currentLengthHeaderWord σ I) hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_setShortNonemptyWriteLongMalformed
    {σ A I} {g : Sat256}
    {payloadStart len : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) hreach
  simp only [rd_block] at r1
  rw [show memLoad ⟨128⟩ (setPaddedMem I.calldata len payloadStart) = len from
    setPaddedMem_mload128_nonzero_u64 I.calldata len payloadStart hnz hlenMax hsrc] at r1
  have hgtMax : UInt256.gt len ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 from rfl]
    exact hlenMax
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by erw [hgtMax]; decide) r1
  exact stringStoreLiteX_bytesLengthDecoderLongMalformed ⟨_, _, r2⟩
    (header := currentLengthHeaderWord σ I) hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_setShortNonemptyWriteShortMalformed
    {σ A I} {g : Sat256}
    {payloadStart len : UInt256} {k C : Nat}
    (hnz : len.toNat ≠ 0)
    (hlenMax : len.toNat ≤ ABI.solcMaxU64)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨1350⟩
      [⟨0⟩, ⟨128⟩, ⟨261⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart,
        ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperEntryAw len)
      ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) =
        ⟨0⟩) :
    RDrev fork stringStoreLiteBytecode g (initState σ g A I) := by
  have r1 := stringStoreLite_block_769 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_1350 (by rd_stack) hreach
  simp only [rd_block] at r1
  rw [show memLoad ⟨128⟩ (setPaddedMem I.calldata len payloadStart) = len from
    setPaddedMem_mload128_nonzero_u64 I.calldata len payloadStart hnz hlenMax hsrc] at r1
  have hgtMax : UInt256.gt len ⟨18446744073709551615⟩ = ⟨0⟩ := by
    apply ugt_zero
    rw [show (⟨18446744073709551615⟩ : UInt256).toNat = ABI.solcMaxU64 from rfl]
    exact hlenMax
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_1384 (by rd_stack) <|
    stringStoreLite_block_1359_taken (by rd_stack) (by erw [hgtMax]; decide) r1
  exact stringStoreLiteX_bytesLengthDecoderShortMalformed ⟨_, _, r2⟩
    (header := currentLengthHeaderWord σ I) hflag hbad
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem stringStoreLiteX_setEmptyReturnFromWrite {σ A I}
    {g : Sat256} {payloadStart : UInt256} {σ' : AccountMap}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨261⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      currentLengthZeroReturnMem (UInt256.ofNat 6) ByteArray.empty σ' k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ'
      (UInt256.toByteArray ⟨0⟩) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_261 (by rd_stack) (by jump_dest) r
  simp only [rd_block] at r1
  rw [show memLoad ⟨128⟩ currentLengthZeroReturnMem = ⟨0⟩ from
    currentLengthZeroReturnMem_mload128] at r1
  have r2 := stringStoreLite_block_93 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad (UInt256.ofNat 64) currentLengthZeroReturnMem = ⟨160⟩ from
    currentLengthZeroReturnMem_mload64] at r2
  have r3 := stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_729 (by rd_stack) <| stringStoreLite_block_744 (by rd_stack) r2
  have r4 := stringStoreLite_block_106 (by rd_stack) <|
    stringStoreLite_block_763 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_738 (by rd_stack) (by jump_dest) r3
  simp only [rd_block] at r4
  rw [show (⟨0⟩ : UInt256).toByteArray.write 0 currentLengthZeroReturnMem
      ((⟨160⟩ : UInt256) + ⟨0⟩).toNat 32 = setEmptyReturnMem from rfl,
    show memLoad (UInt256.ofNat 64) setEmptyReturnMem = ⟨160⟩ from setEmptyReturnMem_mload64] at r4
  rw [← setEmptyReturnMem_read160]
  exact r4

theorem stringStoreLiteX_setShortNonemptyReturnFromWrite {σ A I}
    {g : Sat256} {len payloadStart : UInt256} {σ' : AccountMap}
    (hnz : len.toNat ≠ 0)
    (hshort : len.toNat < 32)
    (hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨261⟩
      [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      (setPaddedMem I.calldata len payloadStart) (setHelperPayloadAw len)
      ByteArray.empty σ' k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ'
      (UInt256.toByteArray len) := by
  obtain ⟨_, _, r⟩ := hreach
  have hfree : currentLengthFreePtr len = ⟨192⟩ :=
    currentLengthFreePtr_eq_192_of_short_nonzero
      (by
        intro hzero
        apply hnz
        rw [hzero]
        decide)
      hshort
  have r1 := stringStoreLite_block_261 (by rd_stack) (by jump_dest) r
  simp only [rd_block] at r1
  rw [show memLoad ⟨128⟩ (setPaddedMem I.calldata len payloadStart) = len from
    setPaddedMem_mload128_short_nonzero I.calldata len payloadStart hnz hshort hsrc] at r1
  have r2 := stringStoreLite_block_93 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [show memLoad (UInt256.ofNat 64) (setPaddedMem I.calldata len payloadStart) =
      currentLengthFreePtr len from
    setPaddedMem_mload64_short_nonzero I.calldata len payloadStart hnz hshort hsrc, hfree] at r2
  have r3 := stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_729 (by rd_stack) <| stringStoreLite_block_744 (by rd_stack) r2
  have r4 := stringStoreLite_block_106 (by rd_stack) <|
    stringStoreLite_block_763 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_738 (by rd_stack) (by jump_dest) r3
  simp only [rd_block] at r4
  rw [show len.toByteArray.write 0 (setPaddedMem I.calldata len payloadStart)
      ((⟨192⟩ : UInt256) + ⟨0⟩).toNat 32 = setShortReturnMem I.calldata len payloadStart from rfl,
    show memLoad (UInt256.ofNat 64) (setShortReturnMem I.calldata len payloadStart) =
      currentLengthFreePtr len from
    setShortReturnMem_mload64 I.calldata len payloadStart hnz hshort hsrc, hfree] at r4
  rw [← setShortReturnMem_read192 I.calldata len payloadStart hnz hshort hsrc]
  exact r4

set_option maxHeartbeats 1200000 in
theorem stringStoreLiteX_setShortEmptyValid {σ A I} {g : Sat256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenZero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩)
    (hheader : currentLengthHeaderWord σ I = ⟨0⟩) :
    (I.perm = true ∧
    RDret fork stringStoreLiteBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
      (UInt256.toByteArray ⟨0⟩)) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_zero I.calldata hlenZero
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero I.calldata hsize hoffMax hlenWord hlenZero
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := g) hcode hwv hsz36 hhi hsize hsel hoffMax hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨175⟩
      [⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [payloadStart, hlenZero] using rd175₀
  obtain ⟨_, _, rd1350⟩ := stringStoreLiteX_setEmptyReachStorageWrite
    (payloadStart := payloadStart) rd175
  exact permSplit_bind (stringStoreLiteX_setEmptyWriteShortZero rd1350 hheader)
    fun _ h => stringStoreLiteX_setEmptyReturnFromWrite h

/-- Static mode at pc 465 (`JUMPDEST; PUSH0; DUP3; SSTORE`, the header clear of `delete current`):
    the `SSTORE` halts. -/
theorem stringStoreLiteX_static465 {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    {x0 x1 : UInt256} {R : List UInt256}
    (h : RD fork stringStoreLiteBytecode ee g s0 (UInt256.ofNat 465) (x0 :: x1 :: R)
      mem aw rdata σ k C)
    (hpf : ee.perm = false) (hov : R.length + 4 ≤ 1024) :
    RDstatic fork stringStoreLiteBytecode g s0 := by
  have d0 := Examples.StringStoreLite.Bytecode.decodes_code (t := 465) rfl
  have r1 := h.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  exact RD.sstoreStatic r3 hpf (d2.next 1 rfl).head (by evm_ov)

theorem stringStoreLiteX_clearCurrentZeroReachCopyDecoder {σ A I}
    {g : Sat256}
    (hdecoded : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨307⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      [currentLengthHeaderWord σ I, ⟨351⟩, ⟨0⟩, ⟨160⟩, ⟨0⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I]
      currentLengthZeroMem (UInt256.ofNat 5) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := hdecoded
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_307 (by rd_stack) r
  simp only [rd_block] at r1
  rw [memLoad64_solcFreePtrMem] at r1
  exact ⟨_, _, r1⟩

theorem stringStoreLiteX_clearCurrentZeroReachDelete {σ A I}
    {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨869⟩
      [currentLengthHeaderWord σ I, ⟨351⟩, ⟨0⟩, ⟨160⟩, ⟨0⟩, ⟨0⟩,
        ⟨128⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I]
      currentLengthZeroMem (UInt256.ofNat 5) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hzero : UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩ = ⟨0⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I]
      currentLengthZeroMem (UInt256.ofNat 5) ByteArray.empty σ k C := by
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem
    hreach hflag hvalid (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [hzero] at r1
  have r2 := stringStoreLite_block_426 (by rd_stack) <|
    stringStoreLite_block_351_taken (by rd_stack) (by decide) r1
  simp only [rd_block] at r2
  rw [show memLoad ⟨128⟩ currentLengthZeroMem = ⟨0⟩ from currentLengthZeroMem_mload128] at r2
  exact ⟨_, _, r2⟩

theorem stringStoreLiteX_clearCurrentDeleteShortZero {σ A I}
    {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I]
      currentLengthZeroMem (UInt256.ofNat 5) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hzero : UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩ = ⟨0⟩) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨153⟩
      [⟨0⟩, stringStoreLiteSelWord I]
      currentLengthZeroMem (UInt256.ofNat 5) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_453 (by rd_stack) r
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem ⟨_, _, r1⟩
    (header := currentLengthHeaderWord σ I) hflag hvalid (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [hzero] at r2
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static465 r2 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r3⟩ := stringStoreLite_block_465_fallthrough (by rd_stack) hperm (by decide) r2
  have r4 := stringStoreLite_block_449 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_509 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_477 (by rd_stack) r3
  exact ⟨_, _, r4⟩

theorem stringStoreLiteX_clearCurrentZeroReturnFromWrapper {σ A I}
    {g : Sat256}
    {σ' : AccountMap}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨153⟩
      [⟨0⟩, stringStoreLiteSelWord I]
      currentLengthZeroMem (UInt256.ofNat 5) ByteArray.empty σ' k C) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I) σ'
      (UInt256.toByteArray ⟨0⟩) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_153 (by rd_stack) r
  simp only [rd_block] at r1
  rw [show memLoad (UInt256.ofNat 64) currentLengthZeroMem = ⟨160⟩ from
    currentLengthZeroMem_mload64] at r1
  have r2 := stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_729 (by rd_stack) <| stringStoreLite_block_744 (by rd_stack) r1
  have r3 := stringStoreLite_block_166 (by rd_stack) <|
    stringStoreLite_block_763 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_738 (by rd_stack) (by jump_dest) r2
  simp only [rd_block] at r3
  rw [show (⟨0⟩ : UInt256).toByteArray.write 0 currentLengthZeroMem
      ((⟨160⟩ : UInt256) + ⟨0⟩).toNat 32 = currentLengthZeroReturnMem from rfl,
    show memLoad (UInt256.ofNat 64) currentLengthZeroReturnMem = ⟨160⟩ from
      currentLengthZeroReturnMem_mload64] at r3
  rw [← currentLengthZeroReturnMem_read160]
  exact r3

theorem stringStoreLiteX_clearCurrentShortZeroValid {σ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨145⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hzero : UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩ = ⟨0⟩) :
    (I.perm = true ∧
    RDret fork stringStoreLiteBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
      (UInt256.toByteArray ⟨0⟩)) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have hdecoded₀ := stringStoreLiteX_bytesLengthDecoderShortValid
    (hreach := stringStoreLiteX_clearCurrentReachDecoder hreach)
    (header := currentLengthHeaderWord σ I) (ret := ⟨307⟩)
    (rest := [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I])
    hflag
    hvalid
    (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨_, _, rd307₀⟩ := hdecoded₀
  have hdecoded : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨307⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [hzero] using rd307₀⟩
  have hcopy := stringStoreLiteX_clearCurrentZeroReachCopyDecoder hdecoded
  have hdelStart := stringStoreLiteX_clearCurrentZeroReachDelete hcopy
    hflag hvalid hzero
  exact permSplit_bind
    (stringStoreLiteX_clearCurrentDeleteShortZero hdelStart hflag hvalid hzero)
    fun _ h => stringStoreLiteX_clearCurrentZeroReturnFromWrapper h

theorem stringStoreLiteX_clearCurrentShortReachDelete {σ A I}
    {g : Sat256} {len : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨145⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hlen :
      len = UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩)
    (hnonzero : len ≠ ⟨0⟩) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      (currentLengthPayloadMem len (currentLengthHeaderWord σ I)) (UInt256.ofNat 6)
      ByteArray.empty σ k C := by
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠
          ⟨0⟩ := by
    simpa [← hlen] using hvalid
  obtain ⟨_, _, r1⟩ := stringStoreLiteX_bytesLengthDecoderShortValid
    (hreach := stringStoreLiteX_clearCurrentReachDecoder hreach)
    (header := currentLengthHeaderWord σ I) (ret := ⟨307⟩)
    (rest := [⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨153⟩, stringStoreLiteSelWord I])
    hflag hvalidHeader (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← hlen] at r1
  obtain ⟨_, _, r2⟩ := stringStoreLite_block_307 (by rd_stack) r1
  simp only [rd_block] at r2
  rw [memLoad64_solcFreePtrMem] at r2
  obtain ⟨_, _, r3⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem ⟨_, _, r2⟩
    (header := currentLengthHeaderWord σ I) hflag hvalidHeader (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← hlen] at r3
  have hvalid0 : UInt256.sub ⟨0⟩ (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have hlt32 : len.toNat < 32 := solidityShortBytesValid_lt32 hvalid0
  have hnotGt31 : UInt256.lt ⟨31⟩ len = ⟨0⟩ := u256_gt31_eq_zero_of_lt32 hlt32
  obtain ⟨_, _, r4⟩ := stringStoreLite_block_366 (by rd_stack) <|
    stringStoreLite_block_358_fallthrough (by rd_stack) hnotGt31 <|
    stringStoreLite_block_351_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hnonzero) r3
  have r5 := stringStoreLite_block_426
    (mem := currentLengthPayloadMem len (currentLengthHeaderWord σ I)) (by rd_stack) r4
  simp only [rd_block] at r5
  rw [show memLoad ⟨128⟩ (currentLengthPayloadMem len (currentLengthHeaderWord σ I)) = len from
    currentLengthPayloadMem_mload128 len (currentLengthHeaderWord σ I)] at r5
  exact ⟨_, _, r5⟩

theorem stringStoreLiteX_clearCurrentDeleteShortValid {σ A I}
    {g : Sat256} {len : UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      mem aw rdata σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hlen :
      len = UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨153⟩
      [len, stringStoreLiteSelWord I]
      mem aw rdata
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  have hvalidHeader :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠
          ⟨0⟩ := by
    simpa [← hlen] using hvalid
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_453 (by rd_stack) r
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderShortValidMem ⟨_, _, r1⟩
    (header := currentLengthHeaderWord σ I) hflag hvalidHeader (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← hlen] at r2
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static465 r2 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  have hvalid0 : UInt256.sub ⟨0⟩ (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have hnotGt31 : UInt256.lt ⟨31⟩ len = ⟨0⟩ :=
    u256_gt31_eq_zero_of_lt32 (solidityShortBytesValid_lt32 hvalid0)
  obtain ⟨_, _, r3⟩ := stringStoreLite_block_465_fallthrough (by rd_stack) hperm hnotGt31 r2
  have r4 := stringStoreLite_block_449 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_509 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_477 (by rd_stack) r3
  exact ⟨_, _, r4⟩

theorem stringStoreLiteX_clearCurrentShortReturnFromWrapper {σ A I}
    {g : Sat256} {len : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨153⟩
      [len, stringStoreLiteSelWord I]
      (currentLengthPayloadMem len (currentLengthHeaderWord σ I)) (UInt256.ofNat 6)
      ByteArray.empty (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩) k C)
    (hfree : currentLengthFreePtr len = ⟨192⟩) :
    RDret fork stringStoreLiteBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
      (UInt256.toByteArray len) := by
  obtain ⟨_, _, r⟩ := hreach
  have r1 := stringStoreLite_block_153 (by rd_stack) r
  simp only [rd_block] at r1
  rw [show memLoad (UInt256.ofNat 64) (currentLengthPayloadMem len (currentLengthHeaderWord σ I))
      = ⟨192⟩ from currentLengthPayloadMem_mload64 len _ ⟨192⟩ hfree] at r1
  have r2 := stringStoreLite_block_720 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_729 (by rd_stack) <| stringStoreLite_block_744 (by rd_stack) r1
  have r3 := stringStoreLite_block_166 (by rd_stack) <|
    stringStoreLite_block_763 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_738 (by rd_stack) (by jump_dest) r2
  simp only [rd_block] at r3
  rw [show len.toByteArray.write 0 (currentLengthPayloadMem len (currentLengthHeaderWord σ I))
      ((⟨192⟩ : UInt256) + ⟨0⟩).toNat 32
      = currentLengthPayloadReturnMem len (currentLengthHeaderWord σ I) from rfl,
    show memLoad (UInt256.ofNat 64)
      (currentLengthPayloadReturnMem len (currentLengthHeaderWord σ I)) = ⟨192⟩ from
      currentLengthPayloadReturnMem_mload64 len _ ⟨192⟩ hfree] at r3
  rw [← currentLengthPayloadReturnMem_read192 len (currentLengthHeaderWord σ I)]
  exact r3

theorem stringStoreLiteX_clearCurrentShortValid {σ A I}
    {g : Sat256} {len : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨145⟩ [stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hlen :
      len = UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩)
    (hnonzero : len ≠ ⟨0⟩) :
    (I.perm = true ∧
    RDret fork stringStoreLiteBytecode g (initState σ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
      (UInt256.toByteArray len)) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  have hvalid0 : UInt256.sub ⟨0⟩ (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have hlt32 : len.toNat < 32 := solidityShortBytesValid_lt32 hvalid0
  have hfree : currentLengthFreePtr len = ⟨192⟩ :=
    currentLengthFreePtr_eq_192_of_short_nonzero hnonzero hlt32
  have hdelStart := stringStoreLiteX_clearCurrentShortReachDelete
    (g := g) hreach hflag hlen hvalid hnonzero
  exact permSplit_bind (stringStoreLiteX_clearCurrentDeleteShortValid
    (g := g) hdelStart hflag hlen hvalid)
    fun _ hdel => stringStoreLiteX_clearCurrentShortReturnFromWrapper hdel hfree

def clearCurrentBaseMem : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0 solcFreePtrMem 0 32

def clearCurrentBaseMemFrom (mem : ByteArray) : ByteArray :=
  (⟨0⟩ : UInt256).toByteArray.write 0 mem 0 32

def clearCurrentBaseAw (aw : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M aw.toNat 0 32)

def clearCurrentHashAw (aw : UInt256) : UInt256 :=
  UInt256.ofNat
    (MachineState.M (clearCurrentBaseAw aw).toNat (⟨0⟩ : UInt256).toNat
      (⟨32⟩ : UInt256).toNat)

def clearCurrentBaseWord : UInt256 :=
  UInt256.ofNat (fromByteArrayBigEndian (KEC (clearCurrentBaseMem.readWithPadding 0 32)))

theorem clearCurrentBaseMem_read0 :
    clearCurrentBaseMem.readWithPadding 0 32 = UInt256.toByteArray ⟨0⟩ := by
  exact wordAt0Mem_read0 ⟨0⟩ solcFreePtrMem

theorem clearCurrentBaseWord_eq_solidityBytesDataBaseSlot :
    clearCurrentBaseWord = solidityBytesDataBaseSlot ⟨0⟩ := by
  rw [clearCurrentBaseWord, solidityBytesDataBaseSlot, clearCurrentBaseMem_read0,
    uInt256OfByteArray_eq]

theorem storageLocStore_currentPackedByte_absent_same
    {evm : EVM.State} {off : Fin 32} {byte : UInt8}
    (hmissing : evm.accountMap.get? evm.executionEnv.codeOwner = none) :
    storageLocStore evm (uint8Loc ⟨0⟩ off) (.int byte.toNat) = some evm := by
  unfold storageLocStore
  simp [uint8Loc, storageLocWriteWord, valueToWord]
  exact storageStore_absent evm evm.executionEnv.codeOwner hmissing _ _

theorem clearCurrentBaseMemFrom_read0 (mem : ByteArray) :
    (clearCurrentBaseMemFrom mem).readWithPadding 0 32 = UInt256.toByteArray ⟨0⟩ := by
  exact wordAt0Mem_read0 ⟨0⟩ mem

theorem clearCurrentBaseMemFrom_keccak (mem : ByteArray) :
    UInt256.ofNat
      (fromByteArrayBigEndian (KEC ((clearCurrentBaseMemFrom mem).readWithPadding 0 32))) =
        clearCurrentBaseWord := by
  rw [clearCurrentBaseWord, clearCurrentBaseMemFrom_read0, clearCurrentBaseMem_read0]

theorem stringStoreLiteX_clearDataWordsLoopDone {σinit A I} {g : Sat256}
    {τ : AccountMap} {idx count base ret : UInt256} {rest : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨513⟩
      (idx :: count :: base :: ret :: rest) mem aw rdata τ k C)
    (hdone : UInt256.gt count idx = ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ret rest mem aw rdata τ k C := by
  obtain ⟨_, _, r⟩ := hreach
  exact ⟨_, _, stringStoreLite_block_535 (by rd_stack) hret <|
    stringStoreLite_block_513_taken (by rd_stack) (by rw [hdone]; decide) r⟩

theorem stringStoreLiteX_clearDataWordsLoopStep {σinit A I} {g : Sat256}
    {τ : AccountMap} {idx count base ret : UInt256} {rest : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    (hperm : I.perm = true)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨513⟩
      (idx :: count :: base :: ret :: rest) mem aw rdata τ k C)
    (hcontinue : UInt256.isZero (UInt256.gt count idx) = ⟨0⟩)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨513⟩
      (((⟨1⟩ : UInt256) + idx) :: count :: base :: ret :: rest) mem aw rdata
      (sstoreAccountMap I.codeOwner τ (idx + base) ⟨0⟩) k C := by
  obtain ⟨_, _, r⟩ := hreach
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_522 (by rd_stack) hperm <|
    stringStoreLite_block_513_fallthrough (by rd_stack) hcontinue r
  exact ⟨_, _, r1⟩

theorem stringStoreLiteX_clearDataWordsLoopGenerated {σinit A I} {g : Sat256}
    {τ : AccountMap} {idx count base ret : UInt256} {rest : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256} {fuel : Nat}
    (hperm : I.perm = true)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨513⟩
      (idx :: count :: base :: ret :: rest) mem aw rdata τ k C)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero (UInt256.gt count (clearDataWordsLoopIndex idx i)) = ⟨0⟩)
    (hdone : UInt256.gt count (clearDataWordsLoopIndex idx fuel) = ⟨0⟩)
    (hret : (D_J stringStoreLiteBytecode 0).contains ret = true)
    (hov : rest.length + 6 ≤ 1024) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ret rest mem aw rdata
      (clearDataWordsForwardFrom I.codeOwner τ base idx fuel) k C := by
  induction fuel generalizing idx τ with
  | zero =>
      simpa [clearDataWordsLoopIndex, clearDataWordsForwardFrom] using
        stringStoreLiteX_clearDataWordsLoopDone
          (σinit := σinit) (τ := τ) (idx := idx) (count := count) (base := base)
          (ret := ret) (rest := rest) (mem := mem) (aw := aw) (rdata := rdata)
          hreach hdone hret hov
  | succ n ih =>
      have hstep := stringStoreLiteX_clearDataWordsLoopStep
        (σinit := σinit) (τ := τ) (idx := idx) (count := count) (base := base)
        (ret := ret) (rest := rest) (mem := mem) (aw := aw) (rdata := rdata)
        hperm hreach
        (by simpa [clearDataWordsLoopIndex] using hcontinue 0 (Nat.zero_lt_succ n))
        hov
      have hstep' :
          ∃ k C, RD fork stringStoreLiteBytecode I g
            (initState σinit g A I) ⟨513⟩
            (((⟨1⟩ : UInt256) + idx) :: count :: base :: ret :: rest) mem aw rdata
            (sstoreAccountMap I.codeOwner τ (base + idx) ⟨0⟩) k C := by
        simpa [u256_add_comm idx base] using hstep
      have hcontinueTail : ∀ i, i < n →
          UInt256.isZero
            (UInt256.gt count (clearDataWordsLoopIndex ((⟨1⟩ : UInt256) + idx) i)) =
              ⟨0⟩ := by
        intro i hi
        simpa [clearDataWordsLoopIndex, clearDataWordsLoopIndex_succ_base] using
          hcontinue (i + 1) (Nat.succ_lt_succ hi)
      have hdoneTail :
          UInt256.gt count (clearDataWordsLoopIndex ((⟨1⟩ : UInt256) + idx) n) = ⟨0⟩ := by
        simpa [clearDataWordsLoopIndex, clearDataWordsLoopIndex_succ_base] using hdone
      simpa [clearDataWordsForwardFrom] using
        ih
          (idx := (⟨1⟩ : UInt256) + idx)
          (τ := sstoreAccountMap I.codeOwner τ (base + idx) ⟨0⟩)
          hstep' hcontinueTail hdoneTail

theorem stringStoreLiteX_clearCurrentDeleteLongValidToLoop {σ A I}
    {g : Sat256} {len : UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      mem aw rdata σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hgt31 : UInt256.lt ⟨31⟩ len ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨513⟩
      [⟨0⟩, UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩, clearCurrentBaseWord,
        ⟨508⟩, ⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom mem) (clearCurrentHashAw aw) rdata
      (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  obtain ⟨_, _, r⟩ := hreach
  obtain ⟨_, _, r1⟩ := stringStoreLite_block_453 (by rd_stack) r
  obtain ⟨_, _, r2⟩ := stringStoreLiteX_bytesLengthDecoderLongValidMem ⟨_, _, r1⟩
    (header := currentLengthHeaderWord σ I) hflag hvalid (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  rw [← hlen] at r2
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact Or.inr ⟨hpf, stringStoreLiteX_static465 r2 hpf (by rd_stack)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, r3⟩ := stringStoreLite_block_465_taken (by rd_stack) hperm hgt31 r2
  have r4 := stringStoreLite_block_511 (by rd_stack) <| stringStoreLite_block_483 (by rd_stack) r3
  simp only [rd_block] at r4
  rw [show keccakWord ⟨0⟩ (UInt256.ofNat 32)
      ((⟨0⟩ : UInt256).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) = clearCurrentBaseWord
      from clearCurrentBaseMemFrom_keccak mem] at r4
  exact ⟨_, _, r4⟩

theorem stringStoreLiteX_clearCurrentLoopReturnToWrapper {σinit A I}
    {g : Sat256} {τ : AccountMap} {mem rdata : ByteArray} {aw len : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨508⟩
      [⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      mem aw rdata τ k C) :
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σinit g A I) ⟨153⟩
      [len, stringStoreLiteSelWord I] mem aw rdata τ k C := by
  obtain ⟨_, _, r⟩ := hreach
  exact ⟨_, _, stringStoreLite_block_449 (by rd_stack) (by jump_dest) <|
    stringStoreLite_block_509 (by rd_stack) (by jump_dest) <| stringStoreLite_block_508 (by rd_stack) r⟩

theorem stringStoreLiteX_clearCurrentDeleteLongValidWithLoopSchedule
    {σ A I} {g : Sat256}
    {len : UInt256} {mem rdata : ByteArray} {aw : UInt256} {fuel : Nat}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      mem aw rdata σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hgt31 : UInt256.lt ⟨31⟩ len ≠ ⟨0⟩)
    (hcontinue : ∀ i, i < fuel →
      UInt256.isZero
        (UInt256.gt (UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩)
          (clearDataWordsLoopIndex ⟨0⟩ i)) = ⟨0⟩)
    (hdone :
      UInt256.gt (UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩)
        (clearDataWordsLoopIndex ⟨0⟩ fuel) = ⟨0⟩) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨153⟩
      [len, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom mem) (clearCurrentHashAw aw) rdata
      (clearDataWordsForwardFrom I.codeOwner
        (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
        clearCurrentBaseWord ⟨0⟩ fuel) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  refine permSplit_bind (stringStoreLiteX_clearCurrentDeleteLongValidToLoop
    (g := g) hreach hflag hvalid hlen hgt31) fun hperm hloopStart => ?_
  have hloop := stringStoreLiteX_clearDataWordsLoopGenerated
    (σinit := σ) (τ := sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
    (idx := (⟨0⟩ : UInt256))
    (count := UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩)
    (base := clearCurrentBaseWord)
    (ret := (⟨508⟩ : UInt256))
    (rest := [⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I])
    (mem := clearCurrentBaseMemFrom mem) (aw := clearCurrentHashAw aw)
    (rdata := rdata)
    (fuel := fuel)
    hperm hloopStart hcontinue hdone (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact stringStoreLiteX_clearCurrentLoopReturnToWrapper hloop

theorem stringStoreLiteX_clearCurrentDeleteLongValid {σ A I}
    {g : Sat256} {len : UInt256} {mem rdata : ByteArray} {aw : UInt256}
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨453⟩
      [⟨0⟩, ⟨0⟩, ⟨449⟩, ⟨128⟩, len, ⟨153⟩, stringStoreLiteSelWord I]
      mem aw rdata σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
    (hgt31 : UInt256.lt ⟨31⟩ len ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ k C, RD fork stringStoreLiteBytecode I g
      (initState σ g A I) ⟨153⟩
      [len, stringStoreLiteSelWord I]
      (clearCurrentBaseMemFrom mem) (clearCurrentHashAw aw) rdata
      (clearDataWordsForwardFrom I.codeOwner
        (sstoreAccountMap I.codeOwner σ ⟨0⟩ ⟨0⟩)
        clearCurrentBaseWord ⟨0⟩
        (UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩).toNat) k C) ∨
      (I.perm = false ∧ RDstatic fork stringStoreLiteBytecode g (initState σ g A I)) := by
  let count := UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩
  have hcontinue : ∀ i, i < count.toNat →
      UInt256.isZero (UInt256.gt count (clearDataWordsLoopIndex ⟨0⟩ i)) = ⟨0⟩ := by
    intro i hi
    have hidx : (clearDataWordsLoopIndex ⟨0⟩ i).toNat = i := by
      rw [clearDataWordsLoopIndex_zero_ofNat]
      exact ulit_toNat' i (lt_trans hi count.val.isLt)
    have hgt : UInt256.gt count (clearDataWordsLoopIndex ⟨0⟩ i) = ⟨1⟩ :=
      ugt_one (by simpa [hidx] using hi)
    rw [hgt]
    decide
  have hdone :
      UInt256.gt count (clearDataWordsLoopIndex ⟨0⟩ count.toNat) = ⟨0⟩ := by
    rw [clearDataWordsLoopIndex_zero_ofNat, u256_ofNat_toNat count]
    exact ugt_zero (a := count) (b := count) (Nat.le_refl _)
  simpa [count] using
    stringStoreLiteX_clearCurrentDeleteLongValidWithLoopSchedule
      (g := g) (len := len) (fuel := count.toNat)
      hreach hflag hvalid hlen hgt31 hcontinue hdone

/-! ## `currentLength()` runtime equivalence -/

theorem stringStoreLiteCurrentLengthLongMalformedBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨115⟩
      [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := currentLengthSelector_size hsel
  have hd := stringStoreLiteDispatch_currentLength (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_currentLength (I := I) hsz
  have hload :
      Stele.EVM.storageLoad
        (initState σ (Sat256.ofUInt256 g) A I)
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simp [Stele.EVM.storageLoad, initState, State.lookupAccount, Account.lookupStorage,
      currentLengthHeaderWord]
  have hload' :
      Stele.EVM.storageLoad
        { (default : EVM.State) with
          accountMap := σ
          executionEnv := I
          substate := A
          machineState.gasAvailable := .ofUInt256 g
        }
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simpa [initState] using hload
  have hlen :
      stringLength? stringStoreLiteConfig
        (initState σ (Sat256.ofUInt256 g) A I) { base := "current" } =
          .revert := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader, stringStoreLiteLayout,
      initState, hload', hflag, hbad]
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        currentLengthGetter.body .reverted := by
    exact currentLengthBodyRevertsOfLength
      (by simp only [initState]; exact hwv) hlen
  exact (stringStoreLiteX_currentLengthLongMalformed
      (g := Sat256.ofUInt256 g) hreach hflag hbad)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteCurrentLengthShortMalformedBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨115⟩
      [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := currentLengthSelector_size hsel
  have hd := stringStoreLiteDispatch_currentLength (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_currentLength (I := I) hsz
  have hload :
      Stele.EVM.storageLoad
        (initState σ (Sat256.ofUInt256 g) A I)
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simp [Stele.EVM.storageLoad, initState, State.lookupAccount, Account.lookupStorage,
      currentLengthHeaderWord]
  have hload' :
      Stele.EVM.storageLoad
        { (default : EVM.State) with
          accountMap := σ
          executionEnv := I
          substate := A
          machineState.gasAvailable := .ofUInt256 g
        }
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simpa [initState] using hload
  have hbad0 :
      UInt256.sub ⟨0⟩
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩ := by
    simpa [hflag] using hbad
  have hlen :
      stringLength? stringStoreLiteConfig
        (initState σ (Sat256.ofUInt256 g) A I) { base := "current" } =
          .revert := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader, stringStoreLiteLayout,
      initState, hload', hflag, hbad0]
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        currentLengthGetter.body .reverted := by
    exact currentLengthBodyRevertsOfLength
      (by simp only [initState]; exact hwv) hlen
  exact (stringStoreLiteX_currentLengthShortMalformed
      (g := Sat256.ofUInt256 g) hreach hflag hbad)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteCurrentLengthLongValidBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨115⟩
      [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := currentLengthSelector_size hsel
  have hd := stringStoreLiteDispatch_currentLength (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_currentLength (I := I) hsz
  have hload :
      Stele.EVM.storageLoad
        (initState σ (Sat256.ofUInt256 g) A I)
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simp [Stele.EVM.storageLoad, initState, State.lookupAccount, Account.lookupStorage,
      currentLengthHeaderWord]
  have hload' :
      Stele.EVM.storageLoad
        { (default : EVM.State) with
          accountMap := σ
          executionEnv := I
          substate := A
          machineState.gasAvailable := .ofUInt256 g
        }
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simpa [initState] using hload
  have hlen :
      stringLength? stringStoreLiteConfig
        (initState σ (Sat256.ofUInt256 g) A I) { base := "current" } =
          .ok (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩).toNat := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader, stringStoreLiteLayout,
      initState, hload', hflag, hvalid]
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        currentLengthGetter.body
        (.returned { contract := stringStoreLiteContract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩).toNat))])) := by
    exact currentLengthBodyReturnsOfLength
      (by simp only [initState]; exact hwv) hlen
  exact (stringStoreLiteX_currentLengthLongValid
      (g := Sat256.ofUInt256 g) hreach hflag hvalid)
    |>.reEquivExecution hcode hd hdec hbody
      (returnEquiv_of_encode
        (uint256ReturnEncoding (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)))

theorem stringStoreLiteCurrentLengthShortValidBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨115⟩
      [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := currentLengthSelector_size hsel
  have hd := stringStoreLiteDispatch_currentLength (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_currentLength (I := I) hsz
  have hload :
      Stele.EVM.storageLoad
        (initState σ (Sat256.ofUInt256 g) A I)
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simp [Stele.EVM.storageLoad, initState, State.lookupAccount, Account.lookupStorage,
      currentLengthHeaderWord]
  have hload' :
      Stele.EVM.storageLoad
        { (default : EVM.State) with
          accountMap := σ
          executionEnv := I
          substate := A
          machineState.gasAvailable := .ofUInt256 g
        }
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simpa [initState] using hload
  have hvalid0 :
      UInt256.sub ⟨0⟩
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hflag] using hvalid
  have hlen :
      stringLength? stringStoreLiteConfig
        (initState σ (Sat256.ofUInt256 g) A I) { base := "current" } =
          .ok (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩).toNat := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader, stringStoreLiteLayout,
      initState, hload', hflag, hvalid0]
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        currentLengthGetter.body
        (.returned { contract := stringStoreLiteContract, locals := ∅ }
          (initState σ (Sat256.ofUInt256 g) A I)
          (some [(.int
            (Int.ofNat
              (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩).toNat))])) := by
    exact currentLengthBodyReturnsOfLength
      (by simp only [initState]; exact hwv) hlen
  exact (stringStoreLiteX_currentLengthShortValid
      (g := Sat256.ofUInt256 g) hreach hflag hvalid)
    |>.reEquivExecution hcode hd hdec hbody
      (returnEquiv_of_encode
        (uint256ReturnEncoding
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)))

theorem stringStoreLiteCurrentLengthBodyCore {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩)
    (hreach : ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨115⟩
      [stringStoreLiteSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  by_cases hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩
  · by_cases hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩
    · exact stringStoreLiteCurrentLengthShortValidBodyCore hcode hsize hwv hsel hreach
        hflag hvalid
    · have hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
          (UInt256.lt
            (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩ :=
        not_ne_iff.mp hvalid
      exact stringStoreLiteCurrentLengthShortMalformedBodyCore hcode hsize hwv hsel hreach
        hflag hbad
  · by_cases hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩
    · exact stringStoreLiteCurrentLengthLongValidBodyCore hcode hsize hwv hsel hreach
        hflag hvalid
    · have hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
          (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩ :=
        not_ne_iff.mp hvalid
      exact stringStoreLiteCurrentLengthLongMalformedBodyCore hcode hsize hwv hsel hreach
        hflag hbad

theorem stringStoreLiteCurrentLengthRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  exact stringStoreLiteCurrentLengthBodyCore hcode hsize hwv hsel
    (stringStoreLiteReachCurrentLength (g := Sat256.ofUInt256 g) hcode hwv
      (currentLengthSelector_size hsel) hsize hsel)

theorem stringStoreLiteClearCurrentLongMalformedRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := clearCurrentSelector_size hsel
  have hd := stringStoreLiteDispatch_clearCurrent (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_clearCurrent (I := I) hsz
  have hreach := stringStoreLiteReachClearCurrent (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz hsize hsel
  have hrev := stringStoreLiteX_clearCurrentLongMalformed hreach hflag hbad
  have hload :
      Stele.EVM.storageLoad
        (initState σ (Sat256.ofUInt256 g) A I)
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simp [Stele.EVM.storageLoad, initState, State.lookupAccount, Account.lookupStorage,
      currentLengthHeaderWord]
  have hload' :
      Stele.EVM.storageLoad
        { (default : EVM.State) with
          accountMap := σ
          executionEnv := I
          substate := A
          machineState.gasAvailable := .ofUInt256 g
        }
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simpa [initState] using hload
  have hlen :
      stringLength? stringStoreLiteConfig
        (initState σ (Sat256.ofUInt256 g) A I) { base := "current" } =
          .revert := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader, stringStoreLiteLayout,
      initState, hload', hflag, hbad]
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        clearCurrentTransition.body .reverted := by
    exact clearCurrentBodyRevertsOfRead
      (by simp only [initState]; exact hwv) hlen
  exact hrev.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteClearCurrentShortMalformedRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := clearCurrentSelector_size hsel
  have hd := stringStoreLiteDispatch_clearCurrent (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_clearCurrent (I := I) hsz
  have hreach := stringStoreLiteReachClearCurrent (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz hsize hsel
  have hrev := stringStoreLiteX_clearCurrentShortMalformed hreach hflag hbad
  have hload :
      Stele.EVM.storageLoad
        (initState σ (Sat256.ofUInt256 g) A I)
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simp [Stele.EVM.storageLoad, initState, State.lookupAccount, Account.lookupStorage,
      currentLengthHeaderWord]
  have hload' :
      Stele.EVM.storageLoad
        { (default : EVM.State) with
          accountMap := σ
          executionEnv := I
          substate := A
          machineState.gasAvailable := .ofUInt256 g
        }
        I.codeOwner ⟨0⟩ = currentLengthHeaderWord σ I := by
    simpa [initState] using hload
  have hbad0 :
      UInt256.sub ⟨0⟩
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩ := by
    simpa [hflag] using hbad
  have hlen :
      stringLength? stringStoreLiteConfig
        (initState σ (Sat256.ofUInt256 g) A I) { base := "current" } =
          .revert := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader, stringStoreLiteLayout,
      initState, hload', hflag, hbad0]
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract
        (initState σ (Sat256.ofUInt256 g) A I) ∅
        clearCurrentTransition.body .reverted := by
    exact clearCurrentBodyRevertsOfRead
      (by simp only [initState]; exact hwv) hlen
  exact hrev.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteClearCurrentShortZeroRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hheader : currentLengthHeaderWord σ I = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let evmStele1 := Stele.EVM.storageStore evmStele0 I.codeOwner ⟨0⟩ ⟨0⟩
  have hsel' : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := clearCurrentSelector_size hsel
  have hd := stringStoreLiteDispatch_clearCurrent (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_clearCurrent (I := I) hsz
  have hreach := stringStoreLiteReachClearCurrent (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz hsize hsel
  have hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩ := by
    rw [hheader]
    decide
  have hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
      (UInt256.lt
        (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩ := by
    rw [hheader]
    decide
  have hzero : UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩ =
      ⟨0⟩ := by
    rw [hheader]
    decide
  have hsplit := stringStoreLiteX_clearCurrentShortZeroValid
    (g := Sat256.ofUInt256 g) hreach hflag hvalid hzero
  have hload :
      Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ = ⟨0⟩ := by
    have hload' :
        Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ =
          currentLengthHeaderWord σ I := by
      simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
        Account.lookupStorage, currentLengthHeaderWord]
    simpa [hheader] using hload'
  have hloadBytes :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ = ⟨0⟩ := by
    simpa [evmStele0, initState] using hload
  have hlen :
      stringLength? stringStoreLiteConfig evmStele0 { base := "current" } = .ok 0 := by
    simp [stringLength?, solidityNatResultToEval, stringStoreLiteConfig, solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesLength?, solidityDecodeBytesLengthHeader_zero, stringStoreLiteLayout,
      hloadBytes]
  have hread :
      evalExpr? stringStoreLiteConfig { contract := stringStoreLiteContract, locals := ∅ }
        evmStele0 (.storage currentRef) = .ok (.bytes ByteArray.empty) := by
    rw [evalExpr?, currentLengthResolve]
    set_option linter.unusedSimpArgs false in
    simp [solidityReadStorage?, stringStoreLiteConfig,
      solidityStorageBackend, solidityStorageLength?, stringStoreLiteGeneratedLayout,
      solidityReadBytesValue?, solidityBytesBaseSlotAndLength?, solidityValueResultToEval,
      stringStoreLiteLayout, hloadBytes, solidityDecodeBytesLengthHeader_zero,
      EvalResult.bind, bind, pure]
  have hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
        evmStele0 currentRef = .ok evmStele1 := by
    simpa [evmStele0, evmStele1, initState] using deleteCurrentShortZero (evm := evmStele0) hload
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact (permSplit_false hpf hsplit).reEquivStaticHalt hcode hd hdec
      (clearCurrentBodyStatic (evm := evmStele0) (by simp [evmStele0, initState]; exact hwv)
        hread hdel (by simp [evmStele0, initState]; exact hpf))
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0 ∅
        clearCurrentTransition.body
        (.returned
          { contract := stringStoreLiteContract,
            locals := (∅ : Store).insert "copy" (.bytes ByteArray.empty) }
          evmStele1 (some [(.int 0)])) := by
    exact clearCurrentBodyReturnsZero (hperm := by assumption) (evm := evmStele0) (evm' := evmStele1)
      (by simp [evmStele0, initState]; exact hwv) hread hdel
  exact (permSplit_true hperm hsplit).reEquivExecutionGen
    (cfg := stringStoreLiteConfig) hcode hd hdec hbody
    (by
      simp [evmStele1, evmStele0, initState, storageStore_accountMap])
    (returnEquiv_of_encode (uint256ReturnEncoding (⟨0⟩ : UInt256)))

theorem stringStoreLiteClearCurrentShortDecodedZeroRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hzero : UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩ =
        ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let evmStele1 := Stele.EVM.storageStore evmStele0 I.codeOwner ⟨0⟩ ⟨0⟩
  have hsel' : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := clearCurrentSelector_size hsel
  have hd := stringStoreLiteDispatch_clearCurrent (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_clearCurrent (I := I) hsz
  have hreach := stringStoreLiteReachClearCurrent (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz hsize hsel
  have hsplit := stringStoreLiteX_clearCurrentShortZeroValid
    (g := Sat256.ofUInt256 g) hreach hflag hvalid hzero
  have hload :
      Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hloadBytes :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simpa [evmStele0, initState] using hload
  have hvalidLen :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (⟨0⟩ : UInt256) ⟨32⟩) ≠ ⟨0⟩ := by
    simpa [hzero] using hvalid
  obtain ⟨copy, hread, hcopySize⟩ :=
    readCurrentShortPackedExists (evm := evmStele0)
      (header := currentLengthHeaderWord σ I) (len := ⟨0⟩)
      hloadBytes hflag hzero.symm hvalidLen
  have hpacked : checkBytesPacked ⟨0⟩ evmStele0 = true :=
    checkBytesPacked_of_storageLoad_land_one_zero hloadBytes hflag
  have hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes copy) }
        evmStele0 currentRef = .ok evmStele1 := by
    simpa [evmStele0, evmStele1, initState] using
      deleteCurrentShortPacked (evm := evmStele0)
        (header := currentLengthHeaderWord σ I) (len := ⟨0⟩) (copy := copy)
        hloadBytes hpacked hflag hzero.symm hvalidLen
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact (permSplit_false hpf hsplit).reEquivStaticHalt hcode hd hdec
      (clearCurrentBodyStatic (evm := evmStele0) (by simp [evmStele0, initState]; exact hwv)
        hread hdel (by simp [evmStele0, initState]; exact hpf))
  have hbodyBytes := clearCurrentBodyReturnsBytes (fork := fork) (hperm := by assumption) (evm := evmStele0) (evm' := evmStele1)
    (copy := copy) (by simp [evmStele0, initState]; exact hwv) hread hdel
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0 ∅
        clearCurrentTransition.body
        (.returned
          { contract := stringStoreLiteContract,
            locals := (∅ : Store).insert "copy" (.bytes copy) }
          evmStele1 (some [(.int 0)])) := by
    simpa [hcopySize] using hbodyBytes
  exact (permSplit_true hperm hsplit).reEquivExecutionGen
    (cfg := stringStoreLiteConfig) hcode hd hdec hbody
    (by
      simp [evmStele1, evmStele0, initState, storageStore_accountMap])
    (returnEquiv_of_encode (uint256ReturnEncoding (⟨0⟩ : UInt256)))

theorem stringStoreLiteClearCurrentShortNonzeroRuntime {σ A I}
    {g : UInt256} {len : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hlen : len =
      UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt len ⟨32⟩) ≠ ⟨0⟩)
    (hnonzero : len ≠ ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let evmStele1 := Stele.EVM.storageStore evmStele0 I.codeOwner ⟨0⟩ ⟨0⟩
  have hsel' : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := clearCurrentSelector_size hsel
  have hd := stringStoreLiteDispatch_clearCurrent (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_clearCurrent (I := I) hsz
  have hreach := stringStoreLiteReachClearCurrent (fork := fork)
    (σ := σ) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz hsize hsel
  have hsplit := stringStoreLiteX_clearCurrentShortValid
    (g := Sat256.ofUInt256 g) hreach hflag hlen hvalid hnonzero
  have hload :
      Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hloadBytes :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simpa [evmStele0, initState] using hload
  obtain ⟨copy, hread, hcopySize⟩ :=
    readCurrentShortPackedExists (evm := evmStele0)
      (header := currentLengthHeaderWord σ I) (len := len)
      hloadBytes hflag hlen hvalid
  have hpacked : checkBytesPacked ⟨0⟩ evmStele0 = true :=
    checkBytesPacked_of_storageLoad_land_one_zero hloadBytes hflag
  have hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes copy) }
        evmStele0 currentRef = .ok evmStele1 := by
    simpa [evmStele0, evmStele1, initState] using
      deleteCurrentShortPacked (evm := evmStele0)
        (header := currentLengthHeaderWord σ I) (len := len) (copy := copy)
        hloadBytes hpacked hflag hlen hvalid
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact (permSplit_false hpf hsplit).reEquivStaticHalt hcode hd hdec
      (clearCurrentBodyStatic (evm := evmStele0) (by simp [evmStele0, initState]; exact hwv)
        hread hdel (by simp [evmStele0, initState]; exact hpf))
  have hbodyBytes := clearCurrentBodyReturnsBytes (fork := fork) (hperm := by assumption) (evm := evmStele0) (evm' := evmStele1)
    (copy := copy) (by simp [evmStele0, initState]; exact hwv) hread hdel
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0 ∅
        clearCurrentTransition.body
        (.returned
          { contract := stringStoreLiteContract,
            locals := (∅ : Store).insert "copy" (.bytes copy) }
          evmStele1 (some [(.int len.toNat)])) := by
    simpa [hcopySize] using hbodyBytes
  exact (permSplit_true hperm hsplit).reEquivExecutionGen
    (cfg := stringStoreLiteConfig) hcode hd hdec hbody
    (by
      simp [evmStele1, evmStele0, initState, storageStore_accountMap])
    (returnEquiv_of_encode (uint256ReturnEncoding len))

theorem stringStoreLiteSetShortEmptyRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenZero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩)
    (hheader : currentLengthHeaderWord σ I = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let evmStele1 := Stele.EVM.storageStore evmStele0 I.codeOwner ⟨0⟩ ⟨0⟩
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hlenZeroAbi :
      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩ := by
    rw [← calldataLengthWord_eq_abi I.calldata hoffMax]
    exact hlenZero
  have hdec := decodeCalldata_set_empty (I := I) hsz36 hhi hsizeSign hoffMax hlenWord hlenZeroAbi
  have hsplit := stringStoreLiteX_setShortEmptyValid (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hsize hwv hsel hsz36 hhi hoffMax hlenWord
    hsizeSign hlenZero hheader
  have hload :
      Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ = ⟨0⟩ := by
    have hload' :
        Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ =
          currentLengthHeaderWord σ I := by
      simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
        Account.lookupStorage, currentLengthHeaderWord]
    simpa [hheader] using hload'
  have hloadBytes :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ = ⟨0⟩ := by
    simpa [evmStele0, initState] using hload
  have hwrite :
      stringWrite? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes ByteArray.empty) = .ok evmStele1 := by
    simpa [evmStele0, evmStele1, initState] using
      writeCurrentEmptyFromZero (evm := evmStele0) hloadBytes
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
  exact setRuntimeOfWriteAccountMapEq (hperm := by assumption) hcode hwv (permSplit_true hperm hsplit) hd hdec hwrite
    (by
      simp [evmStele1, evmStele0, initState, storageStore_accountMap])
    (returnEquiv_of_encode (uint256ReturnEncoding (⟨0⟩ : UInt256)))

theorem stringStoreLiteSetEmptyShortValidRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenZero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠
        ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let evmStele1 := Stele.EVM.storageStore evmStele0 I.codeOwner ⟨0⟩ ⟨0⟩
  let len : UInt256 :=
    UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hlenZeroAbi :
      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩ := by
    rw [← calldataLengthWord_eq_abi I.calldata hoffMax]
    exact hlenZero
  have hdec := decodeCalldata_set_empty (I := I) hsz36 hhi hsizeSign hoffMax hlenWord hlenZeroAbi
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_zero I.calldata hlenZero
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero I.calldata hsize hoffMax hlenWord hlenZero
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [payloadStart, hlenZero] using rd175₀
  obtain ⟨_, _, rd1350⟩ := stringStoreLiteX_setEmptyReachStorageWrite
    (payloadStart := payloadStart) rd175
  have hsplit := permSplit_bind (stringStoreLiteX_setEmptyWriteShortValid
      (payloadStart := payloadStart) (len := len) rd1350 hflag rfl
      (by simpa [len] using hvalid))
    fun _ h => stringStoreLiteX_setEmptyReturnFromWrite (payloadStart := payloadStart) h
  have hload :
      Stele.EVM.storageLoad evmStele0 I.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hloadBytes :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simpa [evmStele0, initState] using hload
  have hpacked : checkBytesPacked ⟨0⟩ evmStele0 = true :=
    checkBytesPacked_of_storageLoad_land_one_zero hloadBytes hflag
  have hshortEmpty : solidityShortBytesWord ByteArray.empty = ⟨0⟩ := by
    rw [solidityShortBytesWord, empty_readWithPadding_word_zero]
    rfl
  have hwrite :
      stringWrite? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes ByteArray.empty) = .ok evmStele1 := by
    have hwrite₀ := writeCurrentShortPacked (evm := evmStele0)
      (header := currentLengthHeaderWord σ I) (len := len) (value := ByteArray.empty)
      (by decide) hloadBytes hpacked hflag rfl (by simpa [len] using hvalid)
    simpa [evmStele1, hshortEmpty] using! hwrite₀
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
  exact setRuntimeOfWriteAccountMapEq (hperm := by assumption) hcode hwv (permSplit_true hperm hsplit) hd hdec hwrite
    (by
      simp [evmStele1, evmStele0, initState, storageStore_accountMap])
    (returnEquiv_of_encode (uint256ReturnEncoding (⟨0⟩ : UInt256)))

theorem stringStoreLiteSetEmptyLongMalformedRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenZero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hlenZeroAbi :
      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩ := by
    rw [← calldataLengthWord_eq_abi I.calldata hoffMax]
    exact hlenZero
  have hdec := decodeCalldata_set_empty (I := I) hsz36 hhi hsizeSign hoffMax hlenWord hlenZeroAbi
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_zero I.calldata hlenZero
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero I.calldata hsize hoffMax hlenWord hlenZero
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [payloadStart, hlenZero] using rd175₀
  obtain ⟨_, _, rd1350⟩ := stringStoreLiteX_setEmptyReachStorageWrite
    (payloadStart := payloadStart) rd175
  have hrev := stringStoreLiteX_setEmptyWriteLongMalformed
    (payloadStart := payloadStart) rd1350 hflag hbad
  have hload :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hwrite :
      stringWrite? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes ByteArray.empty) = .revert :=
    writeCurrentMalformedLong (evm := evmStele0) (header := currentLengthHeaderWord σ I)
      (value := ByteArray.empty) hload hflag hbad
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0
        ((∅ : Store).insert "value" (.bytes ByteArray.empty)) setTransition.body .reverted :=
    setBodyRevertsOfWrite (evm := evmStele0) (value := ByteArray.empty)
      (by simp [evmStele0, initState]; exact hwv) hwrite
  exact hrev.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteSetEmptyShortMalformedRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenZero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) =
        ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hlenZeroAbi :
      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩ := by
    rw [← calldataLengthWord_eq_abi I.calldata hoffMax]
    exact hlenZero
  have hdec := decodeCalldata_set_empty (I := I) hsz36 hhi hsizeSign hoffMax hlenWord hlenZeroAbi
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_zero I.calldata hlenZero
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero I.calldata hsize hoffMax hlenWord hlenZero
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [⟨0⟩, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [payloadStart, hlenZero] using rd175₀
  obtain ⟨_, _, rd1350⟩ := stringStoreLiteX_setEmptyReachStorageWrite
    (payloadStart := payloadStart) rd175
  have hrev := stringStoreLiteX_setEmptyWriteShortMalformed
    (payloadStart := payloadStart) rd1350 hflag hbad
  have hload :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hwrite :
      stringWrite? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes ByteArray.empty) = .revert :=
    writeCurrentMalformedShort (evm := evmStele0) (header := currentLengthHeaderWord σ I)
      (value := ByteArray.empty) hload hflag hbad
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0
        ((∅ : Store).insert "value" (.bytes ByteArray.empty)) setTransition.body .reverted :=
    setBodyRevertsOfWrite (evm := evmStele0) (value := ByteArray.empty)
      (by simp [evmStele0, initState]; exact hwv) hwrite
  exact hrev.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteSetShortNonemptyLongMalformedRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat))
    (hnewShort :
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32)
    (hnonzero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) ≠ ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let len : UInt256 :=
    uInt256OfByteArray
      (I.calldata.readBytes
        ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_some (I := I)
    hsz36 hhi hsizeSign hoffMax hlenWord hlenMax hpayload
  have hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) := by
    simpa [len] using calldataLengthWord_eq_abi I.calldata hoffMax
  have hshort : len.toNat < 32 := by
    rw [hlenAbi]
    exact hnewShort
  have hlenMaxLen : len.toNat ≤ ABI.solcMaxU64 := by
    rw [hlenAbi]
    exact Nat.le_of_not_gt hlenMax
  have hnz : len.toNat ≠ 0 := by
    intro hz
    apply hnonzero
    apply u256_inj
    simpa [len] using hz
  have hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size := by
    dsimp [payloadStart]
    rw [hlenAbi, calldataPayloadStart_toNat I.calldata hoffMax]
    have hle := calldataPayloadStartLen_le_of_payload I.calldata hlenWord hpayload
    omega
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_of_abi I.calldata hoffMax hlenMax
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero_of_payload I.calldata hsize hoffMax hlenWord hlenMax hpayload
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [len, payloadStart] using rd175₀
  obtain ⟨_, _, rd1350⟩ :=
    stringStoreLiteX_setReachStorageWriteMem (payloadStart := payloadStart) (len := len) rd175
  have hrev := stringStoreLiteX_setShortNonemptyWriteLongMalformed
    (payloadStart := payloadStart) (len := len) hnz hlenMaxLen hsrc rd1350 hflag hbad
  have hload :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hwrite :
      stringWrite? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes (setDecodedValueBytes I)) = .revert :=
    writeCurrentMalformedLong (evm := evmStele0) (header := currentLengthHeaderWord σ I)
      (value := setDecodedValueBytes I) hload hflag hbad
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0
        ((∅ : Store).insert "value" (.bytes (setDecodedValueBytes I))) setTransition.body
        .reverted :=
    setBodyRevertsOfWrite (evm := evmStele0) (value := setDecodedValueBytes I)
      (by simp [evmStele0, initState]; exact hwv) hwrite
  exact hrev.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteSetShortNonemptyShortMalformedRuntime
    {σ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat))
    (hnewShort :
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32)
    (hnonzero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) ≠ ⟨0⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
          ⟨32⟩) = ⟨0⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  let evmStele0 := initState σ (Sat256.ofUInt256 g) A I
  let len : UInt256 :=
    uInt256OfByteArray
      (I.calldata.readBytes
        ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_some (I := I)
    hsz36 hhi hsizeSign hoffMax hlenWord hlenMax hpayload
  have hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) := by
    simpa [len] using calldataLengthWord_eq_abi I.calldata hoffMax
  have hshort : len.toNat < 32 := by
    rw [hlenAbi]
    exact hnewShort
  have hlenMaxLen : len.toNat ≤ ABI.solcMaxU64 := by
    rw [hlenAbi]
    exact Nat.le_of_not_gt hlenMax
  have hnz : len.toNat ≠ 0 := by
    intro hz
    apply hnonzero
    apply u256_inj
    simpa [len] using hz
  have hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size := by
    dsimp [payloadStart]
    rw [hlenAbi, calldataPayloadStart_toNat I.calldata hoffMax]
    have hle := calldataPayloadStartLen_le_of_payload I.calldata hlenWord hpayload
    omega
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_of_abi I.calldata hoffMax hlenMax
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero_of_payload I.calldata hsize hoffMax hlenWord hlenMax hpayload
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    hstart hlenMaxWord hpayloadWord
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [len, payloadStart] using rd175₀
  obtain ⟨_, _, rd1350⟩ :=
    stringStoreLiteX_setReachStorageWriteMem (payloadStart := payloadStart) (len := len) rd175
  have hrev := stringStoreLiteX_setShortNonemptyWriteShortMalformed
    (payloadStart := payloadStart) (len := len) hnz hlenMaxLen hsrc rd1350 hflag hbad
  have hload :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
  have hwrite :
      stringWrite? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes (setDecodedValueBytes I)) = .revert :=
    writeCurrentMalformedShort (evm := evmStele0) (header := currentLengthHeaderWord σ I)
      (value := setDecodedValueBytes I) hload hflag hbad
  have hbody :
      ExecTransitionBody fork stringStoreLiteConfig stringStoreLiteContract evmStele0
        ((∅ : Store).insert "value" (.bytes (setDecodedValueBytes I))) setTransition.body
        .reverted :=
    setBodyRevertsOfWrite (evm := evmStele0) (value := setDecodedValueBytes I)
      (by simp [evmStele0, initState]; exact hwv) hwrite
  exact hrev.reEquivExecutionRevert hcode hd hdec hbody

theorem stringStoreLiteSetHeadShortRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_none_headShort (I := I) hsz hshort
  have hrev := stringStoreLiteX_setDecoderHeadShort (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel hshort
  exact hrev.reEquivElim hcode fun _ _ hrun => by
    exact reEquiv_decodingFailed hd hdec hrun

theorem stringStoreLiteSetHeadHugeRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz : 4 ≤ I.calldata.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_none_huge (I := I) hbig
  have hrev := stringStoreLiteX_setDecoderHeadHuge (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel hbig
  exact hrev.reEquivElim hcode fun _ _ hrun => by
    exact reEquiv_decodingFailed hd hdec hrun

theorem stringStoreLiteSetOffsetHugeRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoff : ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_none_offsetHuge (I := I) hsz36 hoff
  have hrev := stringStoreLiteX_setDecoderOffsetHuge (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoff
  exact hrev.reEquivElim hcode fun _ _ hrun => by
    exact reEquiv_decodingFailed hd hdec hrun

theorem stringStoreLiteSetLengthShortRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hshort : I.calldata.size < 4 + (calldataWord I.calldata 4).toNat + 32) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_none_lengthShort (I := I) hsz36 hhi hshort
  have hrev := stringStoreLiteX_setDecoderLengthShort (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax hshort
  exact hrev.reEquivElim hcode fun _ _ hrun => by
    exact reEquiv_decodingFailed hd hdec hrun

theorem stringStoreLiteSetLengthHugeRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenHuge :
      ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_none_lengthHuge (I := I)
    hsz36 hhi hoffMax hlenWord hlenHuge
  have hrev := stringStoreLiteX_setDecoderLengthHuge (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    (calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign)
    (calldataLengthMaxWord_one_of_abi I.calldata hoffMax hlenHuge)
  exact hrev.reEquivElim hcode fun _ _ hrun => by
    exact reEquiv_decodingFailed hd hdec hrun

theorem stringStoreLiteSetPayloadShortRuntime {σ A I}
    {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size) (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayloadList :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length ≠
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat))
    (hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨1⟩) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
      σ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_none_payloadShort (I := I)
    hsz36 hhi hoffMax hlenWord hlenMax hpayloadList
  have hrev := stringStoreLiteX_setDecoderPayloadShort (fork := fork)
    (σ := σ) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) hcode hwv hsz36 hhi hsize hsel hoffMax
    (calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign)
    (calldataLengthMaxWord_of_abi I.calldata hoffMax hlenMax)
    hpayloadWord
  exact hrev.reEquivElim hcode fun _ _ hrun => by
    exact reEquiv_decodingFailed hd hdec hrun

end StringStoreLite
