import Examples.TinyImmutable.Common
import Examples.TinyImmutable.CreationBlocks
import Reasoning.SteleBody
import Stele.Refine

variable {fork : Ethereum.Fork}

/-!
# TinyImmutable constructor correctness

The constructor has two source paths for `scale`: one assigns `_scale`, and the other leaves the
immutable at its zero value. The constructor returns a runtime whose bytes depend on the final
`owner` and `scale`; `typedConstructorRefinement` checks that the EVM-returned runtime is
`immutableLayout.deployed` of the Stele constructor's final immutables, and that those are well typed.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open TinyImmutable.Immutables
open Reasoning.Immutables (wordsOf wordsOf_of_get)

namespace TinyImmutable

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def tinyCtorTail (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) : ByteArray :=
  (EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
    ((EVM.Word.toBytesBE scale).toByteArray ++
      (EVM.Word.toBytesBE useScale.toUInt256).toByteArray)

def tinyCtorCode (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) : ByteArray :=
  tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale

def tinyCtorArgLocals (owner : AccountAddress) (scaleInt : Int) (useScale : Bool) : Store :=
  Std.HashMap.ofList
    (List.zip (contract.ctor.params.map Param.name)
      [.address owner, .int scaleInt, .bool useScale])

/-- The constructor's final immutables: `owner` always set, `scale` only on the `useScale` path. -/
def tinyCtorFinalImms (owner : AccountAddress) (scaleInt : Int) (useScale : Bool) : Store :=
  let withOwner := (initialImmutables contract).insert "owner" (.address owner)
  if useScale then withOwner.insert "scale" (.int scaleInt) else withOwner

theorem tinyCtorDeployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    config.selfDeployment tinyImmutableCreationBytecode args = some deployedInitcode →
    ∃ owner : AccountAddress, ∃ scaleInt : Int, ∃ useScale : Bool,
      args = [.address owner, .int scaleInt, .bool useScale] ∧
      0 ≤ scaleInt ∧ scaleInt < Int.ofNat (EVM.twoPow 256) ∧
      deployedInitcode =
        tinyImmutableCreationBytecode ++ tinyCtorTail owner (EVM.word scaleInt.toNat) useScale := by
  intro h
  cases args with
  | nil =>
      simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, uint256Int, boolTy,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
  | cons arg rest =>
      cases rest with
      | nil =>
          cases arg <;>
            simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
              encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, uint256Int,
              boolTy, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
      | cons arg2 rest2 =>
          cases rest2 with
          | nil =>
              cases arg <;>
                simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
                  encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256,
                  uint256Int, boolTy, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
                  encodeABIWord?] at h
          | cons arg3 rest3 =>
              cases rest3 with
              | cons _ _ =>
                  cases arg <;>
                    simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
                      encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256,
                      uint256Int, boolTy, staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
                      encodeABIWord?] at h
              | nil =>
                  cases arg with
                  | address owner =>
                      cases arg2 with
                      | int scaleInt =>
                          cases arg3 with
                          | bool useScale =>
                              by_cases hbounds :
                                  0 ≤ scaleInt ∧ scaleInt < Int.ofNat (EVM.twoPow 256)
                              · simp [config, genSolidityConstructorDeployment, contract,
                                  constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
                                  abiTupleHeadSize?, addr, uint256, uint256Int, boolTy,
                                  staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
                                  encodeABIWord?, hbounds] at h
                                split at h
                                · simp at h
                                  refine ⟨owner, scaleInt, useScale, rfl, hbounds.1,
                                    hbounds.2, ?_⟩
                                  simpa [tinyCtorTail] using h.symm
                                · rename_i hnot
                                  exact False.elim (hnot hbounds.2)
                              · simp [config, genSolidityConstructorDeployment, contract,
                                  constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
                                  abiTupleHeadSize?, addr, uint256, uint256Int, boolTy,
                                  staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
                                  encodeABIWord?] at h
                                split at h
                                · rename_i hb
                                  exact False.elim (hbounds hb)
                                · simp at h
                          | _ =>
                              simp [config, genSolidityConstructorDeployment, contract,
                                constructorDecl, encodeABIValues?, encodeABIValuesFrom?,
                                abiTupleHeadSize?, addr, uint256, uint256Int, boolTy,
                                staticABIEncodedSize?, isDynamicABIType, encodeABIValue?,
                                encodeABIWord?] at h
                      | _ =>
                          simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
                            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr,
                            uint256, uint256Int, boolTy, staticABIEncodedSize?, isDynamicABIType,
                            encodeABIValue?, encodeABIWord?] at h
                  | _ =>
                      simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
                        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256,
                        uint256Int, boolTy, staticABIEncodedSize?, isDynamicABIType,
                        encodeABIValue?, encodeABIWord?] at h


theorem tinyCtorTail_size (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyCtorTail owner scale useScale).size = 96 := by
  unfold tinyCtorTail
  rw [ByteArray.size_append, ByteArray.size_append, word_toBytesBE_toByteArray_size,
    word_toBytesBE_toByteArray_size, word_toBytesBE_toByteArray_size]

theorem tinyCtorCode_size (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyCtorCode owner scale useScale).size = 730 := by
  rw [tinyCtorCode, ByteArray.size_append, tinyImmutableCreationBytecode_size,
    tinyCtorTail_size]

theorem tinyCtorCode_tail_window (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyCtorCode owner scale useScale).extract 634 (634 + 96) =
      tinyCtorTail owner scale useScale := by
  unfold tinyCtorCode
  exact extract_append_right' tinyImmutableCreationBytecode (tinyCtorTail owner scale useScale)
    634 (634 + 96) tinyImmutableCreationBytecode_size.symm
    (by rw [tinyImmutableCreationBytecode_size, tinyCtorTail_size])

theorem tinyCtorCreation_runtime_window :
    tinyImmutableCreationBytecode.extract 202 (202 + 432) = tinyImmutableBytecode := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract, Array.toList_extract]
  decide +kernel

theorem tinyCtorCode_runtime_window (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorCode owner scale useScale).extract 202 (202 + 432) = tinyImmutableBytecode := by
  unfold tinyCtorCode
  rw [extract_append_left tinyImmutableCreationBytecode (tinyCtorTail owner scale useScale)
    202 (202 + 432) (by rw [tinyImmutableCreationBytecode_size])]
  exact tinyCtorCreation_runtime_window

def tinyCtorFreePtrMem : ByteArray :=
  writeWord ByteArray.empty 64 (⟨192⟩ : UInt256)

def tinyCtorAbiMem (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) : ByteArray :=
  tinyCtorFreePtrMem ++ ByteArray.zeroes 96 ++
    tinyCtorTail owner scale useScale

def tinyCtorAbiFreeMem (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) : ByteArray :=
  writeWord (tinyCtorAbiMem owner scale useScale) 64 (⟨288⟩ : UInt256)

theorem tinyCtorFreePtrMem_size : tinyCtorFreePtrMem.size = 96 := by
  unfold tinyCtorFreePtrMem
  rw [writeWord_size]
  · rfl
  · exact lt_usize _ (by norm_num)

theorem tinyCtorAbiMem_size (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyCtorAbiMem owner scale useScale).size = 288 := by
  unfold tinyCtorAbiMem
  rw [ByteArray.size_append, ByteArray.size_append, tinyCtorFreePtrMem_size,
    ByteArray_zeroes_size, tinyCtorTail_size]

theorem tinyCtorAbiFreeMem_size (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyCtorAbiFreeMem owner scale useScale).size = 288 := by
  unfold tinyCtorAbiFreeMem
  rw [writeWord_size]
  · rw [tinyCtorAbiMem_size]
    rfl
  · rw [tinyCtorAbiMem_size]
    exact lt_usize _ (by norm_num)

theorem tinyCtorFreePtrMem_mload64 :
    memLoad (UInt256.ofNat 64) tinyCtorFreePtrMem = UInt256.ofNat 192 := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorFreePtrMem_size]
    decide
  · change tinyCtorFreePtrMem.readWithPadding 64 32 =
      UInt256.toByteArray (⟨192⟩ : UInt256)
    unfold tinyCtorFreePtrMem
    exact writeWord_read_back ByteArray.empty 64 (⟨192⟩ : UInt256)
      (by exact lt_usize _ (by norm_num))

theorem tinyCtorArg_codecopy_mem (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorCode owner scale useScale).write 634 tinyCtorFreePtrMem 192 96 =
      tinyCtorAbiMem owner scale useScale := by
  unfold tinyCtorAbiMem
  rw [write_from_gap_eq']
  · rw [tinyCtorFreePtrMem_size]
    rw [show 192 - 96 = 96 by norm_num]
    rw [tinyCtorCode_tail_window]
  · norm_num
  · rw [tinyCtorCode_size]
  · rw [tinyCtorFreePtrMem_size]
    norm_num
  · rw [tinyCtorFreePtrMem_size]
    exact lt_usize _ (by norm_num)

theorem tinyCtorAbiMem_read192 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiMem owner scale useScale).readWithPadding 192 32 =
      UInt256.toByteArray (EVM.word (↑owner : Nat)) := by
  rw [readWithPadding_eq_extract' _ 192 32 (by norm_num) (by norm_num)
    (by rw [tinyCtorAbiMem_size]; norm_num)]
  unfold tinyCtorAbiMem tinyCtorTail
  rw [extract_append_right_window (tinyCtorFreePtrMem ++ ByteArray.zeroes 96)
    ((EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
      ((EVM.Word.toBytesBE scale).toByteArray ++
        (EVM.Word.toBytesBE useScale.toUInt256).toByteArray)) 192 (192 + 32) (by
      rw [ByteArray.size_append, tinyCtorFreePtrMem_size, ByteArray_zeroes_size])]
  rw [show 192 - (tinyCtorFreePtrMem ++ ByteArray.zeroes 96).size = 0 by
    rw [ByteArray.size_append, tinyCtorFreePtrMem_size, ByteArray_zeroes_size]]
  rw [show 192 + 32 - (tinyCtorFreePtrMem ++ ByteArray.zeroes 96).size =
      32 by
    rw [ByteArray.size_append, tinyCtorFreePtrMem_size, ByteArray_zeroes_size]]
  rw [extract_append_left (EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray
    ((EVM.Word.toBytesBE scale).toByteArray ++
      (EVM.Word.toBytesBE useScale.toUInt256).toByteArray) 0 32
    (by rw [word_toBytesBE_toByteArray_size])]
  rw [show 32 = (EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray.size by
    rw [word_toBytesBE_toByteArray_size]]
  rw [byteArray_extract_self, word_toBytesBE_toByteArray_eq_toByteArray]

theorem tinyCtorAbiMem_read224 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiMem owner scale useScale).readWithPadding 224 32 =
      UInt256.toByteArray scale := by
  rw [readWithPadding_eq_extract' _ 224 32 (by norm_num) (by norm_num)
    (by rw [tinyCtorAbiMem_size]; norm_num)]
  unfold tinyCtorAbiMem tinyCtorTail
  set preBuf := tinyCtorFreePtrMem ++ ByteArray.zeroes 96
  have hpreBuf : preBuf.size = 192 := by
    unfold preBuf
    rw [ByteArray.size_append, tinyCtorFreePtrMem_size, ByteArray_zeroes_size]
  rw [extract_append_right_window preBuf
    ((EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
      ((EVM.Word.toBytesBE scale).toByteArray ++
        (EVM.Word.toBytesBE useScale.toUInt256).toByteArray)) 224 (224 + 32)
    (by rw [hpreBuf]; norm_num), hpreBuf]
  norm_num
  rw [extract_append_right_window (EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray
    ((EVM.Word.toBytesBE scale).toByteArray ++
      (EVM.Word.toBytesBE useScale.toUInt256).toByteArray) 32 64
    (by rw [word_toBytesBE_toByteArray_size])]
  rw [show 32 - (EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray.size = 0 by
    rw [word_toBytesBE_toByteArray_size]]
  rw [show 64 - (EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray.size = 32 by
    rw [word_toBytesBE_toByteArray_size]]
  rw [extract_append_left (EVM.Word.toBytesBE scale).toByteArray
    (EVM.Word.toBytesBE useScale.toUInt256).toByteArray 0 32
    (by rw [word_toBytesBE_toByteArray_size])]
  rw [show 32 = (EVM.Word.toBytesBE scale).toByteArray.size by
    rw [word_toBytesBE_toByteArray_size]]
  rw [byteArray_extract_self, word_toBytesBE_toByteArray_eq_toByteArray]

theorem tinyCtorAbiMem_read256 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiMem owner scale useScale).readWithPadding 256 32 =
      UInt256.toByteArray useScale.toUInt256 := by
  rw [readWithPadding_eq_extract' _ 256 32 (by norm_num) (by norm_num)
    (by rw [tinyCtorAbiMem_size])]
  unfold tinyCtorAbiMem tinyCtorTail
  set preBuf := tinyCtorFreePtrMem ++ ByteArray.zeroes 96
  have hpreBuf : preBuf.size = 192 := by
    unfold preBuf
    rw [ByteArray.size_append, tinyCtorFreePtrMem_size, ByteArray_zeroes_size]
  rw [extract_append_right_window preBuf
    ((EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
      ((EVM.Word.toBytesBE scale).toByteArray ++
        (EVM.Word.toBytesBE useScale.toUInt256).toByteArray)) 256 (256 + 32)
    (by rw [hpreBuf]; norm_num), hpreBuf]
  norm_num
  rw [← ByteArray.append_assoc]
  rw [extract_append_right_window
    ((EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
      (EVM.Word.toBytesBE scale).toByteArray)
    (EVM.Word.toBytesBE useScale.toUInt256).toByteArray 64 96
    (by rw [ByteArray.size_append, word_toBytesBE_toByteArray_size,
      word_toBytesBE_toByteArray_size])]
  rw [show 64 - ((EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
        (EVM.Word.toBytesBE scale).toByteArray).size = 0 by
    rw [ByteArray.size_append, word_toBytesBE_toByteArray_size,
      word_toBytesBE_toByteArray_size]]
  rw [show 96 - ((EVM.Word.toBytesBE (EVM.word (↑owner : Nat))).toByteArray ++
        (EVM.Word.toBytesBE scale).toByteArray).size = 32 by
    rw [ByteArray.size_append, word_toBytesBE_toByteArray_size,
      word_toBytesBE_toByteArray_size]]
  rw [show 32 = (EVM.Word.toBytesBE useScale.toUInt256).toByteArray.size by
    rw [word_toBytesBE_toByteArray_size]]
  rw [byteArray_extract_self, word_toBytesBE_toByteArray_eq_toByteArray]

theorem tinyCtorAbiFreeMem_read192 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiFreeMem owner scale useScale).readWithPadding 192 32 =
      UInt256.toByteArray (EVM.word (↑owner : Nat)) := by
  unfold tinyCtorAbiFreeMem
  rw [writeWord_read_preserved]
  · exact tinyCtorAbiMem_read192 owner scale useScale
  · rw [tinyCtorAbiMem_size]
    exact lt_usize _ (by norm_num)
  · right
    constructor
    · norm_num
    · rw [tinyCtorAbiMem_size]
      norm_num

theorem tinyCtorAbiFreeMem_read224 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiFreeMem owner scale useScale).readWithPadding 224 32 =
      UInt256.toByteArray scale := by
  unfold tinyCtorAbiFreeMem
  rw [writeWord_read_preserved]
  · exact tinyCtorAbiMem_read224 owner scale useScale
  · rw [tinyCtorAbiMem_size]
    exact lt_usize _ (by norm_num)
  · right
    constructor
    · norm_num
    · rw [tinyCtorAbiMem_size]
      norm_num

theorem tinyCtorAbiFreeMem_read256 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiFreeMem owner scale useScale).readWithPadding 256 32 =
      UInt256.toByteArray useScale.toUInt256 := by
  unfold tinyCtorAbiFreeMem
  rw [writeWord_read_preserved]
  · exact tinyCtorAbiMem_read256 owner scale useScale
  · rw [tinyCtorAbiMem_size]
    exact lt_usize _ (by norm_num)
  · right
    constructor
    · norm_num
    · rw [tinyCtorAbiMem_size]

theorem tinyCtorAbiFreeMem_mload192 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    memLoad (UInt256.ofNat 192) (tinyCtorAbiFreeMem owner scale useScale) = EVM.word (↑owner : Nat) := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorAbiFreeMem_size]
    decide
  · simpa [show (UInt256.ofNat 192).toNat = 192 from by decide] using
      tinyCtorAbiFreeMem_read192 owner scale useScale

theorem tinyCtorAbiFreeMem_mload224 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    memLoad (UInt256.ofNat 224) (tinyCtorAbiFreeMem owner scale useScale) = scale := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorAbiFreeMem_size]
    decide
  · simpa [show (UInt256.ofNat 224).toNat = 224 from by decide] using
      tinyCtorAbiFreeMem_read224 owner scale useScale

theorem tinyCtorAbiFreeMem_mload256 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    memLoad (UInt256.ofNat 256) (tinyCtorAbiFreeMem owner scale useScale) = useScale.toUInt256 := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorAbiFreeMem_size]
    decide
  · simpa [show (UInt256.ofNat 256).toNat = 256 from by decide] using
      tinyCtorAbiFreeMem_read256 owner scale useScale


def tinyCtorOwnerMem (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) : ByteArray :=
  writeWord (tinyCtorAbiFreeMem owner scale useScale) 128 (EVM.word (↑owner : Nat))

def tinyCtorDecodedMem (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) : ByteArray :=
  if useScale then writeWord (tinyCtorOwnerMem owner scale useScale) 160 scale
  else tinyCtorOwnerMem owner scale useScale

def tinyCtorPatchedRuntime (owner : AccountAddress) (scale : UInt256) :
    ByteArray :=
  writeCascade tinyImmutableBytecode
    [ (186, scale), (361, scale), (72, EVM.word (↑owner : Nat)),
      (245, EVM.word (↑owner : Nat)) ]

theorem tinyCtorOwnerMem_size (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyCtorOwnerMem owner scale useScale).size = 288 := by
  unfold tinyCtorOwnerMem
  rw [writeWord_size]
  · rw [tinyCtorAbiFreeMem_size]
    rfl
  · rw [tinyCtorAbiFreeMem_size]
    exact lt_usize _ (by norm_num)

theorem tinyCtorDecodedMem_size (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorDecodedMem owner scale useScale).size = 288 := by
  unfold tinyCtorDecodedMem
  cases useScale <;> simp
  · exact tinyCtorOwnerMem_size owner scale false
  · rw [writeWord_size]
    · rw [tinyCtorOwnerMem_size]
      rfl
    · rw [tinyCtorOwnerMem_size]
      exact lt_usize _ (by norm_num)

theorem tinyCtorPatchedRuntime_size (owner : AccountAddress) (scale : UInt256) :
    (tinyCtorPatchedRuntime owner scale).size = 432 := by
  unfold tinyCtorPatchedRuntime
  exact writeCascade_size_of_base tinyImmutableBytecode
    [ (186, scale), (361, scale), (72, EVM.word (↑owner : Nat)),
      (245, EVM.word (↑owner : Nat)) ]
    (base := 432) (out := 432)
    tinyImmutableBytecode_size (by simp [WriteGapsOk]) (by simp [writeCascadeSize])

theorem tinyCtorRuntime_codecopy_mem (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorCode owner scale useScale).write 202 (tinyCtorDecodedMem owner scale useScale) 0 432 =
      tinyImmutableBytecode := by
  rw [write0_eq_extract_from_of_base_le]
  · exact tinyCtorCode_runtime_window owner scale useScale
  · norm_num
  · rw [tinyCtorCode_size]
    norm_num
  · rw [tinyCtorDecodedMem_size]
    norm_num

theorem tinyCtorPatchedRuntime_eq_deployedRuntime (owner : AccountAddress) (scale : UInt256) :
    tinyCtorPatchedRuntime owner scale = deployedRuntime { owner := owner, scale := scale } := by
  simp only [tinyCtorPatchedRuntime, deployedRuntime, Reasoning.Immutables.Layout.deployed,
    Reasoning.Immutables.Layout.runtime, Reasoning.Immutables.Layout.writes, immutableLayout,
    immutableReferences, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, wordsOf_immStore_owner,
    wordsOf_immStore_scale, wordOfInt_ofNat_toNat]
  rfl

theorem tinyCtorPatchedRuntime_read (owner : AccountAddress) (scale : UInt256) :
    (tinyCtorPatchedRuntime owner scale).readWithPadding 0 432 =
      deployedRuntime { owner := owner, scale := scale } := by
  rw [readWithPadding_eq_extract' _ 0 432 (by norm_num) (by norm_num)
    (by rw [tinyCtorPatchedRuntime_size])]
  rw [show 432 = (tinyCtorPatchedRuntime owner scale).size by
    rw [tinyCtorPatchedRuntime_size]]
  have hself := byteArray_extract_self (tinyCtorPatchedRuntime owner scale)
  simpa [tinyCtorPatchedRuntime_eq_deployedRuntime, Nat.zero_add] using hself

theorem tinyCtorArgLocals_get_owner (owner : AccountAddress) (scaleInt : Int) (useScale : Bool) :
    (tinyCtorArgLocals owner scaleInt useScale).get? "_owner" = some (.address owner) := by
  grind [tinyCtorArgLocals, contract, constructorDecl]

theorem tinyCtorArgLocals_get_scale (owner : AccountAddress) (scaleInt : Int) (useScale : Bool) :
    (tinyCtorArgLocals owner scaleInt useScale).get? "_scale" = some (.int scaleInt) := by
  grind [tinyCtorArgLocals, contract, constructorDecl]

theorem tinyCtorArgLocals_get_useScale (owner : AccountAddress) (scaleInt : Int)
    (useScale : Bool) :
    (tinyCtorArgLocals owner scaleInt useScale).get? "useScale" = some (.bool useScale) := by
  grind [tinyCtorArgLocals, contract, constructorDecl]

theorem tinyCtorAbiMem_read160 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiMem owner scale useScale).readWithPadding 160 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 160 32 (by norm_num) (by norm_num)
    (by rw [tinyCtorAbiMem_size]; norm_num)]
  unfold tinyCtorAbiMem
  rw [ByteArray.append_assoc]
  rw [extract_append_right_window tinyCtorFreePtrMem
    (ByteArray.zeroes 96 ++ tinyCtorTail owner scale useScale)
    160 (160 + 32) (by rw [tinyCtorFreePtrMem_size]; norm_num)]
  rw [show 160 - tinyCtorFreePtrMem.size = 64 by rw [tinyCtorFreePtrMem_size]]
  rw [show 160 + 32 - tinyCtorFreePtrMem.size = 96 by rw [tinyCtorFreePtrMem_size]]
  rw [extract_append_left (ByteArray.zeroes 96)
    (tinyCtorTail owner scale useScale) 64 96 (by
      rw [zeroes_ofNat_size 96 (by norm_num)])]
  decide +kernel

theorem tinyCtorAbiFreeMem_read160 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorAbiFreeMem owner scale useScale).readWithPadding 160 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold tinyCtorAbiFreeMem
  rw [writeWord_read_preserved]
  · exact tinyCtorAbiMem_read160 owner scale useScale
  · rw [tinyCtorAbiMem_size]
    exact lt_usize _ (by norm_num)
  · right
    constructor
    · norm_num
    · rw [tinyCtorAbiMem_size]
      norm_num

theorem tinyCtorOwnerMem_read128 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorOwnerMem owner scale useScale).readWithPadding 128 32 =
      UInt256.toByteArray (EVM.word (↑owner : Nat)) := by
  unfold tinyCtorOwnerMem
  rw [writeWord_read_back]
  rw [tinyCtorAbiFreeMem_size]
  exact lt_usize _ (by norm_num)

theorem tinyCtorOwnerMem_read160 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorOwnerMem owner scale useScale).readWithPadding 160 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold tinyCtorOwnerMem
  rw [writeWord_read_preserved]
  · exact tinyCtorAbiFreeMem_read160 owner scale useScale
  · rw [tinyCtorAbiFreeMem_size]
    exact lt_usize _ (by norm_num)
  · right
    constructor
    · norm_num
    · rw [tinyCtorAbiFreeMem_size]
      norm_num

theorem tinyCtorDecodedMem_read128 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    (tinyCtorDecodedMem owner scale useScale).readWithPadding 128 32 =
      UInt256.toByteArray (EVM.word (↑owner : Nat)) := by
  unfold tinyCtorDecodedMem
  cases useScale
  · exact tinyCtorOwnerMem_read128 owner scale false
  · simp
    rw [writeWord_read_preserved]
    · exact tinyCtorOwnerMem_read128 owner scale true
    · rw [tinyCtorOwnerMem_size]
      exact lt_usize _ (by norm_num)
    · left
      constructor
      · norm_num
      · rw [tinyCtorOwnerMem_size]
        norm_num

theorem tinyCtorDecodedMem_read160_true (owner : AccountAddress) (scale : UInt256) :
    (tinyCtorDecodedMem owner scale true).readWithPadding 160 32 =
      UInt256.toByteArray scale := by
  unfold tinyCtorDecodedMem
  simp
  rw [writeWord_read_back]
  rw [tinyCtorOwnerMem_size]
  exact lt_usize _ (by norm_num)

theorem tinyCtorDecodedMem_read160_false (owner : AccountAddress) (scale : UInt256) :
    (tinyCtorDecodedMem owner scale false).readWithPadding 160 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold tinyCtorDecodedMem
  exact tinyCtorOwnerMem_read160 owner scale false

theorem tinyCtorDecodedMem_mload128 (owner : AccountAddress) (scale : UInt256)
    (useScale : Bool) :
    memLoad (UInt256.ofNat 128) (tinyCtorDecodedMem owner scale useScale) = EVM.word (↑owner : Nat) := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorDecodedMem_size]
    decide
  · simpa [show (UInt256.ofNat 128).toNat = 128 from by decide] using
      tinyCtorDecodedMem_read128 owner scale useScale

theorem tinyCtorDecodedMem_mload160_true (owner : AccountAddress) (scale : UInt256) :
    memLoad (UInt256.ofNat 160) (tinyCtorDecodedMem owner scale true) = scale := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorDecodedMem_size]
    decide
  · simpa [show (UInt256.ofNat 160).toNat = 160 from by decide] using
      tinyCtorDecodedMem_read160_true owner scale

theorem tinyCtorDecodedMem_mload160_false (owner : AccountAddress) (scale : UInt256) :
    memLoad (UInt256.ofNat 160) (tinyCtorDecodedMem owner scale false) = ⟨0⟩ := by
  unfold memLoad
  apply mloadWordValue_of_readWithPadding
  · rw [tinyCtorDecodedMem_size]
    decide
  · simpa [show (UInt256.ofNat 160).toNat = 160 from by decide] using
      tinyCtorDecodedMem_read160_false owner scale

theorem tinyCtorFinalImms_get_owner (owner : AccountAddress) (scaleInt : Int)
    (useScale : Bool) :
    (tinyCtorFinalImms owner scaleInt useScale).get? "owner" = some (.address owner) := by
  cases useScale <;>
    simp only [tinyCtorFinalImms, initialImmutables, contract, List.foldl] <;> grind

theorem tinyCtorFinalImms_get_scale_true (owner : AccountAddress) (scaleInt : Int) :
    (tinyCtorFinalImms owner scaleInt true).get? "scale" = some (.int scaleInt) := by
  simp only [tinyCtorFinalImms, initialImmutables, contract, List.foldl]; grind

theorem tinyCtorFinalImms_get_scale_false (owner : AccountAddress) (scaleInt : Int) :
    (tinyCtorFinalImms owner scaleInt false).get? "scale" = some (.int 0) := by
  simp only [tinyCtorFinalImms, initialImmutables, contract, List.foldl, elemDefaultValue]
  grind

theorem tinyCtorFinalImms_fit (owner : AccountAddress) (scaleInt : Int) (useScale : Bool)
    (h0 : 0 ≤ scaleInt) (hlt : scaleInt < Int.ofNat (EVM.twoPow 256)) :
    immutablesFit contract (tinyCtorFinalImms owner scaleInt useScale) := by
  have hlt' : scaleInt < 2 ^ 256 := by simpa [EVM.twoPow] using hlt
  intro d hd
  simp only [contract, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨_, tinyCtorFinalImms_get_owner owner scaleInt useScale, rfl⟩
  · cases useScale
    · exact ⟨_, tinyCtorFinalImms_get_scale_false owner scaleInt, by decide⟩
    · exact ⟨_, tinyCtorFinalImms_get_scale_true owner scaleInt,
        by simp [elemValueFits, uint256Int, h0]; exact lt_of_lt_of_eq hlt' (by norm_num)⟩

/-- The runtime deployed for `imms` is `deployedRuntime v` when they agree on every word. -/
theorem deployed_eq_deployedRuntime {imms : Store} {v : TinyImmutables}
    (ho : wordsOf imms "owner" = wordsOf (immStore v) "owner")
    (hs : wordsOf imms "scale" = wordsOf (immStore v) "scale") :
    immutableLayout.deployed tinyImmutableBytecode imms = deployedRuntime v := by
  unfold deployedRuntime Reasoning.Immutables.Layout.deployed
  refine Reasoning.Immutables.Layout.runtime_congr fun site hsite => ?_
  have hk := immutableLayout_keys site hsite
  simp only [contract, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with h | h <;> rw [h] <;> assumption

theorem tinyCtorFinalImms_deployed_true (owner : AccountAddress) (scaleInt : Int)
    (h0 : 0 ≤ scaleInt) (hlt : scaleInt < Int.ofNat (EVM.twoPow 256)) :
    immutableLayout.deployed tinyImmutableBytecode (tinyCtorFinalImms owner scaleInt true) =
      deployedRuntime { owner := owner, scale := EVM.word scaleInt.toNat } := by
  refine deployed_eq_deployedRuntime ?_ ?_
  · rw [wordsOf_of_get (tinyCtorFinalImms_get_owner owner scaleInt true) rfl,
      wordsOf_immStore_owner]
    rfl
  · rw [wordsOf_of_get (tinyCtorFinalImms_get_scale_true owner scaleInt) rfl,
      wordsOf_immStore_scale, constructorUInt256Word_toNat scaleInt h0 hlt,
      Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0]

theorem tinyCtorFinalImms_deployed_false (owner : AccountAddress) (scaleInt : Int) :
    immutableLayout.deployed tinyImmutableBytecode (tinyCtorFinalImms owner scaleInt false) =
      deployedRuntime { owner := owner, scale := ⟨0⟩ } := by
  refine deployed_eq_deployedRuntime ?_ ?_
  · rw [wordsOf_of_get (tinyCtorFinalImms_get_owner owner scaleInt false) rfl,
      wordsOf_immStore_owner]
    rfl
  · rw [wordsOf_of_get (tinyCtorFinalImms_get_scale_false owner scaleInt) rfl,
      wordsOf_immStore_scale]
    rfl

theorem tinyCtorBodyReturns (evm : EVM.State)
    (owner : AccountAddress) (scaleInt : Int) (useScale : Bool)
    (h0 : 0 ≤ scaleInt) (hlt : scaleInt < Int.ofNat (EVM.twoPow 256))
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm
      (tinyCtorArgLocals owner scaleInt useScale) contract.ctor.body
      (.returned
        { contract := contract
          locals := tinyCtorArgLocals owner scaleInt useScale
          immutables := tinyCtorFinalImms owner scaleInt useScale }
        evm none) (initialImmutables contract) := by
  have hlt' : scaleInt < 2 ^ 256 := by simpa [EVM.twoPow] using hlt
  simp only [contract, constructorDecl, nonpayable, List.append_assoc, List.nil_append]
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.setImmutable (value := .address owner) (ty := .address)
    ?_ rfl rfl) ?_
  · simp only [evalExpr?, EvalResult.ofOption, ← Std.HashMap.get?_eq_getElem?,
        tinyCtorArgLocals_get_owner]
  · cases useScale
    · refine ExecBlock.consNormal (ExecStmt.iteFalse ?_ ExecBlock.nil) ExecBlock.nil
      simp only [evalExpr?, EvalResult.ofOption, ← Std.HashMap.get?_eq_getElem?,
        tinyCtorArgLocals_get_useScale]
    · refine ExecBlock.consNormal (ExecStmt.iteTrue ?_ ?_) ExecBlock.nil
      · simp only [evalExpr?, EvalResult.ofOption, ← Std.HashMap.get?_eq_getElem?,
        tinyCtorArgLocals_get_useScale]
      · refine ExecBlock.consNormal (ExecStmt.setImmutable (value := .int scaleInt)
          (ty := .int uint256Int) ?_ rfl ?_) ExecBlock.nil
        · simp only [evalExpr?, EvalResult.ofOption, ← Std.HashMap.get?_eq_getElem?,
        tinyCtorArgLocals_get_scale]
        · simp [elemValueFits, uint256Int, h0]; exact lt_of_lt_of_eq hlt' (by norm_num)

theorem tinySteleCtorExecSuccess
    {σ : AccountMap}
    {g : UInt256}
    {A : Substate}
    {I : ExecutionEnv}
    (owner : AccountAddress) (scaleInt : Int) (useScale : Bool)
    (h0 : 0 ≤ scaleInt) (hlt : scaleInt < Int.ofNat (EVM.twoPow 256))
    (hwv : I.weiValue = ⟨0⟩) :
    steleCtorExec fork config contract [.address owner, .int scaleInt, .bool useScale]
      σ g A I
      (.returned
        { contract := contract
          locals := tinyCtorArgLocals owner scaleInt useScale
          immutables := tinyCtorFinalImms owner scaleInt useScale }
        (initState σ (Sat256.ofUInt256 g) A I)
        none) := by
  refine steleCtorExec.intro
    (evmState := initState σ (Sat256.ofUInt256 g) A I)
    (argsStore := tinyCtorArgLocals owner scaleInt useScale)
    ?_ rfl ?_ ?_
  · rfl
  · simp [tinyCtorArgLocals, contract, constructorDecl]
  · exact tinyCtorBodyReturns _ owner scaleInt useScale h0 hlt (by simp [initState, hwv])

theorem tinySteleCtorExecReverts_nonpayable
    {σ : AccountMap}
    {g : UInt256}
    {A : Substate}
    {I : ExecutionEnv}
    (owner : AccountAddress) (scaleInt : Int) (useScale : Bool)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec fork config contract [.address owner, .int scaleInt, .bool useScale]
      σ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ (Sat256.ofUInt256 g) A I)
    (argsStore := tinyCtorArgLocals owner scaleInt useScale)
    ?_ rfl ?_ ?_
  · rfl
  · simp [tinyCtorArgLocals, contract, constructorDecl]
  · simp only [contract, constructorDecl, nonpayable, List.append_assoc, List.nil_append]
    exact ExecFuncBody.execBlockRevert (blockReverts_nonPayable (by simp [initState, hwv]))

theorem tinyCtorCode_size' (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale).size = 730 :=
  tinyCtorCode_size owner scale useScale

open tinyImmutableCreationBlocks

theorem tinyCtorBlock15_stack (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    tinyImmutableCreation_block_15_stack (tail := tinyCtorTail owner scale useScale)
        (mem := tinyCtorFreePtrMem) (R := []) =
      [UInt256.ofNat 192, UInt256.ofNat 288, UInt256.ofNat 46] := by
  rw [tinyImmutableCreation_block_15_stack, tinyCtorFreePtrMem_mload64, tinyCtorCode_size']
  decide

theorem tinyCtorBlock15_memory (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    tinyImmutableCreation_block_15_memory (tail := tinyCtorTail owner scale useScale)
        (mem := tinyCtorFreePtrMem) = tinyCtorAbiFreeMem owner scale useScale := by
  rw [tinyImmutableCreation_block_15_memory, tinyCtorFreePtrMem_mload64, tinyCtorCode_size',
    show UInt256.sub (UInt256.ofNat 730) (UInt256.ofNat 634) = UInt256.ofNat 96 by decide]
  have h := tinyCtorArg_codecopy_mem owner scale useScale
  unfold tinyCtorCode at h
  exact congrArg (fun m => writeWord m 64 (UInt256.ofNat 288)) h

theorem tinyCtorBlock46_memory (owner : AccountAddress) (scale : UInt256) (useScale : Bool) :
    ((UInt256.land (EVM.word (↑owner : Nat))
        (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
          (UInt256.ofNat 1))).toByteArray.write 0 (tinyCtorAbiFreeMem owner scale useScale)
        (UInt256.ofNat 128).toNat 32) = tinyCtorOwnerMem owner scale useScale := by
  rw [show UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
      (UInt256.ofNat 1) = solcAddrMask by decide,
    show UInt256.land (EVM.word (↑owner : Nat)) solcAddrMask = EVM.word (↑owner : Nat) from
      tinyOwnerWord_clean { owner := owner, scale := scale }]
  rfl

/-- Block 158 copies the template to memory, writes the immutables read from memory words 128
    (`owner`) and 160 (`scale`) into its four sites, and returns it. -/
theorem tinyCtorReturn {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    (owner : AccountAddress) (scale : UInt256)
    (h : RD fork (tinyImmutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 158) [] mem aw
      rdata σ k C)
    (hcopy : (tinyImmutableCreationBytecode ++ tail).write 202 mem 0 432 = tinyImmutableBytecode)
    (h128 : memLoad (UInt256.ofNat 128) mem = EVM.word (↑owner : Nat))
    (h160 : memLoad (UInt256.ofNat 160) mem = scale) :
    RDret fork (tinyImmutableCreationBytecode ++ tail) g s0 σ
      (deployedRuntime { owner := owner, scale := scale }) := by
  have r := tinyImmutableCreation_block_158 (by rd_stack) h
  rw [h128, h160, show (tinyImmutableCreationBytecode ++ tail).write (UInt256.ofNat 202).toNat
      mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 432).toNat = tinyImmutableBytecode from hcopy] at r
  rw [← tinyCtorPatchedRuntime_read]
  exact r

/-- From the start of the initcode to the constructor body at pc 46: the free pointer is set,
    the arguments are copied to memory and ABI-decoded onto the stack. -/
theorem tinyCtorInitcodeToBody
    {σ : AccountMap}
    {A : Substate}
    {I : ExecutionEnv}
    {g : Sat256}
    (owner : AccountAddress) (scale : UInt256) (useScale : Bool)
    (hcode : I.code = tinyCtorCode owner scale useScale)
    (hwv : I.weiValue = ⟨0⟩) :
    ∃ aw k C, RD fork (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale) I g
      (initState σ g A I) (UInt256.ofNat 46)
      [useScale.toUInt256, scale, EVM.word (↑owner : Nat)]
      (tinyCtorAbiFreeMem owner scale useScale) aw ByteArray.empty σ k C := by
  have r0 : RD fork (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale) I g
      (initState σ g A I) ⟨0⟩ [] ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  have r1 := tinyImmutableCreation_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  rw [show tinyImmutableCreation_block_0_taken_memory (mem := ByteArray.empty) =
    tinyCtorFreePtrMem from rfl] at r1
  have r2 := tinyImmutableCreation_block_15 (by rd_stack) r1
  rw [tinyCtorBlock15_stack, tinyCtorBlock15_memory] at r2
  have r3 := tinyImmutableCreation_block_79_taken (by rd_stack) (by decide) r2
  have r4 := tinyImmutableCreation_block_97_taken (by rd_stack)
    (by
      rw [tinyCtorAbiFreeMem_mload192,
        show UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
          (UInt256.ofNat 1) = solcAddrMask by decide,
        show UInt256.land (EVM.word (↑owner : Nat)) solcAddrMask = EVM.word (↑owner : Nat) from
      tinyOwnerWord_clean { owner := owner, scale := scale }]
      simp [UInt256.eq]
      decide) r3
  have r5 := tinyImmutableCreation_block_119_taken (by rd_stack)
    (by
      rw [show UInt256.ofNat 192 + UInt256.ofNat 64 = UInt256.ofNat 256 by decide,
        tinyCtorAbiFreeMem_mload256]
      cases useScale <;> decide) r4
  have r6 := tinyImmutableCreation_block_147 (by rd_stack) (by jump_dest) r5
  simp only [rd_block, show UInt256.ofNat 192 + UInt256.ofNat 64 = UInt256.ofNat 256 by decide,
    show UInt256.ofNat 192 + UInt256.ofNat 32 = UInt256.ofNat 224 by decide,
    tinyCtorAbiFreeMem_mload192, tinyCtorAbiFreeMem_mload224, tinyCtorAbiFreeMem_mload256] at r6
  exact ⟨_, _, _, r6⟩

theorem tinyCtorInitcodeSuccessTrue
    {σ : AccountMap}
    {A : Substate}
    {I : ExecutionEnv}
    {g : Sat256}
    (owner : AccountAddress) (scale : UInt256)
    (hcode : I.code = tinyCtorCode owner scale true)
    (hwv : I.weiValue = ⟨0⟩) :
    RDret fork (tinyCtorCode owner scale true) g
      (initState σ g A I) σ
      (deployedRuntime { owner := owner, scale := scale }) := by
  obtain ⟨_, _, _, r46⟩ := tinyCtorInitcodeToBody (fork := fork)
    (σ := σ) (A := A) (I := I) (g := g) owner scale true hcode hwv
  have r1 := tinyImmutableCreation_block_46_fallthrough (by rd_stack) (by decide) r46
  rw [tinyImmutableCreation_block_46_fallthrough_memory, tinyCtorBlock46_memory] at r1
  have r2 := tinyImmutableCreation_block_66 (by rd_stack) r1
  rw [show tinyImmutableCreation_block_66_memory (mem := tinyCtorOwnerMem owner scale true)
    (x1 := scale) = tinyCtorDecodedMem owner scale true from rfl] at r2
  have r3 := tinyImmutableCreation_block_71 (by rd_stack) r2
  exact tinyCtorReturn owner scale r3 (tinyCtorRuntime_codecopy_mem owner scale true)
    (tinyCtorDecodedMem_mload128 owner scale true) (tinyCtorDecodedMem_mload160_true owner scale)

theorem tinyCtorInitcodeSuccessFalse
    {σ : AccountMap}
    {A : Substate}
    {I : ExecutionEnv}
    {g : Sat256}
    (owner : AccountAddress) (scale : UInt256)
    (hcode : I.code = tinyCtorCode owner scale false)
    (hwv : I.weiValue = ⟨0⟩) :
    RDret fork (tinyCtorCode owner scale false) g
      (initState σ g A I) σ
      (deployedRuntime { owner := owner, scale := (⟨0⟩ : UInt256) }) := by
  obtain ⟨_, _, _, r46⟩ := tinyCtorInitcodeToBody (fork := fork)
    (σ := σ) (A := A) (I := I) (g := g) owner scale false hcode hwv
  have r1 := tinyImmutableCreation_block_46_taken (by rd_stack) (by decide) r46
  rw [tinyImmutableCreation_block_46_taken_memory, tinyCtorBlock46_memory,
    show tinyCtorOwnerMem owner scale false = tinyCtorDecodedMem owner scale false from rfl] at r1
  have r3 := tinyImmutableCreation_block_71 (by rd_stack) r1
  exact tinyCtorReturn owner _ r3 (tinyCtorRuntime_codecopy_mem owner scale false)
    (tinyCtorDecodedMem_mload128 owner scale false) (tinyCtorDecodedMem_mload160_false owner scale)

theorem tinyCtorInitcodeNonpayableRevert
    {σ : AccountMap}
    {A : Substate}
    {I : ExecutionEnv}
    {g : Sat256}
    (tail : ByteArray)
    (hcode : I.code = tinyImmutableCreationBytecode ++ tail)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork (tinyImmutableCreationBytecode ++ tail) g
      (initState σ g A I) := by
  have r0 : RD fork (tinyImmutableCreationBytecode ++ tail) I g
      (initState σ g A I) ⟨0⟩ [] ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  have r1 := tinyImmutableCreation_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0
  exact tinyImmutableCreation_block_12 (by rd_stack) r1

theorem tinyImmutableConstructorCorrect :
    typedConstructorRefinement config tinyImmutableCreationBytecode contract
      (immutableLayout.deployed tinyImmutableBytecode) := by
  intro fork _hfork σ g A I args deployedInitcode hdeploy hcode _hcalldata _hperm
  rcases tinyCtorDeployment_shape hdeploy with
    ⟨owner, scaleInt, useScale, hargs, h0, hlt, hdeployed⟩
  subst args
  rw [hdeployed] at hcode
  by_cases hwv : I.weiValue = ⟨0⟩
  · cases useScale
    · have hcodeCtor :
          I.code = tinyCtorCode owner (EVM.word scaleInt.toNat) false := by
        simpa [tinyCtorCode] using hcode
      have hrd := tinyCtorInitcodeSuccessFalse (fork := fork)
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) owner (EVM.word scaleInt.toNat) hcodeCtor hwv
      rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', A', hsuccess⟩
      · exact .outOfGas (by simpa [Sat256.ofUInt256] using! hOOG)
      · refine .execution (by simpa [Sat256.ofUInt256] using! hsuccess)
          (tinySteleCtorExecSuccess (fork := fork) (σ := σ) (g := g) (A := A) (I := I)
            owner scaleInt false h0 hlt hwv)
          (ctorResultEquiv.success rfl rfl rfl ?_)
          (tinyCtorFinalImms_fit owner scaleInt false h0 hlt)
        exact (tinyCtorFinalImms_deployed_false owner scaleInt).symm
    · have hcodeCtor :
          I.code = tinyCtorCode owner (EVM.word scaleInt.toNat) true := by
        simpa [tinyCtorCode] using hcode
      have hrd := tinyCtorInitcodeSuccessTrue (fork := fork)
        (σ := σ) (A := A) (I := I)
        (g := Sat256.ofUInt256 g) owner (EVM.word scaleInt.toNat) hcodeCtor hwv
      rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', A', hsuccess⟩
      · exact .outOfGas (by simpa [Sat256.ofUInt256] using! hOOG)
      · refine .execution (by simpa [Sat256.ofUInt256] using! hsuccess)
          (tinySteleCtorExecSuccess (fork := fork) (σ := σ) (g := g) (A := A) (I := I)
            owner scaleInt true h0 hlt hwv)
          (ctorResultEquiv.success rfl rfl rfl ?_)
          (tinyCtorFinalImms_fit owner scaleInt true h0 hlt)
        exact (tinyCtorFinalImms_deployed_true owner scaleInt h0 hlt).symm
  · have hrd := tinyCtorInitcodeNonpayableRevert (fork := fork)
      (σ := σ) (A := A) (I := I)
      (g := Sat256.ofUInt256 g)
      (tail := tinyCtorTail owner (EVM.word scaleInt.toNat) useScale) hcode hwv
    rcases hrd.xiResult hcode with hOOG | ⟨g', o, hrev⟩
    · exact .outOfGas (by simpa [Sat256.ofUInt256] using! hOOG)
    · exact .execution (by simpa [Sat256.ofUInt256] using! hrev)
        (tinySteleCtorExecReverts_nonpayable (fork := fork) (σ := σ) (g := g) (A := A) (I := I)
          owner scaleInt useScale hwv)
        (ctorResultEquiv.revert rfl rfl) trivial

end TinyImmutable
