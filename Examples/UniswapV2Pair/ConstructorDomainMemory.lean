import Examples.UniswapV2Pair.ConstructorMemory
import Examples.UniswapV2Pair.ConstructorHashes

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

set_option maxRecDepth 2000

def constructorDomainDataMem (typeHash chainWord thisWord : UInt256) : ByteArray :=
  writeCascade constructorLiteralMem [(288, typeHash), (320, constructorNameHashWord),
    (352, constructorVersionHashWord), (384, chainWord), (416, thisWord)]

theorem constructorDomainDataMem_size (typeHash chainWord thisWord : UInt256) :
    (constructorDomainDataMem typeHash chainWord thisWord).size = 448 := by
  apply writeCascade_size_of_base _ _ constructorLiteralMem_size
  · ctor_gaps
  · rfl

theorem constructorDomainDataMem_read64 (typeHash chainWord thisWord : UInt256) :
    (constructorDomainDataMem typeHash chainWord thisWord).readWithPadding 64 32 =
      (⟨256⟩ : UInt256).toByteArray := by
  unfold constructorDomainDataMem
  rw [writeCascade_read_preserved_of_base _ _ constructorLiteralMem_size
    (by ctor_gaps)]
  exact constructorLiteralMem_read64

theorem constructorDomainDataMem_eq (typeHash chainWord thisWord : UInt256) :
    constructorDomainDataMem typeHash chainWord thisWord = constructorLiteralMem ++ ByteArray.zeroes 32 ++
      typeHash.toByteArray ++ constructorNameHashWord.toByteArray ++
      constructorVersionHashWord.toByteArray ++ chainWord.toByteArray ++
      thisWord.toByteArray := by
  simp only [constructorDomainDataMem, writeCascade, Reasoning.Theory.writeWord]
  rw [toByteArray_write_eq _ _ 288
    (by rw [constructorLiteralMem_size]; decide)
    (by rw [constructorLiteralMem_size]; exact lt_usize _ (by decide))]
  rw [toByteArray_write_eq _ _ 320
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; decide)
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; exact lt_usize _ (by decide))]
  rw [toByteArray_write_eq _ _ 352
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; decide)
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; exact lt_usize _ (by decide))]
  rw [toByteArray_write_eq _ _ 384
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; decide)
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; exact lt_usize _ (by decide))]
  rw [toByteArray_write_eq _ _ 416
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; decide)
    (by simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
      constructorLiteralMem_size]; exact lt_usize _ (by decide))]
  simp only [ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size,
    constructorLiteralMem_size]
  change _ ++ ByteArray.zeroes 0 ++ thisWord.toByteArray = _
  simp only [show ByteArray.zeroes 0 = ByteArray.empty from zeroes_zero rfl, ByteArray.append_empty]

def constructorDomainBytes (typeHash chainWord thisWord : UInt256) : ByteArray :=
  typeHash.toByteArray ++ constructorNameHashWord.toByteArray ++
    constructorVersionHashWord.toByteArray ++
    chainWord.toByteArray ++ thisWord.toByteArray

theorem constructorDomainDataMem_read288 (typeHash chainWord thisWord : UInt256) :
    (constructorDomainDataMem typeHash chainWord thisWord).readWithPadding 288 160 =
      constructorDomainBytes typeHash chainWord thisWord := by
  rw [readWithPadding_eq_extract' _ _ _ (by decide) (by decide)
    (by rw [constructorDomainDataMem_size]),
    constructorDomainDataMem_eq]
  have hs : (constructorLiteralMem ++ ByteArray.zeroes 32).size = 288 := by
    rw [ByteArray.size_append, constructorLiteralMem_size, ByteArray_zeroes_size]
  have hb : (constructorDomainBytes typeHash chainWord thisWord).size = 160 := by
    simp only [constructorDomainBytes, ByteArray.size_append, toByteArray_size]
  have h := extract_append_right (constructorLiteralMem ++ ByteArray.zeroes 32)
    (constructorDomainBytes typeHash chainWord thisWord)
  rw [hs, hb] at h
  simpa only [constructorDomainBytes, ByteArray.append_assoc] using h

def constructorDomainMem (typeHash chainWord thisWord : UInt256) : ByteArray :=
  writeCascade (constructorDomainDataMem typeHash chainWord thisWord) [(256, ⟨160⟩), (64, ⟨448⟩)]

theorem constructorDomainMem_size (typeHash chainWord thisWord : UInt256) :
    (constructorDomainMem typeHash chainWord thisWord).size = 448 := by
  apply writeCascade_size_of_base _ _ (constructorDomainDataMem_size typeHash chainWord thisWord)
  · ctor_gaps
  · rfl

theorem constructorDomainMem_read288 (typeHash chainWord thisWord : UInt256) :
    (constructorDomainMem typeHash chainWord thisWord).readWithPadding 288 160 =
      constructorDomainBytes typeHash chainWord thisWord := by
  unfold constructorDomainMem
  rw [writeCascade_read_preserved_len _ _ _ _
    (by rw [constructorDomainDataMem_size]; ctor_gaps)
    (by decide) (by decide)]
  exact constructorDomainDataMem_read288 typeHash chainWord thisWord

theorem constructorDomainMem_read256 (typeHash chainWord thisWord : UInt256) :
    (constructorDomainMem typeHash chainWord thisWord).readWithPadding 256 32 =
      (⟨160⟩ : UInt256).toByteArray := by
  exact writeCascade_read_word_of_head_of_base _ _ _
    (constructorDomainDataMem_size typeHash chainWord thisWord)
    (lt_usize _ (by decide)) (by ctor_gaps)

end UniswapV2Pair
