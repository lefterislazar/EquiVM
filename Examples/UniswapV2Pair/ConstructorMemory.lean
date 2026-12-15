import Examples.UniswapV2Pair.ConstructorDecode
import Examples.UniswapV2Pair.CodeCopyRevertSteps
import Reasoning.MemCascade

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

set_option maxRecDepth 2000

def constructorTypeInputMem : ByteArray :=
  uniswapV2PairInitcode.write 9094 solcFreePtrMem 128 82

abbrev constructorTypeHashWord : UInt256 :=
  UInt256.ofNat (fromByteArrayBigEndian (KEC eip712DomainTypehashBytes))

def constructorLiteralMem : ByteArray :=
  let m0 := (⟨192⟩ : UInt256).toByteArray.write 0 constructorTypeInputMem 64 32
  let m1 := (⟨10⟩ : UInt256).toByteArray.write 0 m0 128 32
  let nameWord : UInt256 :=
    ⟨38641673103035791393623033292975719447393963951753298749149485052705600700416⟩
  let m2 := nameWord.toByteArray.write 0 m1 160 32
  let m3 := (⟨256⟩ : UInt256).toByteArray.write 0 m2 64 32
  let m4 := (⟨1⟩ : UInt256).toByteArray.write 0 m3 192 32
  let versionWord : UInt256 :=
    ⟨22163329580580053030292883849319169862539958002407764210677428189014622470144⟩
  versionWord.toByteArray.write 0 m4 224 32

/-- Closed side goals of the memory lemmas: `USize` gaps, `WriteGapsOk`/`WindowDisjointFromWrites`
conjunctions over literal offsets. -/
macro "ctor_gaps" : tactic =>
  `(tactic| (simp only [WriteGapsOk, WindowDisjointFromWrites]; repeat' (first
    | apply And.intro | exact lt_usize _ (by decide) | trivial | decide)))

theorem ctorSizeW (w : UInt256) (M : ByteArray) (off : Nat) (hoff : off < 2 ^ 32) :
    (w.toByteArray.write 0 M off 32).size = max M.size (off + 32) := by
  by_cases hle : off ≤ M.size
  · exact toByteArray_write32_size_of_le M w off _ _ rfl hle rfl
  · rw [toByteArray_write32_size_of_ge M w off _ (off + 32) rfl (by omega)
      (lt_usize _ (by omega)) rfl]
    omega

theorem ctorReadBelow (w : UInt256) (M : ByteArray) (off r : Nat)
    (hbelow : r + 32 ≤ off) (hlo : off ≤ M.size) :
    (w.toByteArray.write 0 M off 32).readWithPadding r 32 = M.readWithPadding r 32 :=
  write32_read_below _ M off r (by rw [toByteArray_size]) hlo hbelow

/-- The type string copied to `0x80` behind the free-pointer memory. -/
theorem constructorTypeInputMem_eq :
    constructorTypeInputMem =
      solcFreePtrMem ++ ByteArray.zeroes 32 ++ eip712DomainTypehashBytes := by
  unfold constructorTypeInputMem
  rw [write_from_gap_eq' _ _ _ _ _ (by decide) (by rw [uniswapV2PairInitcode_size])
      (by rw [solcFreePtrMem_size]; decide) (by rw [solcFreePtrMem_size]; exact lt_usize _ (by decide)),
    solcFreePtrMem_size, uniswapV2PairInitcode_extract_typehash]

theorem eip712DomainTypehashBytes_size : eip712DomainTypehashBytes.size = 82 := by decide +kernel

theorem constructorTypeInputMem_size : constructorTypeInputMem.size = 210 := by
  rw [constructorTypeInputMem_eq, ByteArray.size_append, ByteArray.size_append, solcFreePtrMem_size,
    ByteArray_zeroes_size, eip712DomainTypehashBytes_size]

theorem constructorTypeInputMem_read :
    constructorTypeInputMem.readWithPadding 128 82 = eip712DomainTypehashBytes := by
  rw [readWithPadding_eq_extract' _ _ _ (by decide) (by decide)
      (by rw [constructorTypeInputMem_size]), constructorTypeInputMem_eq]
  exact extract_append_right' _ _ _ _
    (by rw [ByteArray.size_append, solcFreePtrMem_size, ByteArray_zeroes_size])
    (by rw [ByteArray.size_append, solcFreePtrMem_size, ByteArray_zeroes_size,
      eip712DomainTypehashBytes_size])

theorem constructorTypeInputMem_mload64 :
    memoryWordLoad constructorTypeInputMem ⟨64⟩ = ⟨128⟩ := by
  unfold memoryWordLoad
  apply mloadWordValue_of_readWithPadding
  · rw [constructorTypeInputMem_size]; decide
  · rw [constructorTypeInputMem_eq, ByteArray.append_assoc]
    rw [byteArray_readWithPadding_append_left _ _ _ _ (by decide) (by rw [solcFreePtrMem_size]; decide)]
    exact solcFreePtrMem_read64

theorem constructorLiteralMem_size : constructorLiteralMem.size = 256 := by
  simp (disch := decide) only [constructorLiteralMem, ctorSizeW, constructorTypeInputMem_size]
  decide

theorem constructorLiteralMem_read64 :
    constructorLiteralMem.readWithPadding 64 32 = (⟨256⟩ : UInt256).toByteArray := by
  simp only [constructorLiteralMem]
  rw [ctorReadBelow _ _ 224 64 (by decide)
      (by simp (disch := decide) only [ctorSizeW, constructorTypeInputMem_size]; decide),
    ctorReadBelow _ _ 192 64 (by decide)
      (by simp (disch := decide) only [ctorSizeW, constructorTypeInputMem_size]; decide)]
  exact toByteArray_write_read_back_of_gap _ _ 64 (lt_usize _
    (by simp (disch := decide) only [ctorSizeW, constructorTypeInputMem_size]; decide))

/-- `MLOAD 0x40` after the name literal is written (creation pc 79). -/
theorem constructorNameLitMem_mload64 :
    memoryWordLoad
      ((⟨38641673103035791393623033292975719447393963951753298749149485052705600700416⟩ :
          UInt256).toByteArray.write 0
        ((⟨10⟩ : UInt256).toByteArray.write 0
          ((⟨192⟩ : UInt256).toByteArray.write 0 constructorTypeInputMem 64 32) 128 32) 160 32)
      ⟨64⟩ = ⟨192⟩ := by
  unfold memoryWordLoad
  apply mloadWordValue_of_readWithPadding
  · simp (disch := decide) only [ctorSizeW, constructorTypeInputMem_size]; decide
  · show ByteArray.readWithPadding _ 64 32 = _
    rw [ctorReadBelow _ _ 160 64 (by decide)
        (by simp (disch := decide) only [ctorSizeW, constructorTypeInputMem_size]; decide),
      ctorReadBelow _ _ 128 64 (by decide)
        (by simp (disch := decide) only [ctorSizeW, constructorTypeInputMem_size]; decide)]
    exact toByteArray_write_read_back_of_gap _ _ 64 (lt_usize _
      (by rw [constructorTypeInputMem_size]; decide))

theorem constructorLiteralMem_mload64 : memoryWordLoad constructorLiteralMem ⟨64⟩ = ⟨256⟩ := by
  unfold memoryWordLoad
  exact mloadWordValue_of_readWithPadding (by rw [constructorLiteralMem_size]; decide)
    constructorLiteralMem_read64

end UniswapV2Pair
