import Examples.TinyImmutable.Common
import Examples.TinyImmutable.InitcodeBlocks
import Reasoning.SteleBody
import Reasoning.Constructor
import Reasoning.Memory
import Reasoning.MemCascade
import Reasoning.VyperImmutables
import Stele.Refine

/-!
# TinyImmutable constructor correctness

The constructor has two source paths for `scale`: one assigns `_scale`, and the other leaves the
immutable at its zero value.  It returns a runtime whose bytes depend on the final `owner` and
`scale`; `typedConstructorRefinementNat` checks that the EVM-returned runtime is
`immutableLayout.deployed` of the Stele constructor's final immutables, and the Stele constructor
checks that those are well typed.

The deployed initcode is solc's creation code, the constructor prefix (`creation.hex`,
`tinyImmutableCreationBytecode`) followed by the runtime template (`tinyImmutableInitcode`), and
then the ABI-encoded arguments.  Its runs are the generated summaries of `InitcodeBlocks.lean`
over the prefix followed by an arbitrary `tail`: call value (0 → 12, revert); ABI decoding
(0 → 15 → 79 → 97 → 119 → 147, back to 46); the `useScale` branch (46 → 71, or 46 → 66 → 71);
and the immutable patching and return (71 → 158).  The decoder's reverts (94, 116, 144) are
unreachable for a well-formed deployment.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds holds_self)
open EthLib.Execution.State (TransactionState)
open Reasoning.VyperImmutables (holds_append_right holds_copy)
open Reasoning.Immutables
open TinyImmutable.Immutables

namespace TinyImmutable

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Deployment -/

/-- solc's creation code: the constructor prefix, then the runtime template. -/
def tinyImmutableInitcode : ByteArray := tinyImmutableCreationBytecode ++ tinyImmutableBytecode

/-- The word of a `bool` argument. -/
abbrev boolWord (b : Bool) : U256 := if b then 1 else 0

/-- The ABI-encoded constructor arguments. -/
abbrev tinyCtorArgBytes (owner : Address) (scale : U256) (useScale : Bool) : ByteArray :=
  wordBytes owner.toU256 ++ wordBytes scale ++ wordBytes (boolWord useScale)

/-- What follows the constructor prefix in a deployment: the runtime, then the arguments. -/
abbrev tinyCtorTail (owner : Address) (scale : U256) (useScale : Bool) : ByteArray :=
  tinyImmutableBytecode ++ tinyCtorArgBytes owner scale useScale

set_option maxHeartbeats 1000000 in
/-- Solidity deployment accepts an address, an in-range `uint256` and a `bool`, appended as three
    words. -/
theorem tinyCtorDeployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    config.selfDeployment tinyImmutableInitcode args = some deployedInitcode →
    ∃ (owner : Address) (scale : U256) (useScale : Bool),
      args = [.address owner, .int (Int.ofNat scale.toNat), .bool useScale] ∧
      deployedInitcode =
        tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale := by
  intro h
  rcases args with _ | ⟨v, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, rest⟩⟩⟩⟩
  · simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
      encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy] at h
  · cases v <;>
      simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
  · cases v <;>
      simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
  · cases v
    case address a =>
      cases v2
      case int i =>
        cases v3
        case bool b =>
          simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
            staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?,
            uint256Int] at h
          by_cases hb : 0 ≤ i ∧ i < ((EVM.twoPow 256 : Nat) : Int)
          · simp only [hb, and_self, ite_true] at h
            simp only [Option.bind_some, Option.some.injEq] at h
            refine ⟨a, BitVec.ofNat 256 i.toNat, b, ?_, ?_⟩
            · have hlt : i.toNat < 2 ^ 256 := by
                have h2 := hb.2
                simp [EVM.twoPow] at h2
                omega
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Int.ofNat_eq_natCast,
                Int.toNat_of_nonneg hb.1]
            · rw [← h]
              cases b <;> simp [tinyImmutableInitcode, toByteArray_eq_toBytesBE,
                List.toByteArray_append, ByteArray.append_assoc] <;> rfl
          · simp [hb] at h
        all_goals
          simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
            encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
            staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
      all_goals
        simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
          encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
          staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
    all_goals
      simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
  · cases v <;>
      simp [config, genSolidityConstructorDeployment, contract, constructorDecl,
        encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, addr, uint256, boolTy,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h

/-! ## The Stele constructor -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The constructor's parameter store. -/
abbrev tinyCtorArgLocals (owner : Address) (scale : U256) (useScale : Bool) : Store :=
  Std.HashMap.ofList (List.zip (contract.ctor.params.map Param.name)
    [.address owner, .int (Int.ofNat scale.toNat), .bool useScale])

/-- The constructor's final immutables: `owner` always set, `scale` only on the `useScale`
    path. -/
def tinyCtorFinalImms (owner : Address) (scale : U256) (useScale : Bool) : Store :=
  let withOwner := (initialImmutables contract).insert "owner" (.address owner)
  if useScale then withOwner.insert "scale" (.int (Int.ofNat scale.toNat)) else withOwner

theorem tinyCtorArgLocals_eq (owner : Address) (scale : U256) (useScale : Bool) :
    tinyCtorArgLocals owner scale useScale =
      (((∅ : Store).insert "_owner" (.address owner)).insert "_scale"
        (.int (Int.ofNat scale.toNat))).insert "useScale" (.bool useScale) := rfl

theorem tinyCtorArgLocals_get_owner (owner : Address) (scale : U256) (useScale : Bool) :
    (tinyCtorArgLocals owner scale useScale).get? "_owner" = some (.address owner) := by
  rw [tinyCtorArgLocals_eq, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

theorem tinyCtorArgLocals_get_scale (owner : Address) (scale : U256) (useScale : Bool) :
    (tinyCtorArgLocals owner scale useScale).get? "_scale" =
      some (.int (Int.ofNat scale.toNat)) := by
  rw [tinyCtorArgLocals_eq, store_get_ne _ _ (by decide), store_get_self]

theorem tinyCtorArgLocals_get_useScale (owner : Address) (scale : U256) (useScale : Bool) :
    (tinyCtorArgLocals owner scale useScale).get? "useScale" = some (.bool useScale) := by
  rw [tinyCtorArgLocals_eq, store_get_self]

theorem tinyCtorFinalImms_get_owner (owner : Address) (scale : U256) (useScale : Bool) :
    (tinyCtorFinalImms owner scale useScale).get? "owner" = some (.address owner) := by
  cases useScale <;>
    simp only [tinyCtorFinalImms, initialImmutables, contract, List.foldl] <;> grind

theorem tinyCtorFinalImms_get_scale_true (owner : Address) (scale : U256) :
    (tinyCtorFinalImms owner scale true).get? "scale" = some (.int (Int.ofNat scale.toNat)) := by
  simp only [tinyCtorFinalImms, initialImmutables, contract, List.foldl]; grind

theorem tinyCtorFinalImms_get_scale_false (owner : Address) (scale : U256) :
    (tinyCtorFinalImms owner scale false).get? "scale" = some (.int 0) := by
  simp only [tinyCtorFinalImms, initialImmutables, contract, List.foldl, elemDefaultValue]
  grind

theorem tinyCtorFinalImms_fit (owner : Address) (scale : U256) (useScale : Bool) :
    immutablesFit contract (tinyCtorFinalImms owner scale useScale) := by
  intro d hd
  simp only [contract, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨_, tinyCtorFinalImms_get_owner owner scale useScale, rfl⟩
  · cases useScale
    · exact ⟨_, tinyCtorFinalImms_get_scale_false owner scale, by decide⟩
    · refine ⟨_, tinyCtorFinalImms_get_scale_true owner scale, ?_⟩
      have := scale.isLt
      simp [elemValueFits, uint256Int]
      omega

/-- The words of the final immutables. -/
theorem wordsOf_tinyCtorFinalImms_owner (owner : Address) (scale : U256) (useScale : Bool) :
    wordsOf (tinyCtorFinalImms owner scale useScale) "owner" = owner.toU256 :=
  wordsOf_of_get (tinyCtorFinalImms_get_owner owner scale useScale) rfl

theorem wordsOf_tinyCtorFinalImms_scale (owner : Address) (scale : U256) (useScale : Bool) :
    wordsOf (tinyCtorFinalImms owner scale useScale) "scale" =
      if useScale then scale else 0 := by
  cases useScale
  · exact wordsOf_of_get (tinyCtorFinalImms_get_scale_false owner scale) rfl
  · show _ = scale
    exact wordsOf_of_get (tinyCtorFinalImms_get_scale_true owner scale) (by
      simp only [valueToWord, pure, wordOfInt_ofNat_eq, u256_ofNat_toNat])

theorem tinyCtorBodyReturns (evm : Evm fork Meter) (owner : Address) (scale : U256)
    (useScale : Bool) (hwv : evm.message.value = 0) :
    ExecTransitionBody fork config contract evm
      (tinyCtorArgLocals owner scale useScale) contract.ctor.body
      (.returned
        { contract := contract
          locals := tinyCtorArgLocals owner scale useScale
          immutables := tinyCtorFinalImms owner scale useScale }
        evm none) (initialImmutables contract) := by
  simp only [contract, constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.setImmutable (value := .address owner) (ty := .address)
    ?_ rfl rfl) ?_
  · simp only [evalExpr?, EvalResult.ofOption, tinyCtorArgLocals_get_owner]
  · cases useScale
    · refine ExecBlock.consNormal (ExecStmt.iteFalse ?_ ExecBlock.nil) ExecBlock.nil
      simp only [evalExpr?, EvalResult.ofOption, tinyCtorArgLocals_get_useScale]
    · refine ExecBlock.consNormal (ExecStmt.iteTrue ?_ ?_) ExecBlock.nil
      · simp only [evalExpr?, EvalResult.ofOption, tinyCtorArgLocals_get_useScale]
      · refine ExecBlock.consNormal (ExecStmt.setImmutable (value := .int (Int.ofNat scale.toNat))
          (ty := .int uint256Int) ?_ rfl ?_) ExecBlock.nil
        · simp only [evalExpr?, EvalResult.ofOption, tinyCtorArgLocals_get_scale]
        · have := scale.isLt
          simp [elemValueFits, uint256Int]
          omega

theorem tinySteleCtorExecSuccess (evm : Evm fork Meter) (owner : Address) (scale : U256)
    (useScale : Bool) (hwv : evm.message.value = 0) :
    steleCtorExec fork config contract
      [.address owner, .int (Int.ofNat scale.toNat), .bool useScale]
      evm
      (.returned
        { contract := contract
          locals := tinyCtorArgLocals owner scale useScale
          immutables := tinyCtorFinalImms owner scale useScale }
        evm none) :=
  steleCtorExec.intro rfl rfl (tinyCtorBodyReturns evm owner scale useScale hwv)

theorem tinySteleCtorExecReverts_nonpayable (evm : Evm fork Meter) (owner : Address)
    (scale : U256) (useScale : Bool) (hwv : evm.message.value ≠ 0) :
    steleCtorExec fork config contract
      [.address owner, .int (Int.ofNat scale.toNat), .bool useScale]
      evm .reverted :=
  steleCtorExec.intro rfl rfl (bodyReverts_nonPayable hwv)

end Stele

/-! ## Memory lemmas -/

/-- Bytes held by the first part of a concatenation. -/
theorem holds_append_left {a b bytes : ByteArray} {off : Nat} (h : Holds a off bytes) :
    Holds (a ++ b) off bytes :=
  Holds.of_byteAtOrZero (by rw [ByteArray.size_append]; have := h.1; omega) fun i hi => by
    rw [EthLib.Base.byteAtOrZero_append, ite_eq_left (by have := h.1; omega)]
    exact h.byteAtOrZero_eq hi

/-- An MSTORE inside a region held from offset 0 is the same MSTORE of the region's bytes. -/
theorem holds_writeWord_within {M T : ByteArray} {a : U256} (w : U256) (h : Holds M 0 T)
    (ha : a.toNat + 32 ≤ T.size) : Holds (writeWord M a w) 0 (writeWord T a w) := by
  have hM : a.toNat + 32 ≤ M.size := le_trans ha (by have := h.1; omega)
  rw [writeWord_of_le w hM, writeWord_of_le w ha]
  have hw := h.memoryWrite_within (s := a.toNat) (value := wordBytes w) (Nat.zero_le _)
    (by rw [size_wordBytes]; omega)
  simpa using hw

theorem size_writeWord_of_le {T : ByteArray} {a : U256} (w : U256) (ha : a.toNat + 32 ≤ T.size) :
    (writeWord T a w).size = T.size := by
  rw [writeWord_of_le w ha, size_memoryWrite (by rw [size_wordBytes]; exact ha)]

theorem byteAtOrZero_wordBytes_zero : ∀ i < 32, byteAtOrZero (wordBytes (0 : U256)) i = 0 := by
  decide +kernel

/-! ## The initcode runs -/

section Runs

open Examples.TinyImmutable.InitcodeBlocks

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat} {owner : Address} {scale : U256} {useScale : Bool}
include hF

omit hF in
theorem tinyCtorCode_size :
    (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale).size = 730 := by
  simp only [ByteArray.size_append, tinyImmutableCreationBytecode_size, tinyImmutableBytecode_size,
    size_wordBytes]

omit hF in
/-- The deployment holds its argument area at offset 634. -/
theorem tinyCtorCode_holdsArg {X : ByteArray} {off : Nat}
    (h : Holds (tinyCtorArgBytes owner scale useScale) off X) :
    Holds (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale) (634 + off) X := by
  have hc := holds_append_right (a := tinyImmutableCreationBytecode)
    (holds_append_right (a := tinyImmutableBytecode) h)
  rwa [tinyImmutableBytecode_size, tinyImmutableCreationBytecode_size, ← Nat.add_assoc] at hc

omit hF in
/-- The deployment holds the runtime template at offset 202. -/
theorem tinyCtorCode_holdsRuntime :
    Holds (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale) (202 + 0)
      tinyImmutableBytecode := by
  have hc := holds_append_right (a := tinyImmutableCreationBytecode) (off := 0)
    ((holds_self (tinyImmutableBytecode ++ tinyCtorArgBytes owner scale useScale)).left)
  rwa [tinyImmutableCreationBytecode_size] at hc

/-- The memory after the free-pointer store. -/
abbrev tinyCtorMem1 : ByteArray := writeWord .empty 64 192

/-- The memory after copying the constructor arguments to 192. -/
abbrev tinyCtorMemCopy (code : ByteArray) : ByteArray :=
  memoryWrite (grow tinyCtorMem1 [((192 : U256), (96 : U256))]) (192 : U256).toNat
    ⟨(bufferRead code 634 (96 : U256).toNat).toArray⟩

/-- The memory after the free pointer moves past the arguments. -/
abbrev tinyCtorMem2 (code : ByteArray) : ByteArray :=
  writeWord (tinyCtorMemCopy code) 64 ((192 : U256) + 96)

omit hF in
theorem tinyCtorMem1_mod : tinyCtorMem1.size % 32 = 0 := size_writeWord_mod rfl 64 192

omit hF in
theorem tinyCtorMemCopy_size (code : ByteArray) : (tinyCtorMemCopy code).size = 288 := by
  have hg : (grow tinyCtorMem1 [((192 : U256), (96 : U256))]).size = 288 := by
    rw [size_grow tinyCtorMem1_mod (by decide)]; decide +kernel
  have hv : (⟨(bufferRead code 634 (96 : U256).toNat).toArray⟩ : ByteArray).size = 96 := by
    simp [ByteArray.size, bufferRead_length]
  rw [size_memoryWrite (by rw [hv, hg]; decide), hg]

omit hF in
theorem tinyCtorMem2_mod (code : ByteArray) : (tinyCtorMem2 code).size % 32 = 0 :=
  size_writeWord_mod (by rw [tinyCtorMemCopy_size]) _ _

omit hF in
/-- A copied argument word, still held after the free-pointer store. -/
theorem tinyCtorMem2_holdsArg {code : ByteArray} {w : U256} {off : Nat}
    (hsrc : Holds code (634 + off) (wordBytes w)) (hoff : off + 32 ≤ 96) :
    Holds (tinyCtorMem2 code) (192 + off) (wordBytes w) := by
  have h := holds_copy (a := (192 : U256)) (len := (96 : U256)) tinyCtorMem1_mod (by decide) hsrc
    (by rw [size_wordBytes]; exact hoff)
  exact h.writeWord (by rw [tinyCtorMemCopy_size]) _
    (.inr (by
      rw [show (64 : U256).toNat = 64 from rfl, show (192 : U256).toNat = 192 from rfl]
      omega))

omit hF in
/-- The word at 160 is never written: it is the zero of grown memory. -/
theorem tinyCtorMem2_holds160 (code : ByteArray) :
    Holds (tinyCtorMem2 code) 160 (wordBytes 0) := by
  have hg : (grow tinyCtorMem1 [((192 : U256), (96 : U256))]).size = 288 := by
    rw [size_grow tinyCtorMem1_mod (by decide)]; decide +kernel
  have h0 : Holds (grow tinyCtorMem1 [((192 : U256), (96 : U256))]) 160 (wordBytes 0) := by
    refine Holds.of_byteAtOrZero (by rw [hg, size_wordBytes]; decide) fun i hi => ?_
    rw [size_wordBytes] at hi
    rw [byteAtOrZero_wordBytes_zero i hi]
    unfold grow
    rw [byteAtOrZero_memoryExtend]
    exact byteAtOrZero_of_size_le (by
      have : tinyCtorMem1.size = 96 := by decide +kernel
      omega)
  have hv : (⟨(bufferRead code 634 (96 : U256).toNat).toArray⟩ : ByteArray).size = 96 := by
    simp [ByteArray.size, bufferRead_length]
  have h1 : Holds (tinyCtorMemCopy code) 160 (wordBytes 0) :=
    h0.memoryWrite_of_disjoint (by rw [hv, hg]; decide)
      (.inl (by rw [size_wordBytes]; decide))
  exact h1.writeWord (by rw [tinyCtorMemCopy_size]) _ (.inr (by decide))

omit hF in
theorem tinyCtorMask_eq (owner : Address) :
    bitwiseAnd owner.toU256 ((bitwiseShl (160 : U256) (1 : U256)) - (1 : U256)) = owner.toU256 :=
  by
  rw [show (bitwiseShl (160 : U256) (1 : U256)) - (1 : U256) = solcAddrMask by decide]
  exact tinyOwnerWord_clean ⟨owner, 0⟩

/-- The runtime returned by the initcode: the template with the four sites patched. -/
abbrev tinyCtorPatched (template : ByteArray) (o s : U256) : ByteArray :=
  writeWord (writeWord (writeWord (writeWord template ((186 : U256) + (0 : U256)) s)
    ((361 : U256) + (0 : U256)) s) ((72 : U256) + (0 : U256)) o) ((245 : U256) + (0 : U256)) o

omit hF in
theorem tinyCtorPatched_eq_runtime (words : String → U256) :
    tinyCtorPatched tinyImmutableBytecode (words "owner") (words "scale") =
      immutableLayout.runtime tinyImmutableBytecode words := by
  rw [Layout.runtime_eq_writeCascade Examples.TinyImmutable.Bytecode.immutableLayout_inBounds
    (by rw [tinyImmutableBytecode_size]; decide)]
  rfl

omit hF in
theorem tinyCtorPatched_size (o s : U256) :
    (tinyCtorPatched tinyImmutableBytecode o s).size = 432 := by
  have h1 := size_writeWord_of_le (T := tinyImmutableBytecode) (a := (186 : U256) + (0 : U256)) s
    (by rw [tinyImmutableBytecode_size]; decide)
  have h2 := size_writeWord_of_le (a := (361 : U256) + (0 : U256)) s
    (by rw [h1, tinyImmutableBytecode_size]; decide)
  have h3 := size_writeWord_of_le (a := (72 : U256) + (0 : U256)) o
    (by rw [h2, h1, tinyImmutableBytecode_size]; decide)
  have h4 := size_writeWord_of_le (a := (245 : U256) + (0 : U256)) o
    (by rw [h3, h2, h1, tinyImmutableBytecode_size]; decide)
  rw [tinyCtorPatched, h4, h3, h2, h1, tinyImmutableBytecode_size]

/-- With call value, the constructor reverts at its non-payable check. -/
theorem tinyInitcodeNonpayableRevert
    (hcode : msg.code = tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale)
    (hg : g ≤ msg.gas) (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  tinyImmutableInit_block_12 hF (by rd_ov)
    (tinyImmutableInit_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv)
      (RD.initState hcode hg))

/-- Without call value, the constructor decodes its arguments, stores `owner` and the chosen
    `scale` at 128 and 160, and returns the template patched with them. -/
theorem tinyInitcodeSuccess
    (hcode : msg.code = tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale)
    (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    RDret fork msg (startFrame msg state substate g) state
      (tinyCtorPatched tinyImmutableBytecode owner.toU256 (if useScale then scale else 0)) := by
  have hD : BitVec.ofNat 256
      (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale).size - 634 =
      (96 : U256) := by
    rw [tinyCtorCode_size]; decide
  have h15 := tinyImmutableInit_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState (state := state) (substate := substate) hcode hg)
  have h79 := tinyImmutableInit_block_15 hF (m19 := 192) (by rd_ov) (holds_writeWord rfl 64 192)
    h15
  simp only [tinyImmutableInit_block_15_stack, tinyImmutableInit_block_15_memory, hD] at h79
  -- the argument words, copied to 192, 224 and 256
  have hargs := holds_self (tinyCtorArgBytes owner scale useScale)
  have hO : Holds (tinyCtorArgBytes owner scale useScale) 0 (wordBytes owner.toU256) :=
    hargs.left.left
  have hS : Holds (tinyCtorArgBytes owner scale useScale) 32 (wordBytes scale) := by
    have h := hargs.left.right
    rwa [size_wordBytes] at h
  have hB : Holds (tinyCtorArgBytes owner scale useScale) 64 (wordBytes (boolWord useScale)) := by
    have h := hargs.right
    rwa [ByteArray.size_append, size_wordBytes, size_wordBytes] at h
  have hmO := tinyCtorMem2_holdsArg (tinyCtorCode_holdsArg hO) (by decide)
  have hmS := tinyCtorMem2_holdsArg (tinyCtorCode_holdsArg hS) (by decide)
  have hmB := tinyCtorMem2_holdsArg (tinyCtorCode_holdsArg hB) (by decide)
  have h97 := tinyImmutableInit_block_79_taken hF (by rd_ov) (by decide) h79
  have h119 := tinyImmutableInit_block_97_taken hF (by rd_ov) hmO
    (by rw [tinyCtorMask_eq, uInt256_eq_self]; decide) h97
  have h147 := tinyImmutableInit_block_119_taken hF (by rd_ov) hmS hmB
    (by cases useScale <;> decide) h119
  have h46 := tinyImmutableInit_block_147 hF (x6 := (46 : U256)) (by rd_ov)
    (Examples.TinyImmutable.CreationBytecode.jumpdest_code _ (t := 46) rfl rfl) h147
  rw [show (46 : U256).toNat = 46 from rfl] at h46
  have hmod2 :=
    tinyCtorMem2_mod (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale)
  -- the runtime template, copied to 0 and patched
  have hpatch : ∀ (M : ByteArray) (o s : U256), M.size % 32 = 0 →
      Holds (tinyCtorPatched (memoryWrite (grow M [((0 : U256), (432 : U256))]) 0
        ⟨(bufferRead (tinyImmutableCreationBytecode ++ tinyCtorTail owner scale useScale) 202
          432).toArray⟩) o s) 0 (tinyCtorPatched tinyImmutableBytecode o s) := by
    intro M o s hmod
    have h0 := holds_copy (a := (0 : U256)) (len := (432 : U256)) hmod (by decide)
      (tinyCtorCode_holdsRuntime (owner := owner) (scale := scale) (useScale := useScale))
      (by rw [tinyImmutableBytecode_size]; decide)
    have z0 := tinyImmutableBytecode_size
    have z1 := size_writeWord_of_le (T := tinyImmutableBytecode) (a := (186 : U256) + (0 : U256))
      s (by rw [z0]; decide)
    have z2 := size_writeWord_of_le (a := (361 : U256) + (0 : U256)) s (by rw [z1, z0]; decide)
    have z3 := size_writeWord_of_le (a := (72 : U256) + (0 : U256)) o
      (by rw [z2, z1, z0]; decide)
    have h1 := holds_writeWord_within s h0 (a := (186 : U256) + (0 : U256)) (by rw [z0]; decide)
    have h2 := holds_writeWord_within s h1 (a := (361 : U256) + (0 : U256))
      (by rw [z1, z0]; decide)
    have h3 := holds_writeWord_within o h2 (a := (72 : U256) + (0 : U256))
      (by rw [z2, z1, z0]; decide)
    have h4 := holds_writeWord_within o h3 (a := (245 : U256) + (0 : U256))
      (by rw [z3, z2, z1, z0]; decide)
    exact h4
  cases useScale
  · -- `useScale = false`: `scale` stays zero
    have h71 := tinyImmutableInit_block_46_taken hF (by rd_ov) (by decide) h46
    have h158 := tinyImmutableInit_block_71 hF (by rd_ov) h71
    simp only [tinyImmutableInit_block_46_taken_memory, tinyCtorMask_eq,
      tinyImmutableInit_block_71_stack] at h158
    exact tinyImmutableInit_block_158 hF (by rd_ov)
      (holds_writeWord hmod2 128 owner.toU256)
      ((tinyCtorMem2_holds160 _).writeWord hmod2 _ (.inr (by decide)))
      (hpatch _ _ _ (size_writeWord_mod hmod2 _ _)) (tinyCtorPatched_size _ _) h158
  · -- `useScale = true`: `scale` is stored at 160
    have h66 := tinyImmutableInit_block_46_fallthrough hF (by rd_ov) (by decide) h46
    have h71 := tinyImmutableInit_block_66 hF (by rd_ov) h66
    have h158 := tinyImmutableInit_block_71 hF (by rd_ov) h71
    simp only [tinyImmutableInit_block_46_fallthrough_memory, tinyImmutableInit_block_66_memory,
      tinyCtorMask_eq, tinyImmutableInit_block_71_stack] at h158
    have hmod3 := size_writeWord_mod hmod2 128 owner.toU256
    exact tinyImmutableInit_block_158 hF (by rd_ov)
      ((holds_writeWord hmod2 128 owner.toU256).writeWord hmod3 _
        (.inl (by rw [size_wordBytes]; decide)))
      (holds_writeWord hmod3 160 scale)
      (hpatch _ _ _ (size_writeWord_mod hmod3 _ _)) (tinyCtorPatched_size _ _) h158

end Runs

/-! ## Constructor refinement -/

/-- The patched runtime is the deployed runtime of the constructor's final immutables. -/
theorem tinyCtorPatched_eq_deployed (owner : Address) (scale : U256) (useScale : Bool) :
    tinyCtorPatched tinyImmutableBytecode owner.toU256 (if useScale then scale else 0) =
      immutableLayout.deployed tinyImmutableBytecode (tinyCtorFinalImms owner scale useScale) := by
  rw [← wordsOf_tinyCtorFinalImms_owner owner scale useScale,
    ← wordsOf_tinyCtorFinalImms_scale owner scale useScale]
  exact tinyCtorPatched_eq_runtime _

/-- **The initcode refines the constructor**, at every supported fork, at the meter `Nat`: the
    returned runtime is the template patched with the constructor's final immutables. -/
theorem tinyImmutableConstructorCorrect :
    typedConstructorRefinementNat config tinyImmutableInitcode contract
      (immutableLayout.deployed tinyImmutableBytecode) := by
  intro fork hF msg state substate g held args d hdeploy hcode _ _
  obtain ⟨owner, scale, useScale, rfl, rfl⟩ := tinyCtorDeployment_shape hdeploy
  have hg : g ≤ msg.gas := held
  by_cases hwv : msg.value = 0
  · rcases RDend.xi (held := held) (tinyInitcodeSuccess hF (state := state)
        (substate := substate) hcode hg hwv) with hu | ⟨r, hr, herr, hout, hst⟩
    · exact .unconstrained hu
    · exact .execution (tinySteleCtorExecSuccess _ owner scale useScale hwv)
        (.success hr herr rfl (stateEquiv_of_dropReads hst)
          (hout.trans (tinyCtorPatched_eq_deployed owner scale useScale)))
        (tinyCtorFinalImms_fit owner scale useScale)
  · rcases RDend.xi (held := held) (tinyInitcodeNonpayableRevert hF (state := state)
        (substate := substate) hcode hg hwv) with hu | ⟨r, hr, herr⟩
    · exact .unconstrained hu
    · exact .execution (tinySteleCtorExecReverts_nonpayable _ owner scale useScale hwv)
        (.revert hr herr rfl) trivial

end TinyImmutable
