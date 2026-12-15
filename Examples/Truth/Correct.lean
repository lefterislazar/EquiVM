import Examples.Truth.Bytecode
import Examples.Truth.RuntimeBlocks_001
import Examples.Truth.Selectors
import Examples.Truth.Spec
import Examples.CtorTruth.Bytecode
import Examples.CtorTruth.Selectors
import Examples.CtorTruth.Initcode
import Examples.CtorTruth.CreationBlocks
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Stepping
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Constructor

variable {fork : Ethereum.Fork}

-- Concrete decoder facts must reduce the empty padding of a complete PUSH operand.
set_option allowUnsafeReducibility true in
attribute [local semireducible] ByteArray.zeroes

/-!
# Truth — runtime-equivalence proof for `truth()`

Every call (`callvalue ≠ 0`, short calldata, wrong selector, and the `truth()` success path)
is shown equivalent to the Stele spec via the generic `Reasoning` library. The selector fact in
`Bytecode.lean` is proved by kernel reduction; the EVM traces chain the generated block summaries.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 10000

/-! ## 4. Truth-specific Stele-side facts -/

/-- Single-selector dispatch bundle (via `truthSelectorBytes`): `.eq` is the 4-byte calldata-prefix
    comparison, `.none_short` / `.none_nomatch` the no-dispatch cases. -/
theorem truthDispatch :
    SingleSelectorDispatch truthContract truthTransition ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ :=
  singleSelectorDispatch rfl rfl truthSelectorBytes rfl

/-- `truthContract` has exactly one transition, so any successful dispatch yields it. -/
theorem truthDispatch_unique {cd : ByteArray} {t : TransitionDecl}
    (h : dispatchMsg truthContract cd = some t) : t = truthTransition :=
  dispatch_unique rfl rfl h


/-- With zero call value, the Stele body returns `true`: `require(callvalue == 0)` passes and
    `return true` yields `(.bool true)` with the frame/EVM-state unchanged. -/
theorem truthBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork truthConfig truthContract evm locals truthTransition.body
      (.returned { contract := truthContract, locals := locals } evm (some [(.bool true)])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by simp only [evalExpr?]; rfl)


/-! ## 5. The Ξ traces (per scenario)

Each trace chains the block summaries generated from the runtime bytecode
(`RuntimeBlocks_001.lean`, `scripts/scaffold.py blocks`); their instruction decodes come from the
kernel-checked disassembly in `Bytecode.lean`. -/

open truthBlocks in
/-- The EVM trace for `callvalue ≠ 0`: the non-payable guard falls through to the revert stub. -/
theorem truthX_callvalue_ne
    {σ A I} {g : Sat256}
    (hcode : I.code = truthBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork truthBytecode g (initState σ g A I) := by
  have r0 : RD fork truthBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact truth_block_11 (by rd_stack) (truth_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

/-! ### Selector decode: the EVM `CALLDATALOAD; PUSH 0xe0; SHR` selector
    vs `calldata.extract 0 4` — a generic instance of `evmSelectorDecode`. -/

/-- The EVM selector check `eq(0x9e9f51d2, SHR(calldata,224))` agrees with the dispatcher's
    4-byte compare `0x9e9f51d2 == calldata.extract 0 4`. -/
theorem truthEvmSelector {cd : ByteArray} (hsz : 4 ≤ cd.size) :
    UInt256.eq ⟨2661241298⟩
        (UInt256.shiftRight (uInt256OfByteArray (cd.readBytes 0 32)) ⟨224⟩)
      = if ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == cd.extract 0 4) then ⟨1⟩ else ⟨0⟩ :=
  evmSelectorDecode hsz 0x9e 0x9f 0x51 0xd2 ⟨2661241298⟩ (by decide)

/-- Decoding `truth()`'s (empty) argument list always succeeds with the empty store. -/
theorem truthDecode_empty {I : Ethereum.ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (truthTransition.params.map Param.name)
      (transitionSignature truthTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

open truthBlocks in
/-- Dispatcher trace for `callvalue = 0 ∧ calldatasize < 4`: the size test jumps to the revert
    stub at `0x26`. -/
theorem truthX_cvz_short
    {σ A I} {g : Sat256}
    (hcode : I.code = truthBytecode) (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    RDrev fork truthBytecode g (initState σ g A I) := by
  have r0 : RD fork truthBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := truth_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := truth_block_14_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1
  exact truth_block_38 (by rd_stack) r2

open truthBlocks in
/-- **calldatasize ≥ 4, wrong selector**: the dispatcher decodes and compares the selector
    (`EQ = 0` via `truthEvmSelector`) and falls through to the revert stub at `0x26`. -/
theorem truthX_cvz_revertB
    {σ A I} {g : Sat256}
    (hcode : I.code = truthBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < Ethereum.UInt256.size)
    (hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == I.calldata.extract 0 4) = false) :
    RDrev fork truthBytecode g (initState σ g A I) := by
  have r0 : RD fork truthBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := truth_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := truth_block_14_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1
  have r3 := truth_block_23_fallthrough (by rd_stack)
    (by erw [truthEvmSelector hsz]; simp [hmatch]; rfl) r2
  exact truth_block_38 (by rd_stack) r3

open truthBlocks in
/-- **The `truth()` success trace**.  With zero call value, ≥4-byte calldata and the matching
    selector, the dispatcher jumps into `truth()`, which stores the free pointer and the bool `1`
    in memory and `RETURN`s the 32-byte word `1`.  Accounts `σ` are preserved (no `SSTORE`). -/
theorem truthX_cvz_success {σ A I} {g : Sat256}
    (hcode : I.code = truthBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < Ethereum.UInt256.size)
    (hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    RDret fork truthBytecode g (initState σ g A I) σ (UInt256.toByteArray ⟨1⟩) := by
  -- dispatcher: guard, size test, selector match into the body at pc 42
  have r0 : RD fork truthBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := truth_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  have r2 := truth_block_14_fallthrough (by rd_stack) (lt_four_eq_zero_of_ge hsz hsize) r1
  have r3 := truth_block_23_taken (by rd_stack)
    (by erw [truthEvmSelector hsz, ite_eq_left hmatch]; decide) r2
  -- body: `return true`, abi-encoded through the solc helpers, then `RETURN`
  have r4 := truth_block_42 (by rd_stack) r3
  have r5 := truth_block_68 (by rd_stack) (by jump_dest) r4
  have r6 := truth_block_48 (by rd_stack) r5
  have r7 := truth_block_100 (by rd_stack) r6
  have r8 := truth_block_87 (by rd_stack) r7
  have r9 := truth_block_76 (by rd_stack) (by jump_dest) r8
  have r10 := truth_block_94 (by rd_stack) (by jump_dest) r9
  have r11 := truth_block_117 (by rd_stack) (by jump_dest) r10
  have r12 := truth_block_59 (by rd_stack) r11
  -- the free pointer is 128 before and after the return word is written at 128
  have hp : memLoad (UInt256.ofNat 64) (truth_block_0_taken_memory (mem := ByteArray.empty))
      = ⟨128⟩ := by decide +kernel
  have hm : truth_block_94_memory (mem := truth_block_0_taken_memory (mem := ByteArray.empty))
      (x0 := UInt256.isZero (UInt256.isZero (UInt256.ofNat 1)))
      (x2 := memLoad (UInt256.ofNat 64) (truth_block_0_taken_memory (mem := ByteArray.empty)) + ⟨0⟩)
      = solcReturnMem ⟨1⟩ := by
    rw [hp]; rfl
  have hq : memLoad (UInt256.ofNat 64) (solcReturnMem ⟨1⟩) = ⟨128⟩ := by decide +kernel
  rw [hm, hq, hp] at r12
  rw [← solcReturnMem_read128]
  exact r12

theorem truthReEquiv_callvalueZero
    {σ A I} {g : Sat256}
    (hcode : I.code = truthBytecode) (hsize : I.calldata.size < Ethereum.UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) :
    runtimeRefinementFor fork truthConfig truthContract σ
      g.toUInt256 A I := by
  by_cases hsz : I.calldata.size < 4
  · -- short calldata ⇒ EVM reverts, Stele fails to dispatch
    exact (truthX_cvz_short hcode hwv hsz).reEquivNoDispatch hcode (truthDispatch.none_short hsz)
  · rw [not_lt] at hsz
    by_cases hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == I.calldata.extract 0 4) = true
    · -- matching selector → `truth()` runs and returns `true`
      have hd : dispatchMsg truthContract I.calldata = some truthTransition := by
        rw [truthDispatch.eq, if_pos hmatch]
      exact (truthX_cvz_success hcode hwv hsz hsize hmatch).reEquivExecution hcode hd
        (truthDecode_empty hsz)
        (truthBodyReturns (initState σ g A I) ∅
          (by simp only [initState]; exact hwv))
        (returnEquiv_of_encode boolTrueReturnEncoding)
    · -- wrong selector → EVM reverts at `0x26`, Stele fails to dispatch
      rw [Bool.not_eq_true] at hmatch
      exact (truthX_cvz_revertB hcode hwv hsz hsize hmatch).reEquivNoDispatch hcode
        (truthDispatch.none_nomatch hmatch)

/-! ## 6. The correctness statement -/

/-- The runtime bytecode refines the Stele specification, for every initial state. -/
theorem truthCorrect :
    runtimeRefinement truthConfig truthBytecode truthContract := by
  refine ⟨fun fork _hfork σ g A I hcode hsize => ?_⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  · exact truthReEquiv_callvalueZero (g := Sat256.ofUInt256 g) hcode hsize hwv
  · -- callvalue ≠ 0: the non-payable guard reverts; the generic helper handles the Stele coupling
    exact (truthX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivNonPayable hcode rfl rfl
      fun _ca => bodyReverts_nonPayable (by simp only [initState]; exact hwv)

/-! ## 7. Constructor and full-contract equivalence -/

def truthInitReturnMem : ByteArray :=
  truthBytecode.write 0 solcFreePtrMem 0 123

theorem truthRuntime_size : truthBytecode.size = 123 := by
  decide +kernel

theorem truthRuntime_extract_all :
    truthBytecode.extract 0 123 = truthBytecode := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by decide +kernel)

theorem truthInitcode_runtime_window :
    ctorTruthInitcode.extract 15 (15 + 123) = truthBytecode := by
  decide +kernel

theorem truthInitcode_codecopy_mem :
    ctorTruthInitcode.write 15 solcFreePtrMem 0 123 = truthInitReturnMem := by
  unfold truthInitReturnMem
  apply ByteArray.ext
  rw [write0_data_from ctorTruthInitcode solcFreePtrMem 15 123 (by decide) (by decide +kernel)]
  rw [write0_data truthBytecode solcFreePtrMem 123 (by decide)
    (by rw [truthRuntime_size])]
  have hwindow :
      ctorTruthInitcode.data.extract 15 (15 + 123) =
        truthBytecode.data.extract 0 123 := by
    have h1 := congrArg ByteArray.data truthInitcode_runtime_window
    have h2 := congrArg ByteArray.data truthRuntime_extract_all
    simpa [ByteArray.data_extract] using h1.trans h2.symm
  rw [hwindow]

theorem truthFinal_read :
    truthInitReturnMem.readWithPadding 0 123 = truthBytecode := by
  unfold truthInitReturnMem
  rw [write0_read_back_gen truthBytecode solcFreePtrMem 123
    (by decide) (by rw [truthRuntime_size]) (by decide)]
  exact truthRuntime_extract_all

open ctorTruthCreationBlocks in
/-- The initcode is one block: store the free pointer, `CODECOPY` the runtime to memory 0 and
    `RETURN` it.  The generated summary runs the code followed by any `tail`; here `tail` is
    empty. -/
theorem truthInitcodeRun {σ A I} {g : Sat256}
    (hcode : I.code = ctorTruthInitcode) :
    RDret fork ctorTruthInitcode g
      (initState σ g A I) σ
      truthBytecode := by
  have hcode' : I.code = ctorTruthCreationBytecode ++ ByteArray.empty := by
    rw [ByteArray.append_empty]; exact hcode
  have r0 : RD fork (ctorTruthCreationBytecode ++ ByteArray.empty) I g (initState σ g A I) ⟨0⟩ []
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode'
  have r := ctorTruthCreation_block_0 (by rd_stack) r0
  rw [ByteArray.append_empty] at r
  change RDret fork ctorTruthInitcode g _ σ
    ((ctorTruthInitcode.write 15 solcFreePtrMem 0 123).readWithPadding 0 123) at r
  rwa [truthInitcode_codecopy_mem, truthFinal_read] at r

/-- The creation/initcode bytecode refines the Stele constructor specification. -/
theorem truthConstructorCorrect :
    typedConstructorRefinement truthConfig ctorTruthInitcode truthContract (fun _ => truthBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl (fun hcode => truthInitcodeRun hcode)

/-- The full contract equivalence combines constructor/initcode and runtime equivalence. -/
theorem truthContractCorrect :
    contractRefinement truthConfig ctorTruthInitcode truthContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl (fun hcode => truthInitcodeRun hcode) truthCorrect
