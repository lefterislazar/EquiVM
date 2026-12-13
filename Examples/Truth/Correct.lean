import Examples.Truth.Bytecode
import Examples.Truth.RuntimeBlocks
import Examples.Truth.Selectors
import Examples.Truth.Spec
import Examples.CtorTruth.Initcode
import Examples.CtorTruth.InitcodeBlocks
import Reasoning.ABI
import Reasoning.Dispatch
import Reasoning.SteleBody
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.Reach
import Reasoning.Constructor
import Reasoning.VyperImmutables

/-!
# Truth — refinement proof for `truth()`

Every call (`callvalue ≠ 0`, short call data, wrong selector, and the `truth()` success path) is
shown to refine the Stele spec through the generic `Reasoning` library.  The bytecode runs compose
the generated block summaries of `RuntimeBlocks.lean`, whose decode facts come from the
disassembly in `Bytecode.lean`.
-/

namespace Examples.Truth

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Stele-side facts -/

/-- The single-selector dispatch bundle, from `truthSelectorBytes`. -/
theorem truthDispatch :
    SingleSelectorDispatch truthContract truthTransition ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ :=
  singleSelectorDispatch rfl rfl truthSelectorBytes rfl

/-- With zero call value, the body returns `true`, leaving the frame as it was. -/
theorem truthBodyReturns {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {imms : Store} (evm : Evm fork Meter) (locals : Store) (h : evm.message.value = 0) :
    ExecTransitionBody fork truthConfig truthContract evm locals truthTransition.body
      (.returned { contract := truthContract, locals := locals, immutables := imms } evm
        (some [(.bool true)]))
      imms :=
  ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by simp [evalExpr?]; rfl)

/-- The arm's `EQ` against the selector word is Stele's 4-byte comparison. -/
theorem truthSelectorEq (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (0x9e9f51d2 : U256) (solcSelectorWord msg) =
      if ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩) rfl

/-! ## The bytecode runs

The runs compose the generated block summaries of `RuntimeBlocks.lean`
(`scripts/generate_rd_blocks.py`), from the frame the message starts with. -/

section Runs

open RuntimeBlocks

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat}
include hF

/-- The dispatcher's prologue, up to the callvalue guard's push. -/
theorem truthPrologue (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas) :
    RD fork truthBytecode msg g (startFrame msg state substate g) 8 [isZero msg.value, msg.value]
      solcFreePtrMem .empty state 26 :=
  solcGuardPrologueRD hcode hg (op_at hF) (by decide +kernel) (op_at hF) (by decide +kernel)
    (op_at hF) (op_at hF) (op_at hF) (op_at hF)

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem truthCallvalueRevert (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  truth_block_11 hF (by rd_ov)
    (truth_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv) (RD.initState hcode hg))

/-- `callvalue = 0`: the guard jumps to pc 14, the free pointer stored. -/
theorem truthGuard (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork truthBytecode msg g (startFrame msg state substate g) 14 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, truth_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState hcode hg)⟩

/-- `callvalue = 0`: through the guard to the dispatcher body at pc 16. -/
theorem truthGuardPassed (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) :
    ∃ C, RD fork truthBytecode msg g (startFrame msg state substate g) 16 [] solcFreePtrMem
      .empty state C :=
  solcGuardCallvalueZero (truthPrologue hF hcode hg) hwv (wC := 1) (ctgt := 14) (by decide)
    (op_at hF) (by decide +kernel) (op_at hF) (op_at hF) (op_at hF) (by jump_dest)

/-- Call data shorter than a selector: the size check reverts. -/
theorem truthShortRevert (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := truthGuard hF (state := state) (substate := substate) hcode hg hwv
  truth_block_38 hF (by rd_ov) (truth_block_14_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

omit hF in
/-- The dispatcher prefix, as solc lays it out, at Dencun. -/
theorem truthPrefix : solcDispatchPrefixWellFormed .dencun truthBytecode 28 := by
  solc_dispatch_prefix

/-- `callvalue = 0` with a selector: the selector word on the stack at the arm (pc 28). -/
theorem truthAtArm (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas) (hwv : msg.value = 0)
    (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork truthBytecode msg g (startFrame msg state substate g) 28
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  solcDispatchReachSelector hcode hg hwv hsz hsize (truthPrefix.mono hF) (by jump_dest)

/-- `callvalue = 0` with a selector: past the size check, at the selector load (pc 23). -/
theorem truthAtSelector (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork truthBytecode msg g (startFrame msg state substate g) 23 [] solcFreePtrMem
      .empty state C :=
  let ⟨_, h⟩ := truthGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, truth_block_14_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

/-- A wrong selector: the arm is not taken and the fallthrough reverts. -/
theorem truthNoMatchRevert (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := truthAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  truth_block_38 hF (by rd_ov)
    (truth_block_23_fallthrough hF (by rd_ov)
      ((truthSelectorEq msg hsz).trans (by rw [hmatch]; rfl)) h)

omit hF in
/-- The memory `truth()` returns from: the word `1` at the free pointer `128`. -/
theorem truthReturnMem :
    writeWord (writeWord .empty 64 128) (128 + 0) (isZero (isZero 1)) = solcReturnMem 1 := by
  rw [solcReturnMem]; rfl

/-- The matching selector: `truth()` returns the word `1`, the state untouched. -/
theorem truthSuccess (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    RDret fork msg (startFrame msg state substate g) state (wordBytes 1) := by
  obtain ⟨_, h23⟩ := truthAtSelector hF (state := state) (substate := substate) hcode hg hwv hsz
    hsize
  -- the arm jumps to `truth()`, which abi-encodes `true` through solc's helpers, stores it at the
  -- free pointer and returns it
  have h42 := truth_block_23_taken hF (by rd_ov)
    (ne_of_eq_of_ne (truthSelectorEq msg hsz) (by rw [hmatch]; decide)) h23
  have h68 := truth_block_42 hF (by rd_ov) h42
  have h48 := truth_block_68 hF (by rd_ov) (by jump_dest) h68
  have h100 := truth_block_48 hF (by rd_ov) solcFreePtrMem_holds64 h48
  have h87 := truth_block_100 hF (by rd_ov) h100
  have h76 := truth_block_87 hF (by rd_ov) h87
  have h94 := truth_block_76 hF (by rd_ov) (by jump_dest) h76
  have h117 := truth_block_94 hF (by rd_ov) (by jump_dest) h94
  have h59 := truth_block_117 hF (by jump_dest) h117
  have h64 : Holds (writeWord (writeWord .empty 64 128) (128 + 0) (isZero (isZero 1))) 64
      (wordBytes 128) := truthReturnMem ▸ solcReturnMem_holds64 1
  have h128 : Holds (writeWord (writeWord .empty 64 128) (128 + 0) (isZero (isZero 1))) 128
      (wordBytes 1) := truthReturnMem ▸ solcReturnMem_holds128 1
  exact truth_block_59 hF (by rd_ov) h64 h128 (by decide +kernel) h59

end Runs

/-! ## Refinement -/

/-- Every message to `truthBytecode` at the meter `Nat` refines the spec. -/
theorem truthReEquiv {msg : Message fork} {state : TransactionState} {substate : Substate}
    {g : Nat} {held : GasMeter.gasHeld g ≤ msg.gas} (hF : Fork.dencun ≤ fork)
    (hcode : msg.code = truthBytecode) (hsize : msg.data.size < 2 ^ 256) :
    runtimeRefinementFor fork truthConfig truthContract msg state substate g held := by
  have hg : g ≤ msg.gas := held
  by_cases hwv : msg.value = 0
  · by_cases hsz : msg.data.size < 4
    · exact (truthShortRevert hF hcode hg hwv hsz).reEquivNoDispatch
        (truthDispatch.none_short hsz)
    · rw [Nat.not_lt] at hsz
      cases hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4)
      · exact (truthNoMatchRevert hF hcode hg hwv hsz hsize hmatch).reEquivNoDispatch
          (truthDispatch.none_nomatch hmatch)
      · have hd : dispatchMsg truthContract msg.data = some truthTransition := by
          rw [truthDispatch.eq, hmatch]; rfl
        exact (truthSuccess hF hcode hg hwv hsz hsize hmatch).reEquivExecution hd
          (decodeCalldata_empty_ok hsz)
          (truthBodyReturns _ ∅ hwv)
          (returnEquiv_of_encode boolTrueReturnEncoding)
  · exact (truthCallvalueRevert hF hcode hg hwv).reEquivNonPayable (htr := rfl)
      (hbody := fun _ => bodyReverts_nonPayable hwv)

/-- **The runtime bytecode refines the spec**, at every supported fork, at the meter `Nat`. -/
theorem truthCorrect : runtimeRefinementNat truthConfig truthBytecode truthContract :=
  runtimeRefinementNatOn.intro fun _ hfork _ _ _ _ _ hcode hsize =>
    truthReEquiv hfork hcode hsize

/-! ## Constructor -/

/-- The runtime code sits in the initcode at offset 15. -/
theorem truthInitcode_holds15 : Holds ctorTruthInitcode 15 truthBytecode :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The initcode stores the free pointer, copies the runtime code to memory and returns it
    (the generated summary of its first block, `InitcodeBlocks.lean`). -/
theorem truthInitcodeRun (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hcode : msg.code = ctorTruthInitcode) (hg : g ≤ msg.gas) :
    RDret fork msg (startFrame msg state substate g) state truthBytecode :=
  Examples.CtorTruth.InitcodeBlocks.ctorTruthInit_block_0 hF (by rd_ov)
    (Reasoning.VyperImmutables.holds_copy (off := 0) (by decide +kernel) (by decide)
      truthInitcode_holds15 (by decide +kernel))
    (by decide +kernel) (RD.initState (state := state) (substate := substate) hcode hg)

/-- The initcode refines the (empty) constructor. -/
theorem truthConstructorCorrect :
    typedConstructorRefinementNat truthConfig ctorTruthInitcode truthContract
      (fun _ => truthBytecode) :=
  emptyConstructorCorrect_of_RDret rfl rfl rfl
    fun _ _ _ _ hfork hcode hg => truthInitcodeRun hfork hcode hg

/-- **Whole-contract refinement** at the meter `Nat`: the constructor, and the runtime code it
    deploys. -/
theorem truthContractCorrect : contractRefinementNat truthConfig ctorTruthInitcode truthContract :=
  emptyContractCorrect_of_RDret rfl rfl rfl
    (fun _ _ _ _ hfork hcode hg => truthInitcodeRun hfork hcode hg) truthCorrect

end Examples.Truth
