import Examples.Truth.Bytecode
import Examples.Truth.Selectors
import Examples.Truth.Spec
import Examples.CtorTruth.Initcode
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
shown to refine the Stele spec through the generic `Reasoning` library.  The bytecode runs are `RD`
cursors stepped instruction by instruction; each decode fact is evaluated at Dencun and lifted to
the run's fork (`op_at`).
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

/-! ## The bytecode runs -/

section Runs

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
  solcGuardCallvalueNonzeroRevert (truthPrologue hF hcode hg) hwv (wC := 1) (ctgt := 14)
    (by decide) (op_at hF) (by decide +kernel) (op_at hF) (op_at hF) (op_at hF) (op_at hF)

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
  let ⟨_, h⟩ := truthGuardPassed hF (state := state) (substate := substate) hcode hg hwv
  solcCalldataShortRevert h hsz (wR := 1) (rtgt := 38) (op_at hF) (by decide +kernel) (op_at hF)
    (op_at hF) (by decide) (op_at hF) (by decide +kernel) (op_at hF) (op_at hF) (by jump_dest)
    (op_at hF) (op_at hF) (op_at hF)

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

/-- A wrong selector: the arm is not taken and the fallthrough reverts. -/
theorem truthNoMatchRevert (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := truthAtArm hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  (h.selectorArmNotTaken (sw := 4) (tw := 1) (sel := 0x9e9f51d2) (tgt := 42) (op_at hF)
      (op_at hF) (by decide) (by decide +kernel) (op_at hF) (op_at hF) (by decide)
      (by decide +kernel) (op_at hF) (by rw [truthSelectorEq msg hsz, hmatch]; rfl) (by rd_ov)
    |>.jumpdest (op_at hF)).revertStub (op_at hF) (op_at hF) (op_at hF) (by rd_ov)

/-- The matching selector: `truth()` returns the word `1`, the state untouched. -/
theorem truthSuccess (hcode : msg.code = truthBytecode) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (hmatch : ((⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ : ByteArray) == msg.data.extract 0 4) = true) :
    RDret fork msg (startFrame msg state substate g) state (wordBytes 1) := by
  obtain ⟨_, h⟩ := truthAtArm hF (state := state) (substate := substate) hcode hg hwv hsz hsize
  have hb := h.selectorArmTaken (sw := 4) (tw := 1) (sel := 0x9e9f51d2) (tgt := 42) (op_at hF)
    (op_at hF) (by decide) (by decide +kernel) (op_at hF) (op_at hF) (by decide)
    (by decide +kernel) (op_at hF)
    (by rw [truthSelectorEq msg hsz, hmatch]; decide) (by jump_dest) (by rd_ov)
  -- `truth()`: abi-encode `true` through solc's helpers, store it at the free pointer, return it
  have hr := hb
    |>.jumpdest (op_at hF)
    |>.push1 48 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.push1 68 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.push0 (op_at hF) (by rd_ov)
    |>.push1 1 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.swap1 (op_at hF)
    |>.pop (op_at hF)
    |>.swap1 (op_at hF)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.push1 64 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.mloadHolds (op_at hF) solcFreePtrMem_holds64
    |>.push1 59 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.swap2 (op_at hF)
    |>.swap1 (op_at hF)
    |>.push1 100 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.push0 (op_at hF) (by rd_ov)
    |>.push1 32 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.dup3 (op_at hF) (by rd_ov)
    |>.add (op_at hF)
    |>.swap1 (op_at hF)
    |>.pop (op_at hF)
    |>.push1 117 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.push0 (op_at hF) (by rd_ov)
    |>.dup4 (op_at hF) (by rd_ov)
    |>.add (op_at hF)
    |>.dup5 (op_at hF) (by rd_ov)
    |>.push1 87 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.push1 94 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.dup2 (op_at hF) (by rd_ov)
    |>.push1 76 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.push0 (op_at hF) (by rd_ov)
    |>.dup2 (op_at hF) (by rd_ov)
    |>.iszero (op_at hF)
    |>.iszero (op_at hF)
    |>.swap1 (op_at hF)
    |>.pop (op_at hF)
    |>.swap2 (op_at hF)
    |>.swap1 (op_at hF)
    |>.pop (op_at hF)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.dup3 (op_at hF) (by rd_ov)
    |>.mstoreW (op_at hF)
    |>.pop (op_at hF)
    |>.pop (op_at hF)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.swap3 (op_at hF)
    |>.swap2 (op_at hF)
    |>.pop (op_at hF)
    |>.pop (op_at hF)
    |>.jump (op_at hF) (by jump_dest)
    |>.jumpdest (op_at hF)
    |>.push1 64 (op_at hF) (by decide +kernel) (by rd_ov)
  -- the stored word is `isZero (isZero 1) = 1` at `128 + 0`: the return memory of `1`
  have hmem : writeWord solcFreePtrMem (128 + 0) (isZero (isZero 1)) = solcReturnMem 1 := by
    rw [solcReturnMem]; rfl
  rw [hmem] at hr
  exact hr
    |>.mloadHolds (op_at hF) (solcReturnMem_holds64 1)
    |>.dup1 (op_at hF) (by rd_ov)
    |>.swap2 (op_at hF)
    |>.sub (op_at hF)
    |>.swap1 (op_at hF)
    |>.retHolds (op_at hF) (solcReturnMem_holds128 1) (by decide +kernel)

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

/-- The initcode stores the free pointer, copies the runtime code to memory and returns it. -/
theorem truthInitcodeRun (hF : Fork.dencun ≤ fork) {msg : Message fork}
    {state : TransactionState} {substate : Substate} {g : Nat}
    (hcode : msg.code = ctorTruthInitcode) (hg : g ≤ msg.gas) :
    RDret fork msg (startFrame msg state substate g) state truthBytecode :=
  RD.initState (state := state) (substate := substate) hcode hg
    |>.push1 128 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.push1 64 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.mstoreW (op_at hF)
    |>.push1 123 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.dup1 (op_at hF) (by rd_ov)
    |>.push1 15 (op_at hF) (by decide +kernel) (by rd_ov)
    |>.push0 (op_at hF) (by rd_ov)
    |>.codecopy _ _ (op_at hF) rfl rfl
    |>.push0 (op_at hF) (by rd_ov)
    |>.retHolds (op_at hF)
      (Reasoning.VyperImmutables.holds_copy (off := 0) (by decide +kernel) (by decide) truthInitcode_holds15
        (by decide +kernel))
      (by decide +kernel)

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
