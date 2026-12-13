import Stele.Refine
import Reasoning.Reach

/-!
# Dispatch — generic Stele `dispatchMsg` facts

`dispatchMsg` (the trusted Stele dispatcher) maps each transition to its 4-byte keccak selector and
returns the first whose selector matches the calldata prefix.  Everything here is contract-agnostic:

- **Multi-selector dispatch**: `dispatchList`, the pure list-recursive form of `dispatchMsg`, plus
  the bridge and list-walking lemmas that handle a contract with any number of functions;
- **Single-transition instances** (`contract.transitions = [transition]`): `dispatchMsg` reduces
  to a 4-byte calldata-prefix compare, instantiated per contract with its `transitions = [t]`
  proof (`rfl`) and its selector fact, bundled in `SingleSelectorDispatch`;
- **`Reasoning.Reach` bridges** (`RDret`/`RDrev.reEquiv*`): package the runtime-equivalence
  coupling, e.g. `RDrev.reEquivNonPayable` for the whole `callvalue ≠ 0` branch.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm
open EthLib.Cryptography.Hash.Exports (keccak256)

namespace Reasoning.Theory

variable {contract : ContractDecl} {transition : TransitionDecl} {selBytes : ByteArray}

/-- `ByteArray` `==` reflects equality of sizes. -/
theorem byteArray_size_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a.size = b.size := by
  rw [eq_of_beq h]

/-- `ByteArray` `==` reflects equality. -/
theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b :=
  eq_of_beq h

/-! ## Generic multi-selector dispatch

`dispatchMsg` (the trusted Stele dispatcher) maps each transition to its 4-byte keccak selector and
returns the first whose selector matches the calldata prefix.  `dispatchList` is its pure
list-recursive form and `dispatchMsg_eq_dispatchList` bridges the two, after which a contract with
*any* number of functions is handled by walking the list with `dispatchList_cons` / `dispatchList_nil`
and the per-transition selector facts.  The single-transition lemmas below are the `n = 1`
instances. -/

/-- The 4-byte function selector of a transition, `keccak(signature)[0:4]`. -/
def selectorOf (t : TransitionDecl) : ByteArray :=
  (keccak256 (String.toByteArray (transitionSigStr t))).extract 0 4

/-- Pure list form of `dispatchMsg`: the first transition whose selector matches `cd`'s 4-byte
    prefix, scanning in order. -/
def dispatchList : List TransitionDecl → ByteArray → Option TransitionDecl
  | [],      _  => none
  | t :: ts, cd => if selectorOf t == cd.extract 0 4 then some t else dispatchList ts cd

@[simp] theorem dispatchList_nil (cd : ByteArray) : dispatchList [] cd = none := rfl

theorem dispatchList_cons (t : TransitionDecl) (ts : List TransitionDecl) (cd : ByteArray) :
    dispatchList (t :: ts) cd =
      if selectorOf t == cd.extract 0 4 then some t else dispatchList ts cd := rfl

/-- `selectorDispatchMsg` agrees with its pure list form. -/
theorem selectorDispatchMsg_eq_dispatchList (contract : ContractDecl) (cd : ByteArray) :
    selectorDispatchMsg contract cd = dispatchList contract.transitions cd := by
  simp only [selectorDispatchMsg]
  generalize contract.transitions = ts
  induction ts with
  | nil => simp [dispatchList]
  | cons t ts ih =>
    simp only [List.map_cons, List.find?_cons, Prod.map, id_eq, Function.comp_apply]
    rw [dispatchList_cons, selectorOf]
    by_cases hb : ((keccak256 (String.toByteArray (transitionSigStr t))).extract 0 4
        == cd.extract 0 4) = true
    · rw [if_pos hb]; simp only [hb]
    · rw [if_neg hb]; simp only [Bool.not_eq_true] at hb; simp only [hb]; exact ih

/-- `dispatchMsg` agrees with its pure list form for contracts with no receive/fallback — the bridge
    that lets the single-selector lemmas (and any example's N-way dispatch) reason about
    `dispatchList`. -/
theorem dispatchMsg_eq_dispatchList (contract : ContractDecl) (cd : ByteArray)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    dispatchMsg contract cd = dispatchList contract.transitions cd := by
  rw [dispatchMsg, selectorDispatchMsg_eq_dispatchList contract cd]
  cases dispatchList contract.transitions cd <;> simp [receiveDispatchMsg, hreceive, hfallback]

/-- Calldata shorter than a selector dispatches to nothing, for **any** number of transitions
    (every selector is 4 bytes, so none can equal a `< 4`-byte prefix). -/
theorem dispatchList_none_short (ts : List TransitionDecl)
    (hsz : ∀ t ∈ ts, (selectorOf t).size = 4) {cd : ByteArray} (hcd : cd.size < 4) :
    dispatchList ts cd = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [dispatchList_cons]
    have hfalse : (selectorOf t == cd.extract 0 4) = false := by
      apply Bool.eq_false_iff.mpr; intro hc
      have heq := byteArray_size_eq_of_beq hc
      rw [ByteArray.size_extract, hsz t (by simp)] at heq
      omega
    rw [if_neg (by rw [hfalse]; simp)]
    exact ih (fun t' ht' => hsz t' (List.mem_cons_of_mem _ ht'))

/-- A successful equality check against a 4-byte selector prefix implies calldata has at least
    four bytes. -/
theorem calldata_size_ge_of_selIs (data : ByteArray) (sel : ByteArray) (hselSize : sel.size = 4)
    (hsel : (sel == data.extract 0 4) = true) :
    4 ≤ data.size := by
  have hs := byteArray_size_eq_of_beq hsel
  rw [hselSize, ByteArray.size_extract] at hs
  omega

/-- A transition returned by `dispatchList` is a member of the scanned list. -/
theorem dispatchList_some_mem {ts : List TransitionDecl} {cd : ByteArray} {t : TransitionDecl}
    (h : dispatchList ts cd = some t) : t ∈ ts := by
  induction ts with
  | nil => simp [dispatchList] at h
  | cons head tail ih =>
      rw [dispatchList_cons] at h
      by_cases hb : (selectorOf head == cd.extract 0 4) = true
      · rw [if_pos hb] at h; cases h; simp
      · rw [if_neg hb] at h; exact List.mem_cons_of_mem head (ih h)

/-- A transition returned by `dispatchList` matched the calldata prefix. -/
theorem dispatchList_some_selIs {ts : List TransitionDecl} {cd : ByteArray} {t : TransitionDecl}
    (h : dispatchList ts cd = some t) : (selectorOf t == cd.extract 0 4) = true := by
  induction ts with
  | nil => simp [dispatchList] at h
  | cons head tail ih =>
      rw [dispatchList_cons] at h
      by_cases hb : (selectorOf head == cd.extract 0 4) = true
      · rw [if_pos hb] at h; cases h; exact hb
      · rw [if_neg hb] at h; exact ih h

/-- If **no** transition's selector matches the calldata prefix, dispatch yields nothing — the
    n-ary form of `dispatch_none_nomatch`. -/
theorem dispatchList_none_of_all_ne {ts : List TransitionDecl} {cd : ByteArray}
    (h : ∀ t ∈ ts, (selectorOf t == cd.extract 0 4) = false) :
    dispatchList ts cd = none := by
  induction ts with
  | nil => rfl
  | cons head tail ih =>
      rw [dispatchList_cons, if_neg (by rw [h head (by simp)]; simp)]
      exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- **First-match dispatch** (n-ary positive form): every transition before `ti` misses the
    calldata prefix and `ti` hits it, so dispatch returns `ti`.  Subsumes the `dispatch_eq`/`if_pos`
    positive case (`pre = []`) and the per-arm `dispatchList_cons` folds. -/
theorem dispatchList_eq_some_of_split {pre post : List TransitionDecl} {ti : TransitionDecl}
    {cd : ByteArray}
    (hpre : ∀ t ∈ pre, (selectorOf t == cd.extract 0 4) = false)
    (hhit : (selectorOf ti == cd.extract 0 4) = true) :
    dispatchList (pre ++ ti :: post) cd = some ti := by
  induction pre with
  | nil => rw [List.nil_append, dispatchList_cons, if_pos hhit]
  | cons head tail ih =>
      rw [List.cons_append, dispatchList_cons, if_neg (by rw [hpre head (by simp)]; simp)]
      exact ih (fun t ht => hpre t (List.mem_cons_of_mem _ ht))

/-- `dispatchMsg` no-match, n-ary: no transition selector matches ⇒ no dispatch. -/
theorem dispatchMsg_none_of_all_ne {contract : ContractDecl} {cd : ByteArray}
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl)
    (h : ∀ t ∈ contract.transitions, (selectorOf t == cd.extract 0 4) = false) :
    dispatchMsg contract cd = none := by
  rw [dispatchMsg_eq_dispatchList contract cd hfallback hreceive]
  exact dispatchList_none_of_all_ne h

/-- `dispatchMsg` first-match, n-ary: the transitions split as `pre ++ ti :: post`, every `pre`
    selector misses and `ti`'s hits ⇒ dispatch returns `ti`. -/
theorem dispatchMsg_eq_some_of_split {contract : ContractDecl} {pre post : List TransitionDecl}
    {ti : TransitionDecl} {cd : ByteArray}
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = pre ++ ti :: post)
    (hpre : ∀ t ∈ pre, (selectorOf t == cd.extract 0 4) = false)
    (hhit : (selectorOf ti == cd.extract 0 4) = true)
    (hreceive : contract.receive = none := by rfl) :
    dispatchMsg contract cd = some ti := by
  rw [dispatchMsg_eq_dispatchList contract cd hfallback hreceive, htr]
  exact dispatchList_eq_some_of_split hpre hhit

/-- `dispatchMsg` of a single-transition contract is the selector compare — the `n = 1` instance of
    the `dispatchList` framework above. -/
theorem dispatch_eq
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = [transition])
    (hsel : (keccak256 (String.toByteArray (Stele.transitionSigStr transition))).extract 0 4 = selBytes)
    (cd : ByteArray)
    (hreceive : contract.receive = none := by rfl) :
    dispatchMsg contract cd = if (selBytes == cd.extract 0 4) then some transition else none := by
  rw [dispatchMsg_eq_dispatchList contract cd hfallback hreceive, htr, dispatchList_cons,
    dispatchList_nil, selectorOf, hsel]

/-- A single-transition contract dispatches only to that transition. -/
theorem dispatch_unique
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = [transition])
    {cd : ByteArray} {t : TransitionDecl} (h : dispatchMsg contract cd = some t)
    (hreceive : contract.receive = none := by rfl) :
    t = transition := by
  have hsel := Reasoning.Reach.selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some hreceive hfallback h
  rw [selectorDispatchMsg_eq_dispatchList contract cd, htr, dispatchList_cons, dispatchList_nil]
    at hsel
  by_cases hb : (selectorOf transition == cd.extract 0 4) = true
  · rw [if_pos hb] at hsel
    cases hsel
    rfl
  · rw [if_neg hb] at hsel
    simp at hsel

/-- Calldata shorter than the 4-byte selector cannot dispatch. -/
theorem dispatch_none_short
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = [transition])
    (hsel : (keccak256 (String.toByteArray (Stele.transitionSigStr transition))).extract 0 4 = selBytes)
    (hsize : selBytes.size = 4) {cd : ByteArray} (h : cd.size < 4)
    (hreceive : contract.receive = none := by rfl) :
    dispatchMsg contract cd = none := by
  rw [dispatch_eq hfallback htr hsel _ hreceive]
  have hfalse : (selBytes == cd.extract 0 4) = false := by
    apply Bool.eq_false_iff.mpr; intro hc
    have hsz := byteArray_size_eq_of_beq hc
    rw [ByteArray.size_extract] at hsz
    simp only [hsize] at hsz
    omega
  simp [hfalse]

/-- A selector mismatch cannot dispatch. -/
theorem dispatch_none_nomatch
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = [transition])
    (hsel : (keccak256 (String.toByteArray (Stele.transitionSigStr transition))).extract 0 4 = selBytes)
    {cd : ByteArray} (h : (selBytes == cd.extract 0 4) = false)
    (hreceive : contract.receive = none := by rfl) :
    dispatchMsg contract cd = none := by
  rw [dispatch_eq hfallback htr hsel _ hreceive]; simp [h]

/-! ## Single-selector bundle

The three single-transition facts (`dispatch_eq` / `dispatch_none_short` / `dispatch_none_nomatch`)
packaged into one record.  A single-function example builds it once from its `transitions = [t]`
proof and selector fact (`singleSelectorDispatch`), then uses `.eq` / `.none_short` / `.none_nomatch`
in place of the hand-written per-contract dispatch triple. -/

/-- Bundle of the three single-selector dispatch facts for a one-transition contract. -/
structure SingleSelectorDispatch (contract : ContractDecl) (transition : TransitionDecl)
    (selBytes : ByteArray) : Prop where
  eq : ∀ cd : ByteArray, dispatchMsg contract cd
        = if (selBytes == cd.extract 0 4) then some transition else none
  none_short : ∀ {cd : ByteArray}, cd.size < 4 → dispatchMsg contract cd = none
  none_nomatch : ∀ {cd : ByteArray}, (selBytes == cd.extract 0 4) = false →
        dispatchMsg contract cd = none

/-- Build the single-selector bundle from a single-transition contract proof (`htr`), its selector
    fact (`hsel`, the usual `keccak(sig)[0:4] = selBytes`), and `selBytes.size = 4`. -/
theorem singleSelectorDispatch
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = [transition])
    (hsel : (keccak256 (String.toByteArray (Stele.transitionSigStr transition))).extract 0 4 = selBytes)
    (hsize : selBytes.size = 4)
    (hreceive : contract.receive = none := by rfl) :
    SingleSelectorDispatch contract transition selBytes where
  eq cd := dispatch_eq hfallback htr hsel cd hreceive
  none_short h := dispatch_none_short hfallback htr hsel hsize h hreceive
  none_nomatch h := dispatch_none_nomatch hfallback htr hsel h hreceive

/-- The EVM return bytes `o` couple to the Stele return value `rv` whenever `o` is `rv`'s ABI
    encoding (the `returned` case of `returnEquiv`). -/
theorem returnEquiv_of_encode {abit : ABIType} {rv : Value} {o : ByteArray}
    (h : encodeReturnValues? [abit] [rv] = some o) :
    returnEquiv o (some [rv]) [abit] :=
  returnEquiv.returned rfl h

end Reasoning.Theory

namespace Reasoning.Reach

open Reasoning.Theory
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {cfg : Config} {contract : ContractDecl} {immutables : Store}
  {msg : Message fork} {state : TransactionState} {substate : Substate} {g : Nat}
  {held : GasMeter.gasHeld g ≤ msg.gas}

/-- **A single-transition contract that reverts on this message**, generic: given the bytecode's
    revert (`h`) and the body's revert under the same message (`hbody`, for every decoded argument
    list), the run refines the spec whether Stele finds no entry point, fails to decode the
    calldata, or runs the body.  Each example's `callvalue ≠ 0` branch is one call to this. -/
theorem RDrev.reEquivNonPayable {transition : TransitionDecl}
    (hfallback : contract.fallback = none := by rfl)
    (htr : contract.transitions = [transition])
    (h : RDrev fork msg (startFrame msg state substate g))
    (hbody : ∀ callargs, ExecTransitionBody fork cfg contract (startFrame msg state substate g)
              callargs transition.body .reverted immutables)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables := by
  by_cases hdisp : dispatchMsg contract msg.data = none
  · exact h.reEquivNoDispatch hdisp
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
    cases dispatch_unique hfallback htr ht hreceive
    by_cases hdec : cfg.externalABI.decodeCalldata? (transition.params.map Param.name)
        (transitionSignature transition).paramTypes msg.data = none
    · exact h.reEquivDecodingFailed ht hdec hfallback hreceive
    · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
      exact h.reEquivExecutionRevert ht hca (hbody callargs) hfallback hreceive

/-- Successful execution: the run returns `o` leaving `acc` (up to reads), the dispatched Stele body
    returns `retVal` in a state equivalent to `acc`, and `o` encodes `retVal`. -/
theorem RDret.reEquivExecutionGen {t : TransitionDecl} {o : ByteArray} {callargs}
    {cs : Frame} {retVal : Option (List Value)} {acc : TransactionState} {final : Evm fork Nat}
    (h : RDret fork msg (startFrame msg state substate g) acc o)
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs t.body
              (.returned cs final retVal) immutables)
    (hstate : EVM.StateEquiv acc final.state)
    (henc : returnEquiv o retVal t.returnType)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  h.reEquivElim fun _ hr herr hout hst =>
    reEquiv_execution hd hdec hbody
      (.success hr herr rfl ((stateEquiv_of_dropReads hst).trans hstate)
        (.abi (by rw [hout]; exact henc)))
      hfallback hreceive

/-- `RDret ⇒ execution` (success), non-mutating: the run returns `o` leaving the state as it
    found it, and the dispatched Stele body returns `retVal` from the starting frame. -/
theorem RDret.reEquivExecution {t : TransitionDecl} {o : ByteArray} {callargs}
    {cs : Frame} {retVal : Option (List Value)}
    (h : RDret fork msg (startFrame msg state substate g) state o)
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs t.body
              (.returned cs (startFrame msg state substate g) retVal) immutables)
    (henc : returnEquiv o retVal t.returnType)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables :=
  h.reEquivExecutionGen hd hdec hbody (EVM.StateEquiv.refl _) henc hfallback hreceive

/-- `RDret ⇒ execution` (success), **return-value transport form**: the Stele body returns
    `rvStele`, while the EVM output `o` is related to `rvEvm` by `henc`, and `hval` identifies
    them. -/
theorem RDret.reEquivExecutionTransport {t : TransitionDecl} {o : ByteArray} {callargs}
    {cs : Frame} {rvStele rvEvm : Option (List Value)}
    (h : RDret fork msg (startFrame msg state substate g) state o)
    (hd : dispatchMsg contract msg.data = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes msg.data = some callargs)
    (hbody : ExecTransitionBody fork cfg contract (startFrame msg state substate g) callargs t.body
              (.returned cs (startFrame msg state substate g) rvStele) immutables)
    (hval : rvStele = rvEvm)
    (henc : returnEquiv o rvEvm t.returnType)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract msg state substate g held immutables := by
  subst rvEvm
  exact h.reEquivExecution hd hdec hbody henc hfallback hreceive

end Reasoning.Reach
