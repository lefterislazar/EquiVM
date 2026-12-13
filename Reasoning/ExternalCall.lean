import Reasoning.Storage
import Reasoning.HeapMemory
import EthLib.Execution.Proofs.Evm.Call.StaticMessage

/-!
# ExternalCall — the `CALL` ↔ `externalCall` coupling

The Stele↔EVM boundary for a contract's **external call**, the peer of `Reasoning/Dispatch.lean`.
Both sides run a call with Stele's `messageCall` (EthLib's `processMessage` from the frame after
the call's accesses): the RD call steppers (`RD.call`, `RD.staticcall`) conclude, unless the run is
unconstrained, a `messageCall` from a frame `e` of the cursor, and Stele's `typedCallViaEVM` is
that relation behind an ABI encoding.  So the outcome coincides on both sides **by
construction**, with no assumption about the callee's code, as long as Stele calls from `e`.

* `callCoincides`: a `messageCall` with ABI-encoded calldata is a `typedCallViaEVM`.
* `RD.typedCall` / `RD.typedStaticcall`: the RD steppers with the Stele-side call, the memory
  stated as HeapMemory's `callOutputMem`.
* `callNotMade_depthLimit`: the depth-limit counterpart.
* `messageCall_eq_with`, `*_message_eq`: a call changes only the gas, the state and the substate
  of the calling frame.
* `messageCall_congr`: the call depends on the frame only through its message, state and substate.
* `messageCall_static_getStorage` and its typed forms: from Byzantium, a `STATICCALL` changes no
  storage (EthLib's `processMessage_touches_static`).
* `lowLevelCallSource`, `evalExpr_extCodeSize`, `evalExpr_extCodeGuard*`: Stele-side evaluation.
* `staticcall_ecrecover_output_size`: the output of the ecrecover precompile is 0 or 32 bytes.
-/

namespace Reasoning.Theory

open ABI EthLib.Base EthLib.Execution.Evm Stele Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## The call made -/

theorem fromSigned_zero : U256.fromSigned 0 = 0 := rfl

/-- **Coincidence.**  A message call (of kind `CALL` for `perm = true`, `STATICCALL` for
    `perm = false`) whose calldata is the ABI encoding of `name args` is the Stele
    `typedCallViaEVM` to the same target, with the same outcome. -/
theorem callCoincides {cfg : Config} {evm : Evm fork Meter} {name : Ident} {args : List Value}
    {tgt target : Address} {calldata : ByteArray} {perm : Bool}
    {result : Bool × Evm fork Meter × ByteArray}
    (htgt : tgt = target)
    (hcd : cfg.externalABI.encode? name args = some calldata)
    (hcall : messageCall fork (if perm then .call else .staticcall) evm target 0 calldata result) :
    typedCallViaEVM fork cfg evm tgt name 0 args result perm := by
  subst htgt
  exact ⟨calldata, hcd, by rw [callViaEVM, fromSigned_zero]; exact hcall⟩

section RDCalls

variable {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- `RD.call` with the Stele-side typed call: the cursor goes on past a `CALL` that sends no value,
    and unless the run is unconstrained, Stele's `typedCallViaEVM` from a frame of the cursor has
    the same outcome, given that the calldata the bytecode built is the ABI encoding. -/
theorem _root_.Reasoning.Reach.RD.typedCall {cfg : Config} {name : Ident} {args : List Value}
    {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : EthLib.Execution.Evm.Logic.Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: 0 :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .call)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : EthLib.Execution.Evm.Logic.Routes fork st calleeCode route)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcd : cfg.externalABI.encode? name args =
      some (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (callOutputMem mem child.output i isz o osz) child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          typedCallViaEVM fork cfg e (toAddressMasked a) name 0 args
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output)) := by
  obtain ⟨C', child, hC, rd, hor⟩ := RD.call hfork h hdec hcode hroute hdepth
  refine ⟨C', child, hC, rd, hor.imp_right ?_⟩
  rintro ⟨e, hm, hs, hcall⟩
  exact ⟨e, hm, hs, callCoincides (perm := true) rfl hcd hcall⟩

/-- `RD.staticcall` with the Stele-side typed call (`perm = false`). -/
theorem _root_.Reasoning.Reach.RD.typedStaticcall {cfg : Config} {name : Ident} {args : List Value}
    {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : EthLib.Execution.Evm.Logic.Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .staticcall)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : EthLib.Execution.Evm.Logic.Routes fork st calleeCode route)
    (hdepth : msg.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcd : cfg.externalABI.encode? name args =
      some (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)) :
    ∃ (C' : Nat) (child : Evm fork Nat), C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if child.error.isNone then 1 else 0) :: t)
        (callOutputMem mem child.output i isz o osz) child.output child.state C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ e : Evm fork Nat, e.message = msg ∧ dropReads e.state = dropReads st ∧
          typedCallViaEVM fork cfg e (toAddressMasked a) name 0 args
            (child.error.isNone, incorporateChild fork (callAccesses e (toAddressMasked a)) child,
              child.output) false) := by
  obtain ⟨C', child, hC, rd, hor⟩ := RD.staticcall hfork h hdec hcode hroute hdepth
  refine ⟨C', child, hC, rd, hor.imp_right ?_⟩
  rintro ⟨e, hm, hs, hcall⟩
  exact ⟨e, hm, hs, callCoincides (perm := false) rfl hcd hcall⟩

end RDCalls

/-! ## The call not made -/

/-- **Coincidence (call not made).**  At the call-depth limit the call runs no message: Stele's
    `typedCallViaEVM` keeps only the call's accesses, returns `false` and no output, as
    `RD.callDepthLimit` pushes 0. -/
theorem callNotMade_depthLimit {cfg : Config} {evm : Evm fork Meter} {tgt : Address}
    {name : Ident} {args : List Value} {calldata : ByteArray} {perm : Bool}
    (hcd : cfg.externalABI.encode? name args = some calldata)
    (hdepth : STACK_DEPTH_LIMIT < evm.message.depth + 1) :
    typedCallViaEVM fork cfg evm tgt name 0 args
      (false, callAccesses evm tgt, ByteArray.empty) perm :=
  ⟨calldata, hcd, messageCall.callNotMade fun h => absurd h.2 (by omega)⟩

/-! ## What a call changes -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem callAccesses_eq_with (evm : Evm fork Meter) (target : Address) :
    callAccesses evm target =
      { evm with state := (callAccesses evm target).state,
                 substate := (callAccesses evm target).substate } := by
  unfold callAccesses
  simp only [recordAccountRead, accessAddress]
  split <;> split <;> rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
@[simp] theorem callAccesses_message (evm : Evm fork Meter) (target : Address) :
    (callAccesses evm target).message = evm.message := by
  rw [callAccesses_eq_with]

/-- A call changes only the gas, the state and the substate of the calling frame. -/
theorem messageCall_eq_with {kind : CallKind} {evm evm' : Evm fork Meter} {target : Address}
    {value : U256} {calldata : ByteArray} {z : Bool} {out : ByteArray}
    (hcall : messageCall fork kind evm target value calldata (z, evm', out)) :
    evm' = { evm with gas := evm'.gas, state := evm'.state, substate := evm'.substate } := by
  cases hcall with
  | callMade gas reservoir child _ _ =>
      rw [incorporateChild_eq, callAccesses_eq_with]
  | callNotMade _ =>
      rw [callAccesses_eq_with]

/-- A message call preserves the caller's message (its environment and its permission). -/
theorem messageCall_message_eq {kind : CallKind} {evm evm' : Evm fork Meter} {target : Address}
    {value : U256} {calldata : ByteArray} {z : Bool} {out : ByteArray}
    (hcall : messageCall fork kind evm target value calldata (z, evm', out)) :
    evm'.message = evm.message := by
  rw [messageCall_eq_with hcall]

theorem callViaEVM_message_eq {evm evm' : Evm fork Meter} {target : Address}
    {value : ℤ} {calldata : ByteArray} {z : Bool} {out : ByteArray} {perm : Bool}
    (hcall : callViaEVM fork evm target value calldata (z, evm', out) perm) :
    evm'.message = evm.message :=
  messageCall_message_eq hcall

theorem typedCallViaEVM_message_eq {cfg : Config} {evm evm' : Evm fork Meter}
    {target : Address} {name : Ident} {value : ℤ} {args : List Value}
    {z : Bool} {out : ByteArray} {perm : Bool}
    (hcall : typedCallViaEVM fork cfg evm target name value args (z, evm', out) perm) :
    evm'.message = evm.message := by
  obtain ⟨_, _, hraw⟩ := hcall
  exact callViaEVM_message_eq hraw

end Reasoning.Theory

namespace Reasoning.Theory

open ABI EthLib.Base EthLib.Execution.Evm Stele Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-! ## A call reads only the message, the state and the substate -/

section Congr

variable {e₁ e₂ : Evm fork Meter}

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem codeAt_congr (hs : e₂.state = e₁.state) (a : Address) : codeAt e₂ a = codeAt e₁ a := by
  simp only [codeAt, hs]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem calleeOf_congr (hs : e₂.state = e₁.state) (a : Address) :
    calleeOf e₂ a = calleeOf e₁ a := by
  simp only [calleeOf, codeAt_congr hs]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem callAccesses_state_congr (hm : e₂.message = e₁.message) (hs : e₂.state = e₁.state)
    (a : Address) : (callAccesses e₂ a).state = (callAccesses e₁ a).state := by
  unfold callAccesses
  simp only [recordAccountRead, accessAddress, codeAt, hm, hs]
  split <;> split <;> simp_all

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem callAccesses_substate_congr (hs : e₂.state = e₁.state)
    (hsub : e₂.substate = e₁.substate) (a : Address) :
    (callAccesses e₂ a).substate = (callAccesses e₁ a).substate := by
  unfold callAccesses
  simp only [recordAccountRead, accessAddress, codeAt, hsub, hs]
  split <;> split <;> simp_all

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem callRuns_congr (hm : e₂.message = e₁.message) (hs : e₂.state = e₁.state)
    (kind : CallKind) (value : U256) : callRuns e₂ kind value ↔ callRuns e₁ kind value := by
  simp only [callRuns, hm, hs]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem callMessageOf_congr (hm : e₂.message = e₁.message) (hs : e₂.state = e₁.state)
    (kind : CallKind) (target : Address) (value : U256) (calldata : ByteArray)
    (gas reservoir : Nat) :
    callMessageOf e₂ kind target value calldata gas reservoir =
      callMessageOf e₁ kind target value calldata gas reservoir := by
  simp only [callMessageOf, hm, calleeOf_congr hs]

/-- A call depends on the calling frame only through its message, state and substate: replayed
    from a frame that agrees on those, it has the same status and output, and leaves the same
    message, state and substate. -/
theorem messageCall_congr {kind : CallKind} {e₁' : Evm fork Meter} {target : Address}
    {value : U256} {calldata : ByteArray} {z : Bool} {out : ByteArray}
    (hm : e₂.message = e₁.message) (hs : e₂.state = e₁.state)
    (hsub : e₂.substate = e₁.substate)
    (hcall : messageCall fork kind e₁ target value calldata (z, e₁', out)) :
    ∃ e₂', messageCall fork kind e₂ target value calldata (z, e₂', out) ∧
      e₂'.message = e₁'.message ∧ e₂'.state = e₁'.state ∧ e₂'.substate = e₁'.substate := by
  cases hcall with
  | callMade gas reservoir child hruns hproc =>
      refine ⟨_, messageCall.callMade gas reservoir child ((callRuns_congr hm hs _ _).2 hruns)
        ?_, ?_, ?_, ?_⟩
      · rw [callMessageOf_congr hm hs, callAccesses_state_congr hm hs,
          callAccesses_substate_congr hs hsub]
        exact hproc
      · simp [incorporateChild_eq, hm]
      · simp [incorporateChild_eq]
      · simp only [incorporateChild_eq, touchedOnSuccess, touchedOnError,
          callAccesses_substate_congr hs hsub]
  | callNotMade hruns =>
      exact ⟨_, messageCall.callNotMade (fun h => hruns ((callRuns_congr hm hs _ _).1 h)),
        by simp [hm], callAccesses_state_congr hm hs _, callAccesses_substate_congr hs hsub _⟩

theorem typedCallViaEVM_congr {cfg : Config} {e₁' : Evm fork Meter} {target : Address}
    {name : Ident} {value : ℤ} {args : List Value} {z : Bool} {out : ByteArray} {perm : Bool}
    (hm : e₂.message = e₁.message) (hs : e₂.state = e₁.state)
    (hsub : e₂.substate = e₁.substate)
    (hcall : typedCallViaEVM fork cfg e₁ target name value args (z, e₁', out) perm) :
    ∃ e₂', typedCallViaEVM fork cfg e₂ target name value args (z, e₂', out) perm ∧
      e₂'.message = e₁'.message ∧ e₂'.state = e₁'.state ∧ e₂'.substate = e₁'.substate := by
  obtain ⟨calldata, hcd, hraw⟩ := hcall
  obtain ⟨e₂', h, h1, h2, h3⟩ := messageCall_congr hm hs hsub hraw
  exact ⟨e₂', ⟨calldata, hcd, h⟩, h1, h2, h3⟩

end Congr

end Reasoning.Theory

/-! ## A static call changes no storage -/

namespace Reasoning.Theory

open ABI EthLib.Base EthLib.Execution.Evm Stele Reasoning.Reach
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The accesses of a call record reads only. -/
theorem dropReads_callAccesses (evm : Evm fork Meter) (target : Address) :
    dropReads (callAccesses evm target).state = dropReads evm.state := by
  unfold callAccesses
  simp only [recordAccountRead, accessAddress]
  split <;> split <;> rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem getAccount_callAccesses (evm : Evm fork Meter) (target a : Address) :
    (callAccesses evm target).state.getAccount a = evm.state.getAccount a := by
  rw [← getAccount_dropReads, dropReads_callAccesses, getAccount_dropReads]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
theorem getStorage_callAccesses (evm : Evm fork Meter) (target a : Address) (k : Bytes32) :
    (callAccesses evm target).state.getStorage a k = evm.state.getStorage a k := by
  have := congrArg (fun s : TransactionState => s.getStorage a k) (dropReads_callAccesses evm target)
  exact this

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- An address whose code is not empty has a code hash other than that of the empty code. -/
theorem codeHash_ne_of_codeAt {evm : Evm fork Meter} {a : Address}
    (h : (codeAt evm a).size ≠ 0) : (evm.state.getAccount a).codeHash ≠ EMPTY_CODE_HASH := by
  intro heq
  simp [codeAt, heq, TransactionState.getCode] at h

theorem size_ne_zero_of_delegatedAddress {c : ByteArray} {d : Address}
    (h : delegatedAddress c = some d) : c.size ≠ 0 := by
  unfold delegatedAddress at h
  split at h
  · rename_i hv
    simp only [isValidDelegation, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [hv.1, DELEGATION_SIZE]; decide
  · cases h

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The message of a `STATICCALL` with no value is one that EthLib's static-message theorems
    take: static, a call, and its code runs at an account that holds code. -/
theorem staticMessage_callMessageOf (evm : Evm fork Meter) (target : Address)
    (calldata : ByteArray) (gas reservoir : Nat) :
    StaticMessage (callAccesses evm target).state
      (callMessageOf evm .staticcall target 0 calldata gas reservoir) := by
  refine ⟨by simp [callMessageOf], by simp [callMessageOf], ?_, ?_⟩
  · intro hsize
    simp only [callMessageOf, ite_true, or_true] at hsize ⊢
    rw [getAccount_callAccesses]
    apply codeHash_ne_of_codeAt
    rcases hdel : (if fork ≥ .pectra then delegatedAddress (codeAt evm target) else none)
      with _ | d
    · simpa only [calleeOf, hdel] using hsize
    · split at hdel
      · exact size_ne_zero_of_delegatedAddress hdel
      · cases hdel
  · intro _ hv
    simp [callMessageOf] at hv

/-- From Byzantium, a `STATICCALL` with no value changes no storage: EthLib's
    `processMessage_touches_static` (a static message changes the state by touches of absent
    accounts only), and the call's accesses record reads only. -/
theorem messageCall_static_getStorage (hfork : .byzantium ≤ fork) {evm evm' : Evm fork Meter}
    {target : Address} {calldata : ByteArray} {z : Bool} {out : ByteArray}
    (hcall : messageCall fork .staticcall evm target 0 calldata (z, evm', out))
    (a : Address) (k : Bytes32) :
    evm'.state.getStorage a k = evm.state.getStorage a k := by
  cases hcall with
  | callMade gas reservoir child _ hproc =>
      obtain ⟨ended, hp, rfl⟩ := EthLib.Base.map_ok_iff.mp hproc
      obtain ⟨_, hto, _⟩ := processMessage_touches_static hfork
        (staticMessage_callMessageOf evm target calldata gas reservoir) hp
      rw [incorporateChild_eq]
      exact (hto.2.1 a k).trans (getStorage_callAccesses evm target a k)
  | callNotMade _ => exact getStorage_callAccesses evm target a k

theorem typedCallViaEVM_static_getStorage (hfork : .byzantium ≤ fork) {cfg : Config}
    {evm evm' : Evm fork Meter} {target : Address} {name : Ident} {args : List Value}
    {z : Bool} {out : ByteArray}
    (hcall : typedCallViaEVM fork cfg evm target name 0 args (z, evm', out) false)
    (a : Address) (k : Bytes32) :
    evm'.state.getStorage a k = evm.state.getStorage a k := by
  obtain ⟨_, _, hraw⟩ := hcall
  exact messageCall_static_getStorage hfork hraw a k

/-- A static typed call keeps the storage of the executing account as Stele reads it (was
    `typedCallViaEVM_static_storage_getD_of_accounts_eq`). -/
theorem typedCallViaEVM_static_ownStorage (hfork : .byzantium ≤ fork) {cfg : Config}
    {evm evm' : Evm fork Meter} {target : Address} {name : Ident} {args : List Value}
    {z : Bool} {out : ByteArray}
    (hcall : typedCallViaEVM fork cfg evm target name 0 args (z, evm', out) false) :
    ownStorage evm' = ownStorage evm :=
  SlotMap.ext_getD (noZero_ownStorage _ _) (noZero_ownStorage _ _) fun key => by
    simp only [ownStorage, getD_ownStorage, typedCallViaEVM_message_eq hcall,
      typedCallViaEVM_static_getStorage hfork hcall]

theorem typedCallViaEVM_static_load (hfork : .byzantium ≤ fork) {cfg : Config}
    {evm evm' : Evm fork Meter} {target : Address} {name : Ident} {args : List Value}
    {z : Bool} {out : ByteArray}
    (hcall : typedCallViaEVM fork cfg evm target name 0 args (z, evm', out) false) (k : U256) :
    (ownStorage evm').load k = (ownStorage evm).load k := by
  rw [typedCallViaEVM_static_ownStorage hfork hcall]

end Reasoning.Theory

/-! ## Stele-side evaluation: low-level calls and code-size guards -/

namespace Reasoning.Theory

open ABI EthLib.Base EthLib.Execution.Evm Stele Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- A low-level call statement whose receiver, value and payload evaluate, over a raw
    `callViaEVM`: it binds the status and the output. -/
theorem lowLevelCallSource {cfg : Config} {stele : Frame} {evm evm' : Evm fork Meter}
    {receiver eth cdata : Expr} {target : Address} {value : Int} {calldata out : ByteArray}
    {success data : Ident} {z : Bool} {perm : Bool}
    (hr : evalExpr? cfg stele evm receiver = .ok (.address target))
    (hv : evalExpr? cfg stele evm eth = .ok (.int value))
    (hd : evalExpr? cfg stele evm cdata = .ok (.bytes calldata))
    (hc : callViaEVM fork evm target value calldata (z, evm', out) perm)
    (hperm : U256.fromSigned value = 0 ∨ evm.message.isStatic = false) :
    ExecStmt fork cfg stele evm (.lowLevelCall receiver eth cdata success data (perm := perm))
      (.ok { stele with locals := (stele.locals.insert success (.bool z)).insert data (.bytes out) }
        evm') := by
  cases z with
  | false => exact ExecStmt.lowLevelCallFailure hperm hr hv hd hc
  | true => exact ExecStmt.lowLevelCallSuccess hperm hr hv hd hc

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- `EXTCODESIZE` in Stele: the size of `codeAt`. -/
theorem evalExpr_extCodeSize {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {receiver : Expr} {target : Address}
    (hr : evalExpr? cfg stele evm receiver = .ok (.address target)) :
    evalExpr? cfg stele evm (.extCodeSize receiver) =
      .ok (.int (Int.ofNat (codeAt evm target).size)) := by
  simp only [evalExpr?, hr, pure, bind, EvalResult.bind]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The guard `extcodesize(receiver) > 0`. -/
theorem evalExpr_extCodeGuard {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {receiver : Expr} {target : Address}
    (hr : evalExpr? cfg stele evm receiver = .ok (.address target)) :
    evalExpr? cfg stele evm (.binary .gt (.extCodeSize receiver) (.intLit 0)) =
      .ok (.bool (decide (0 < (codeAt evm target).size))) := by
  simp [evalExpr?, hr, pure, bind, EvalResult.bind, evalBinaryOp?]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Stele's `codeAt` is the code the EVM reads, given the state the cursor pins (up to reads). -/
theorem codeAt_of_dropReads {evm : Evm fork Meter} {st : TransactionState} {a : Address}
    {c : ByteArray} (hs : dropReads evm.state = dropReads st)
    (hc : st.getCode (st.getAccount a).codeHash = .ok c) : codeAt evm a = c := by
  have h : evm.state.getCode (evm.state.getAccount a).codeHash = .ok c := by
    rw [← getCode_dropReads evm.state, ← getAccount_dropReads evm.state, hs, getCode_dropReads,
      getAccount_dropReads]; exact hc
  simp [codeAt, h]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Stele's `codeAt` transports across states that no read tells apart. -/
theorem codeAt_of_stateEquiv {evm : Evm fork Meter} {st : TransactionState} {a : Address}
    {c : ByteArray} (hs : EVM.StateEquiv evm.state st)
    (hc : st.getCode (st.getAccount a).codeHash = .ok c) : codeAt evm a = c := by
  have hacc : evm.state.getAccount a = st.getAccount a := by
    simp only [TransactionState.getAccount, hs.accounts a]
  simp [codeAt, hacc, hs.code, hc]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The guard holds when the `EXTCODESIZE` word the EVM pushes is not zero. -/
theorem evalExpr_extCodeGuard_true {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {receiver : Expr} {target : Address} {c : ByteArray}
    (hr : evalExpr? cfg stele evm receiver = .ok (.address target))
    (hcode : codeAt evm target = c) (hne : BitVec.ofNat 256 c.size ≠ 0) :
    evalExpr? cfg stele evm (.binary .gt (.extCodeSize receiver) (.intLit 0)) =
      .ok (.bool true) := by
  rw [evalExpr_extCodeGuard hr, hcode]
  have : c.size ≠ 0 := fun h => hne (by rw [h]; rfl)
  simp only [decide_eq_true (Nat.pos_of_ne_zero this)]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The guard fails when the `EXTCODESIZE` word the EVM pushes is zero. -/
theorem evalExpr_extCodeGuard_false {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {receiver : Expr} {target : Address} {c : ByteArray}
    (hr : evalExpr? cfg stele evm receiver = .ok (.address target))
    (hcode : codeAt evm target = c) (hlt : c.size < 2 ^ 256)
    (hzero : BitVec.ofNat 256 c.size = 0) :
    evalExpr? cfg stele evm (.binary .gt (.extCodeSize receiver) (.intLit 0)) =
      .ok (.bool false) := by
  rw [evalExpr_extCodeGuard hr, hcode]
  have h := congrArg BitVec.toNat hzero
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
  simp [h]

end Reasoning.Theory

/-! ## The ecrecover precompile -/

namespace Reasoning.Theory

open ABI EthLib.Base EthLib.Execution.Evm Stele Reasoning.Reach
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The output of ecrecover is empty or one word (EthLib's `Ecrecover.output_size`, whose proof
    module this file does not import). -/
theorem ecrecover_compute_size (data : ByteArray) :
    (Precompiles.Ecrecover.compute data).size = 0 ∨
      (Precompiles.Ecrecover.compute data).size = 32 := by
  unfold Precompiles.Ecrecover.compute Precompiles.Ecrecover.output
  split
  · split
    · right
      simp [ByteArray.size]
    · left
      rfl
  · left
    rfl

omit [LawfulGasMeter Meter] in
/-- The ecrecover precompile leaves an output that is empty or one word. -/
theorem runPrecompile_ecrecover_output_size {evm after : Evm fork Meter}
    (h : runPrecompile fork 1 evm = some after) :
    after.output.size = 0 ∨ after.output.size = 32 := by
  unfold runPrecompile at h
  simp only [Precompiles.run, Precompiles.isPrecompile, Precompiles.addedAt] at h
  split at h
  · cases h
  · cases h; left; rfl
  · rename_i out hout
    split at h
    · cases h; left; rfl
    · cases h
      split at hout
      · cases hout
      · simp only [Option.some.injEq, Precompiles.Ecrecover.ecrecover] at hout
        split at hout
        · cases hout
        · simp only [Except.mapError, Except.ok.injEq] at hout
          show out.size = 0 ∨ out.size = 32
          rw [← hout]
          exact ecrecover_compute_size _

/-- A message that runs the ecrecover precompile and moves no value ends with an output that is
    empty or one word. -/
theorem processMessage_ecrecover_output_size {m : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ m.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ m.gas }}
    (hpa : precompileAddress fork m = some 1) (hval : m.value = 0)
    (h : processMessage fork m state substate meter held = .ok ended) :
    ended.val.output.size = 0 ∨ ended.val.output.size = 32 := by
  rw [processMessage_unfold] at h
  obtain ⟨ended0, hdo, rfl⟩ := EthLib.Base.map_ok_iff.mp h
  simp only [hval, ne_eq, not_true_eq_false, and_false, ite_false, hpa] at hdo
  have hro : (rollbackOnError state ended0.val).output = ended0.val.output := by
    unfold rollbackOnError; split <;> rfl
  show (rollbackOnError state ended0.val).output.size = 0 ∨ _
  rw [hro]
  simp only [pure, bind, Except.pure, Except.bind] at hdo
  split at hdo
  · cases hdo; left; rfl
  · split at hdo
    · rename_i after hrp
      cases hdo
      exact runPrecompile_ecrecover_output_size hrp
    · cases hdo; left; rfl

/-- A `STATICCALL` with no value whose callee's code address the transaction maps to the
    ecrecover precompile (address 1; with EthLib's default map, a callee that is address 1 and is
    not delegated) returns an output that is empty or one word. -/
theorem staticcall_ecrecover_output_size {evm evm' : Evm fork Meter} {target : Address}
    {calldata : ByteArray} {z : Bool} {out : ByteArray}
    (hpre : evm.message.txEnv.precompiles (calleeOf evm target).codeAddress =
      some (toAddressMasked 1))
    (hcall : messageCall fork .staticcall evm target 0 calldata (z, evm', out)) :
    out.size = 0 ∨ out.size = 32 := by
  cases hcall with
  | callMade gas reservoir child _ hproc =>
      obtain ⟨ended, hp, rfl⟩ := EthLib.Base.map_ok_iff.mp hproc
      refine processMessage_ecrecover_output_size ?_ (by simp [callMessageOf]) hp
      have hf : Precompiles.isPrecompile fork 1 = true := by
        cases fork <;> decide
      have h1 : (toAddressMasked (1#256)).toU256.toNat = 1 := by
        rw [toU256_toAddressMasked_of_canonical (by decide)]; rfl
      simp [precompileAddress, callMessageOf, hpre, hf, h1]
  | callNotMade _ => left; rfl

end Reasoning.Theory
