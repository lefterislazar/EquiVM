import Stele.Interp

variable {fork : Fork}

/-!
# Soundness of the executable semantics

Every result the interpreter of `Stele/Interp.lean` produces is a derivation of the relational
semantics of `Stele/Semantics/Exec.lean`, for every oracle: the oracle chooses only the gas, the
reservoir and the starting substate of each message, and the interpreter runs the message with
EthLib.  The relational semantics is the specification; nothing here changes it.
-/

namespace Stele.Interp

open ABI EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

theorem messageCallRun_sound {o : Oracle fork Meter Ω} {ω ω' : Ω} {kind : CallKind}
    {evm : Evm fork Meter} {target : Address} {value : U256} {calldata : ByteArray} {z : Bool}
    {evm' : Evm fork Meter} {out : ByteArray}
    (h : messageCallRun o ω kind evm target value calldata = .ok ((z, evm', out), ω')) :
    messageCall fork kind evm target value calldata (z, evm', out) := by
  unfold messageCallRun at h
  dsimp only at h
  split at h
  · next hg =>
    split at h
    · next w ω'' hcall =>
      split at h
      · next child hrun =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
        exact messageCall.callMade w.gas w.reservoir child (of_decide_eq_true hg) hrun
      · cases h
    · cases h
  · next hg =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
    exact messageCall.callNotMade (of_decide_eq_false (Bool.not_eq_true _ ▸ hg))

theorem callViaEVMRun_sound {o : Oracle fork Meter Ω} {ω ω' : Ω} {evm : Evm fork Meter}
    {target : Address} {value : Int} {calldata : ByteArray} {perm z : Bool}
    {evm' : Evm fork Meter} {out : ByteArray}
    (h : callViaEVMRun o ω evm target value calldata perm = .ok ((z, evm', out), ω')) :
    callViaEVM fork evm target value calldata (z, evm', out) perm :=
  messageCallRun_sound h

theorem delegateCallViaEVMRun_sound {o : Oracle fork Meter Ω} {ω ω' : Ω} {evm : Evm fork Meter}
    {target : Address} {calldata : ByteArray} {z : Bool} {evm' : Evm fork Meter}
    {out : ByteArray}
    (h : delegateCallViaEVMRun o ω evm target calldata = .ok ((z, evm', out), ω')) :
    delegateCallViaEVM fork evm target calldata (z, evm', out) :=
  messageCallRun_sound h

theorem typedCallViaEVMRun_sound {o : Oracle fork Meter Ω} {ω ω' : Ω} {cfg : Config}
    {evm : Evm fork Meter} {target : Address} {name : Ident} {value : Int} {args : List Value}
    {perm z : Bool} {evm' : Evm fork Meter} {out : ByteArray}
    (h : typedCallViaEVMRun o ω cfg evm target name value args perm = .ok ((z, evm', out), ω')) :
    typedCallViaEVM fork cfg evm target name value args (z, evm', out) perm := by
  unfold typedCallViaEVMRun at h
  split at h
  · cases h
  · next calldata henc => exact ⟨calldata, henc, callViaEVMRun_sound h⟩

theorem newViaEVMRun_sound {o : Oracle fork Meter Ω} {ω ω' : Ω} {cfg : Config}
    {evm : Evm fork Meter} {name : Ident} {value : Int} {args : List Value}
    {salt : Option ByteArray} {addr : Address} {evm' : Evm fork Meter} {z : Bool}
    (h : newViaEVMRun o ω cfg evm name value args salt = .ok ((addr, evm', z), ω')) :
    newViaEVM fork cfg evm name value args salt (addr, evm', z) := by
  unfold newViaEVMRun at h
  split at h
  · cases h
  · next initCode hcode =>
    dsimp only at h
    split at h
    · cases h
    · next hsize =>
      split at h
      · next hg =>
        split at h
        · next a haddr =>
          split at h
          · next bumped hbump =>
            split at h
            · next hdep =>
              split at h
              · next w ω'' hcreate =>
                split at h
                · next child hrun =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
                  exact newViaEVM.created w.gas w.reservoir child hcode hsize
                    (of_decide_eq_true hg) haddr hdep hbump hrun
                · cases h
              · cases h
            · next hdep =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
              exact newViaEVM.collision hcode hsize (of_decide_eq_true hg) haddr
                (Bool.not_eq_true _ ▸ hdep) hbump
          · cases h
        · cases h
      · next hg =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
        exact newViaEVM.notCreated hcode hsize (of_decide_eq_false (Bool.not_eq_true _ ▸ hg))

/-- The permission condition of the call rules, from the negated static guard. -/
theorem zero_or_notStatic {x : U256} {b : Bool} (hc : ¬(x ≠ 0 ∧ b = true)) :
    x = 0 ∨ b = false := by
  by_cases h : x = 0
  · exact .inl h
  · exact .inr (by cases b <;> simp_all)

/-! ## Statements -/

theorem no_stuckEval {what : String} {e : EvalError} {ω ω' : Ω} {r : ExecResult fork Meter}
    (h : (stuckEval what e, ω) = (Outcome.result r, ω')) : False := by
  cases e <;> simp [stuckEval] at h

/-- Soundness of the four statement-level interpreters, by induction on the fuel. -/
theorem exec_sound {o : Oracle fork Meter Ω} (fuel : Nat) :
    (∀ {ω ω' : Ω} {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {stmt : Stmt} {r : ExecResult fork Meter},
      execStmt fuel o ω cfg stele evm stmt = (.result r, ω') → ExecStmt fork cfg stele evm stmt r) ∧
    (∀ {ω ω' : Ω} {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {cond : Expr}
      {post body : List Stmt} {r : ExecResult fork Meter},
      execForLoop fuel o ω cfg stele evm cond post body = (.result r, ω') →
      ExecForLoop fork cfg stele evm cond post body r) ∧
    (∀ {ω ω' : Ω} {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {stmts : List Stmt}
      {r : ExecResult fork Meter},
      execBlock fuel o ω cfg stele evm stmts = (.result r, ω') → ExecBlock fork cfg stele evm stmts r) ∧
    (∀ {ω ω' : Ω} {cfg : Config} {stele : Frame} {evm : Evm fork Meter} {body : List Stmt}
      {r : ExecResult fork Meter},
      execFuncBody fuel o ω cfg stele evm body = (.result r, ω') →
      ExecFuncBody fork cfg stele evm body r) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ω ω' cfg stele evm stmt r h; rw [execStmt] at h; cases h
    · intro ω ω' cfg stele evm cond post body r h; rw [execForLoop] at h; cases h
    · intro ω ω' cfg stele evm stmts r h; rw [execBlock] at h; cases h
    · intro ω ω' cfg stele evm body r h; rw [execFuncBody] at h; cases h
  | succ fuel ih =>
    obtain ⟨ihS, ihL, ihB, ihF⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `ExecStmt`
      intro ω ω' cfg stele evm stmt r h
      rw [execStmt] at h
      split at h
      · cases h
      rename_i hover
      clear hover
      cases stmt <;> try dsimp only at h
      case letDecl name ty expr =>
        split at h
        · next value hv => cases h; exact ExecStmt.letDecl hv
        · next hv => cases h; exact ExecStmt.letDeclRevert hv
        · exact (no_stuckEval h).elim
      case letStorage name ref =>
        split at h
        · next er ty hv => cases h; exact ExecStmt.letStorage hv
        · next hv => cases h; exact ExecStmt.letStorageRevert hv
        · exact (no_stuckEval h).elim
      case letGas name => cases h; exact ExecStmt.letGas _
      case assign origin slot expr =>
        split at h
        · next hv => cases h; exact ExecStmt.assignExprRevert hv
        · exact (no_stuckEval h).elim
        · next value hv =>
          split at h
          · next hst => cases h; exact ExecStmt.assignStoreRevert hv hst
          · exact (no_stuckEval h).elim
          · next stele' evm' hst =>
            split at h
            · next hc =>
              cases h
              obtain ⟨hor | hor, hp⟩ := hc <;> subst hor
              · exact ExecStmt.assignStatic hv hst hp
              · exact ExecStmt.assignTransientStatic hv hst hp
            · next hp =>
              cases h
              exact ExecStmt.assign (by cases origin <;> simp_all) hv hst
      case require cond =>
        split at h
        · next hc => cases h; exact ExecStmt.requireTrue hc
        · next hc => cases h; exact ExecStmt.requireFalse hc
        · next hc => cases h; exact ExecStmt.requireRevert hc
        · cases h
        · exact (no_stuckEval h).elim
      case «while» cond body =>
        split at h
        · next hc => cases h; exact ExecStmt.whileFalse hc
        · next hc => cases h; exact ExecStmt.whileCondRevert hc
        · next hc =>
          generalize hb : execBlock fuel o ω cfg stele evm body = p at h
          obtain ⟨oc, ω''⟩ := p
          rcases oc with (⟨s, e, v⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
          · cases h; exact ExecStmt.whileReturn hc (ihB hb)
          · exact ExecStmt.whileTrue hc (ihB hb) (ihS h)
          · cases h; exact ExecStmt.whileBreak hc (ihB hb)
          · exact ExecStmt.whileContinue hc (ihB hb) (ihS h)
          · cases h; exact ExecStmt.whileRevert hc (ihB hb)
          · exact ((ihB hb).not_dispatchFailure.1 rfl).elim
          · exact ((ihB hb).not_dispatchFailure.2 rfl).elim
          · cases h; exact ExecStmt.whileStatic hc (ihB hb)
          · cases h
          · cases h
          · cases h
        · cases h
        · exact (no_stuckEval h).elim
      case «for» init cond post body =>
        generalize hb : execBlock fuel o ω cfg stele evm init = p at h
        obtain ⟨oc, ω''⟩ := p
        rcases oc with (⟨s, e, v⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
        · cases h; exact ExecStmt.forInitReturn (ihB hb)
        · exact ExecStmt.for (ihB hb) (ihL h)
        · cases h
        · cases h
        · cases h; exact ExecStmt.forInitRevert (ihB hb)
        · cases h
        · cases h
        · cases h; exact ExecStmt.forInitStatic (ihB hb)
        · cases h
        · cases h
        · cases h
      case ite cond thenB elseB =>
        split at h
        · next hc => exact ExecStmt.iteTrue hc (ihB h)
        · next hc => exact ExecStmt.iteFalse hc (ihB h)
        · next hc => cases h; exact ExecStmt.iteCondRevert hc
        · cases h
        · exact (no_stuckEval h).elim
      case internalCall name args retVar =>
        split at h
        · next hargs => cases h; exact ExecStmt.internalCallArgsRevert hargs
        · exact (no_stuckEval h).elim
        · next argVals hargs =>
          split at h
          · cases h
          · next callee hcallee =>
            split at h
            · cases h
            · next locals hbind =>
              generalize hbody :
                execFuncBody fuel o ω cfg { stele with locals := locals } evm callee.body = p at h
              obtain ⟨oc, ω''⟩ := p
              rcases oc with (⟨s, e, v⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
              · cases h; exact ExecStmt.internalCallReturn hargs hcallee hbind (ihF hbody)
              · cases h
              · cases h
              · cases h
              · cases h; exact ExecStmt.internalCallRevert hargs hcallee hbind (ihF hbody)
              · cases h
              · cases h
              · cases h; exact ExecStmt.internalCallStatic hargs hcallee hbind (ihF hbody)
              · cases h
              · cases h
              · cases h
      case externalCall receiver name eth args retVar perm' =>
        split at h
        · next hrecv => cases h; exact ExecStmt.externalCallReceiverRevert hrecv
        · exact (no_stuckEval h).elim
        · next target hrecv =>
          split at h
          · next hval => cases h; exact ExecStmt.externalCallSendRevert hrecv hval
          · exact (no_stuckEval h).elim
          · next sendVal hval =>
            split at h
            · next hargs => cases h; exact ExecStmt.externalCallArgsRevert hrecv hval hargs
            · exact (no_stuckEval h).elim
            · next argVals hargs =>
              split at h
              · next hc => cases h; exact ExecStmt.externalCallStatic hrecv hval hargs hc.1 hc.2
              · next hc =>
                split at h
                · cases h
                · next evm' out ω'' hcall =>
                  cases h
                  exact ExecStmt.externalCallFailure (zero_or_notStatic hc) hrecv hval hargs
                    (typedCallViaEVMRun_sound hcall)
                · next evm' out ω'' hcall =>
                  split at h
                  · next value hdec =>
                    cases h
                    exact ExecStmt.externalCallSuccess (zero_or_notStatic hc) hrecv hval hargs
                      (typedCallViaEVMRun_sound hcall) hdec
                  · next hdec =>
                    cases h
                    exact ExecStmt.externalCallReturnDecodeRevert (zero_or_notStatic hc) hrecv hval hargs
                      (typedCallViaEVMRun_sound hcall) hdec
          · cases h
        · cases h
      case lowLevelCall receiver eth cdata okVar dataVar perm' =>
        split at h
        · next hrecv => cases h; exact ExecStmt.lowLevelCallReceiverRevert hrecv
        · exact (no_stuckEval h).elim
        · next target hrecv =>
          split at h
          · next hval => cases h; exact ExecStmt.lowLevelCallSendRevert hrecv hval
          · exact (no_stuckEval h).elim
          · next sendVal hval =>
            split at h
            · next hcd => cases h; exact ExecStmt.lowLevelCallDataRevert hrecv hval hcd
            · exact (no_stuckEval h).elim
            · next calldata hcd =>
              split at h
              · next hc => cases h; exact ExecStmt.lowLevelCallStatic hrecv hval hcd hc.1 hc.2
              · next hc =>
                split at h
                · cases h
                · next z evm' out ω'' hcall =>
                  cases h
                  cases z
                  · exact ExecStmt.lowLevelCallFailure (zero_or_notStatic hc) hrecv hval hcd
                      (callViaEVMRun_sound hcall)
                  · exact ExecStmt.lowLevelCallSuccess (zero_or_notStatic hc) hrecv hval hcd
                      (callViaEVMRun_sound hcall)
            · cases h
          · cases h
        · cases h
      case delegateCall receiver cdata okVar dataVar =>
        split at h
        · next hrecv => cases h; exact ExecStmt.delegateCallReceiverRevert hrecv
        · exact (no_stuckEval h).elim
        · next target hrecv =>
          split at h
          · next hcd => cases h; exact ExecStmt.delegateCallDataRevert hrecv hcd
          · exact (no_stuckEval h).elim
          · next calldata hcd =>
            split at h
            · cases h
            · next z evm' out ω'' hcall =>
              cases h
              cases z
              · exact ExecStmt.delegateCallFailure hrecv hcd (delegateCallViaEVMRun_sound hcall)
              · exact ExecStmt.delegateCallSuccess hrecv hcd (delegateCallViaEVMRun_sound hcall)
          · cases h
        · cases h
      case checkedCall receiver name eth args retVar onSuccess errVar onFail perm' =>
        split at h
        · next hrecv => cases h; exact ExecStmt.checkedCallReceiverRevert hrecv
        · exact (no_stuckEval h).elim
        · next target hrecv =>
          split at h
          · next hval => cases h; exact ExecStmt.checkedCallSendRevert hrecv hval
          · exact (no_stuckEval h).elim
          · next sendVal hval =>
            split at h
            · next hargs => cases h; exact ExecStmt.checkedCallArgsRevert hrecv hval hargs
            · exact (no_stuckEval h).elim
            · next argVals hargs =>
              split at h
              · next hc => cases h; exact ExecStmt.checkedCallStatic hrecv hval hargs hc.1 hc.2
              · next hc =>
                split at h
                · cases h
                · next evm' out ω'' hcall =>
                  exact ExecStmt.checkedCallFail (zero_or_notStatic hc) hrecv hval hargs
                    (typedCallViaEVMRun_sound hcall) (ihB h)
                · next evm' out ω'' hcall =>
                  split at h
                  · next value hdec =>
                    exact ExecStmt.checkedCallSuccess (zero_or_notStatic hc) hrecv hval hargs
                      (typedCallViaEVMRun_sound hcall) hdec (ihB h)
                  · next hdec =>
                    cases h
                    exact ExecStmt.checkedCallReturnDecodeRevert (zero_or_notStatic hc) hrecv hval hargs
                      (typedCallViaEVMRun_sound hcall) hdec
          · cases h
        · cases h
      case new name valExpr args retVar salt =>
        split at h
        · next hv => cases h; exact ExecStmt.newValueRevert hv
        · exact (no_stuckEval h).elim
        · next sendVal hv =>
          split at h
          · next hargs => cases h; exact ExecStmt.newArgsRevert hv hargs
          · exact (no_stuckEval h).elim
          · next argVals hargs =>
            split at h
            · exact (no_stuckEval h).elim
            · cases h
            · next saltBytes hsalt =>
              split at h
              · next hp => cases h; exact ExecStmt.newStatic hv hargs hsalt hp
              · next hp =>
                split at h
                · cases h
                · next addr evm' ω'' hcall =>
                  cases h
                  exact ExecStmt.newSuccess (by simpa using hp) hv hargs hsalt
                    (newViaEVMRun_sound hcall)
                · next addr evm' ω'' hcall =>
                  cases h
                  exact ExecStmt.newRevert (by simpa using hp) hv hargs hsalt
                    (newViaEVMRun_sound hcall)
        · cases h
      case «return» exprs =>
        split at h
        · next values hv => cases h; exact ExecStmt.return hv
        · next hv => cases h; exact ExecStmt.returnRevert hv
        · exact (no_stuckEval h).elim
      case setImmutable name expr =>
        split at h
        · next hv => cases h; exact ExecStmt.setImmutableRevert hv
        · exact (no_stuckEval h).elim
        · next value hv =>
          split at h
          · cases h
          · next ty hty =>
            split at h
            · next hfit => cases h; exact ExecStmt.setImmutable hv hty hfit
            · cases h
      case «break» => cases h; exact ExecStmt.break
      case «continue» => cases h; exact ExecStmt.continue
      case emit name args =>
        split at h
        · next hargs => cases h; exact ExecStmt.emitArgsRevert hargs
        · exact (no_stuckEval h).elim
        · next vals hargs =>
          split at h
          · next hp => cases h; exact ExecStmt.emitStatic hargs hp
          · next hperm => cases h; exact ExecStmt.emit (by simpa using hperm) hargs
      case push ref e? =>
        cases e? with
        | none =>
          dsimp only at h
          split at h
          · next hp => cases h; exact ExecStmt.pushGrowRevert hp
          · exact (no_stuckEval h).elim
          · next evm' hp =>
            split at h
            · next hperm => cases h; exact ExecStmt.pushGrowStatic hp hperm
            · next hperm => cases h; exact ExecStmt.pushGrow (by simpa using hperm) hp
        | some expr =>
          dsimp only at h
          split at h
          · next hv => cases h; exact ExecStmt.pushValExprRevert hv
          · exact (no_stuckEval h).elim
          · next value hv =>
            split at h
            · next hp => cases h; exact ExecStmt.pushValStoreRevert hv hp
            · exact (no_stuckEval h).elim
            · next evm' hp =>
              split at h
              · next hperm => cases h; exact ExecStmt.pushValStatic hv hp hperm
              · next hperm => cases h; exact ExecStmt.pushVal (by simpa using hperm) hv hp
      case pop ref =>
        split at h
        · next hp => cases h; exact ExecStmt.popRevert hp
        · exact (no_stuckEval h).elim
        · next evm' hp =>
          split at h
          · next hperm => cases h; exact ExecStmt.popStatic hp hperm
          · next hperm => cases h; exact ExecStmt.pop (by simpa using hperm) hp
      case delete ref =>
        split at h
        · next hp => cases h; exact ExecStmt.deleteRevert hp
        · exact (no_stuckEval h).elim
        · next evm' hp =>
          split at h
          · next hperm => cases h; exact ExecStmt.deleteStatic hp hperm
          · next hperm => cases h; exact ExecStmt.delete (by simpa using hperm) hp
    · -- `ExecForLoop`
      intro ω ω' cfg stele evm cond post body r h
      rw [execForLoop] at h
      split at h
      · next hc => cases h; exact ExecForLoop.falseDone hc
      · next hc => cases h; exact ExecForLoop.condRevert hc
      · next hc =>
        generalize hb : execBlock fuel o ω cfg stele evm body = p at h
        obtain ⟨oc, ω''⟩ := p
        rcases oc with (⟨s, e, v⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
        · cases h; exact ExecForLoop.bodyReturn hc (ihB hb)
        · generalize hp : execBlock fuel o ω'' cfg s e post = q at h
          obtain ⟨oc, ω₃⟩ := q
          rcases oc with (⟨s₂, e₂, v₂⟩ | ⟨s₂, e₂⟩ | ⟨s₂, e₂⟩ | ⟨s₂, e₂⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
          · cases h
          · exact ExecForLoop.iterate hc (ihB hb) (ihB hp) (ihL h)
          · cases h
          · cases h
          · cases h; exact ExecForLoop.iteratePostRevert hc (ihB hb) (ihB hp)
          · cases h
          · cases h
          · cases h; exact ExecForLoop.iteratePostStatic hc (ihB hb) (ihB hp)
          · cases h
          · cases h
          · cases h
        · cases h; exact ExecForLoop.bodyBreak hc (ihB hb)
        · generalize hp : execBlock fuel o ω'' cfg s e post = q at h
          obtain ⟨oc, ω₃⟩ := q
          rcases oc with (⟨s₂, e₂, v₂⟩ | ⟨s₂, e₂⟩ | ⟨s₂, e₂⟩ | ⟨s₂, e₂⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
          · cases h
          · exact ExecForLoop.continueIter hc (ihB hb) (ihB hp) (ihL h)
          · cases h
          · cases h
          · cases h; exact ExecForLoop.continuePostRevert hc (ihB hb) (ihB hp)
          · cases h
          · cases h
          · cases h; exact ExecForLoop.continuePostStatic hc (ihB hb) (ihB hp)
          · cases h
          · cases h
          · cases h
        · cases h; exact ExecForLoop.bodyRevert hc (ihB hb)
        · exact ((ihB hb).not_dispatchFailure.1 rfl).elim
        · exact ((ihB hb).not_dispatchFailure.2 rfl).elim
        · cases h; exact ExecForLoop.bodyStatic hc (ihB hb)
        · cases h
        · cases h
        · cases h
      · cases h
      · exact (no_stuckEval h).elim
    · -- `ExecBlock`
      intro ω ω' cfg stele evm stmts r h
      cases stmts with
      | nil => rw [execBlock] at h; cases h; exact ExecBlock.nil
      | cons stmt rest =>
        rw [execBlock] at h
        generalize hst : execStmt fuel o ω cfg stele evm stmt = p at h
        obtain ⟨oc, ω''⟩ := p
        rcases oc with (⟨s, e, v⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
        · cases h; exact ExecBlock.consReturn (ihS hst)
        · exact ExecBlock.consNormal (ihS hst) (ihB h)
        · cases h; exact ExecBlock.consBreak (ihS hst)
        · cases h; exact ExecBlock.consContinue (ihS hst)
        · cases h; exact ExecBlock.consRevert (ihS hst)
        · exact ((ihS hst).not_dispatchFailure.1 rfl).elim
        · exact ((ihS hst).not_dispatchFailure.2 rfl).elim
        · cases h; exact ExecBlock.consStatic (ihS hst)
        · cases h
        · cases h
        · cases h
    · -- `ExecFuncBody`
      intro ω ω' cfg stele evm body r h
      rw [execFuncBody] at h
      generalize hb : execBlock fuel o ω cfg stele evm body = p at h
      obtain ⟨oc, ω''⟩ := p
      rcases oc with (⟨s, e, v⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | _ | _ | _ | _) | _ | _ | _ <;> dsimp only at h
      · cases h; exact ExecFuncBody.execBlockRet (ihB hb)
      · cases h; exact ExecFuncBody.execBlockOK (ihB hb)
      · cases h; exact ExecFuncBody.execBlockBreak (ihB hb)
      · cases h; exact ExecFuncBody.execBlockContinue (ihB hb)
      · cases h; exact ExecFuncBody.execBlockRevert (ihB hb)
      · exact ((ihB hb).not_dispatchFailure.1 rfl).elim
      · exact ((ihB hb).not_dispatchFailure.2 rfl).elim
      · cases h; exact ExecFuncBody.execBlockStatic (ihB hb)
      · cases h
      · cases h
      · cases h

theorem execStmt_sound {o : Oracle fork Meter Ω} {fuel : Nat} {ω ω' : Ω} {cfg : Config}
    {stele : Frame} {evm : Evm fork Meter} {stmt : Stmt} {r : ExecResult fork Meter}
    (h : execStmt fuel o ω cfg stele evm stmt = (.result r, ω')) : ExecStmt fork cfg stele evm stmt r :=
  (exec_sound fuel).1 h

theorem execForLoop_sound {o : Oracle fork Meter Ω} {fuel : Nat} {ω ω' : Ω} {cfg : Config}
    {stele : Frame} {evm : Evm fork Meter} {cond : Expr} {post body : List Stmt} {r : ExecResult fork Meter}
    (h : execForLoop fuel o ω cfg stele evm cond post body = (.result r, ω')) :
    ExecForLoop fork cfg stele evm cond post body r :=
  (exec_sound fuel).2.1 h

theorem execBlock_sound {o : Oracle fork Meter Ω} {fuel : Nat} {ω ω' : Ω} {cfg : Config}
    {stele : Frame} {evm : Evm fork Meter} {stmts : List Stmt} {r : ExecResult fork Meter}
    (h : execBlock fuel o ω cfg stele evm stmts = (.result r, ω')) : ExecBlock fork cfg stele evm stmts r :=
  (exec_sound fuel).2.2.1 h

theorem execFuncBody_sound {o : Oracle fork Meter Ω} {fuel : Nat} {ω ω' : Ω} {cfg : Config}
    {stele : Frame} {evm : Evm fork Meter} {body : List Stmt} {r : ExecResult fork Meter}
    (h : execFuncBody fuel o ω cfg stele evm body = (.result r, ω')) :
    ExecFuncBody fork cfg stele evm body r :=
  (exec_sound fuel).2.2.2 h

/-! ## Messages -/

theorem steleExecRun_sound {o : Oracle fork Meter Ω} {fuel : Nat} {ω ω' : Ω} {cfg : Config}
    {contract : ContractDecl} {immutables : Store} {evm : Evm fork Meter}
    {r : ExecResult fork Meter} {rc : ReturnConvention}
    (h : steleExecRun fuel o ω cfg contract immutables evm = (.ran (.result r) rc, ω')) :
    steleExec fork cfg contract immutables evm r rc := by
  unfold steleExecRun at h
  dsimp only at h
  split at h
  · next transition hsel =>
    split at h
    · next callargs hdec =>
      generalize hbody : execTransitionBody fuel o ω cfg contract evm
        callargs transition.body immutables = p at h
      obtain ⟨oc, ω₀⟩ := p
      cases h
      exact steleExec.intro hsel rfl hdec (execFuncBody_sound hbody)
    · next hdec =>
      cases h
      exact steleExec.decodingFailed hsel hdec
  · next hsel =>
    split at h
    · next transition hrecv =>
      split at h
      · next hshape =>
        generalize hbody : execTransitionBody fuel o ω cfg contract evm
          ∅ transition.body immutables = p at h
        obtain ⟨oc, ω₀⟩ := p
        cases h
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hshape
        exact steleExec.receive hrecv hshape.1 hshape.2 (execFuncBody_sound hbody)
      · cases h
    · next hrecv =>
      split at h
      · next transition hfb =>
        split at h
        · next callargs rc₀ hargs hrc =>
          generalize hbody : execTransitionBody fuel o ω cfg contract evm
            callargs transition.body immutables = p at h
          obtain ⟨oc, ω₀⟩ := p
          cases h
          exact steleExec.fallback hsel hrecv hfb hargs hrc (execFuncBody_sound hbody)
        · cases h
      · next hfb =>
        cases h
        exact steleExec.noMatch (by simp [dispatchMsg, hsel, hrecv, hfb])

theorem steleCtorExecRun_sound {o : Oracle fork Meter Ω} {fuel : Nat} {ω ω' : Ω}
    {cfg : Config} {contract : ContractDecl} {args : List Value} {evm : Evm fork Meter}
    {r : ExecResult fork Meter}
    (h : steleCtorExecRun fuel o ω cfg contract args evm = some (.result r, ω')) :
    steleCtorExec fork cfg contract args evm r := by
  unfold steleCtorExecRun at h
  split at h
  · next hlen =>
    simp only [Option.some.injEq] at h
    exact steleCtorExec.intro hlen rfl (execFuncBody_sound h)
  · cases h

end Stele.Interp
