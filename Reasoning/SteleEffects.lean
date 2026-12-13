import Stele.Semantics
import Reasoning.SteleBody

/-!
# What a Stele body can do to the EVM state

A Stele execution changes the EVM state only at storage assignments and at external calls.  This
file turns that into a proof rule.  Fix a relation `R` on EVM states that is reflexive and
transitive.  If

* every assignment to a storage reference in `W` relates the state before to the state after,
* every typed external call does, and
* every low-level call whose calldata expression is in `D` does,

then every execution of a body that assigns storage only through references in `W` relates its
initial state to its final one (`ExecStmt.effects`, `ExecBlock.effects`, `ExecFuncBody.effects`).

`Effects contract B W D stmt` is the condition on the body.  It is syntactic.  It lists the
statement forms that are covered: `new`, `delegatecall`, `push`, `pop`, `delete`, storage aliases
and transient assignments are not.  A low-level call is covered when its calldata expression
satisfies `D` (`NoRaw` admits none).  It also asks that no local variable has a name in `B`.
`B` is meant to hold the names of the storage variables: a local variable with such a name could
hold a storage alias, and an assignment to the storage variable would then go through the alias.

The file also says what a storage assignment does.  An assignment to an elementary location that
succeeds writes one slot of the executing account's storage map (`assignStorageRef_storage_scalar_inv`).
Written back into EthLib's `TransactionState`, the map is what `getStorage` reads
(`load_ownStorage`, `getStorage_setOwnStorage`), so the write sets one word
(`getStorage_setOwnStorage_store`) and changes no account and no code
(`getAccountOptional_setOwnStorage`, `getCode_setOwnStorage`).
-/

namespace Reasoning.Theory

open Stele EthLib.Base
open EthLib.Execution.Evm (Evm GasMeter LawfulGasMeter)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- No local variable has a name in `B`. -/
def NoShadow (B : List Ident) (locals : Store) : Prop :=
  ∀ b ∈ B, locals.get? b = none

theorem NoShadow.insert {B : List Ident} {locals : Store} (h : NoShadow B locals)
    {name : Ident} (hname : name ∉ B) (value : Value) : NoShadow B (locals.insert name value) := by
  intro b hb
  have hne : name ≠ b := fun heq => hname (heq ▸ hb)
  have hb' : b ∉ locals := by simpa using h b hb
  simp [hne, hb']

/-- Updating a local that exists keeps `NoShadow`: its name is not in `B`. -/
theorem NoShadow.insert_of_get? {B : List Ident} {locals : Store} (h : NoShadow B locals)
    {name : Ident} {old : Value} (hold : locals.get? name = some old) (value : Value) :
    NoShadow B (locals.insert name value) := by
  refine h.insert (fun hmem => ?_) value
  rw [h name hmem] at hold
  cases hold

/-- No calldata expression: a body with `Effects … NoRaw` makes no low-level call. -/
def NoRaw : Expr → Prop := fun _ => False

mutual

/-- The statements covered by `ExecStmt.effects`.  Storage is assigned only through references
in `W`, a low-level call has its calldata expression in `D`, and no local variable is given a
name in `B`. -/
inductive Effects (contract : ContractDecl) (B : List Ident) (W : StorageRef → Prop)
    (D : Expr → Prop) : Stmt → Prop where
  | letDecl {name ty expr} : name ∉ B → Effects contract B W D (.letDecl name ty expr)
  | letGas {name} : name ∉ B → Effects contract B W D (.letGas name)
  | assignLocal {slot expr} : Effects contract B W D (.assign .localVar slot expr)
  | assignStorage {slot expr} : W slot → Effects contract B W D (.assign .storage slot expr)
  | require {cond} : Effects contract B W D (.require cond)
  | while {cond body} : EffectsBlock contract B W D body → Effects contract B W D (.while cond body)
  | for {init cond post body} : EffectsBlock contract B W D init →
      EffectsBlock contract B W D post → EffectsBlock contract B W D body →
      Effects contract B W D (.for init cond post body)
  | ite {cond thenB elseB} : EffectsBlock contract B W D thenB → EffectsBlock contract B W D elseB →
      Effects contract B W D (.ite cond thenB elseB)
  | internalCall {name args retVar} : retVar ∉ B →
      (∀ callee, lookupCallable? contract name = some callee → ∀ p ∈ callee.params, p.name ∉ B) →
      (∀ callee, lookupCallable? contract name = some callee →
        EffectsBlock contract B W D callee.body) →
      Effects contract B W D (.internalCall name args retVar)
  | externalCall {receiver name eth args retVar perm} : retVar ∉ B →
      Effects contract B W D (.externalCall receiver name eth args retVar perm)
  | checkedCall {receiver name eth args retVar onSuccess errVar onFail perm} :
      retVar ∉ B → errVar ∉ B →
      EffectsBlock contract B W D onSuccess → EffectsBlock contract B W D onFail →
      Effects contract B W D
        (.checkedCall receiver name eth args retVar onSuccess errVar onFail perm)
  | lowLevelCall {receiver eth cdata okVar dataVar perm} : okVar ∉ B → dataVar ∉ B → D cdata →
      Effects contract B W D (.lowLevelCall receiver eth cdata okVar dataVar perm)
  | return {exprs} : Effects contract B W D (.return exprs)
  | break : Effects contract B W D .break
  | continue : Effects contract B W D .continue
  | emit {name args} : Effects contract B W D (.emit name args)

/-- `Effects` for every statement of a block. -/
inductive EffectsBlock (contract : ContractDecl) (B : List Ident) (W : StorageRef → Prop)
    (D : Expr → Prop) : List Stmt → Prop where
  | nil : EffectsBlock contract B W D []
  | cons {stmt stmts} : Effects contract B W D stmt → EffectsBlock contract B W D stmts →
      EffectsBlock contract B W D (stmt :: stmts)

end

theorem EffectsBlock.append {contract : ContractDecl} {B : List Ident} {W : StorageRef → Prop}
    {s₁ s₂ : List Stmt} (h₁ : EffectsBlock contract B W D s₁) (h₂ : EffectsBlock contract B W D s₂) :
    EffectsBlock contract B W D (s₁ ++ s₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons s ss ih =>
    cases h₁ with
    | cons hs hss => exact .cons hs (ih hss)

/-- What `ExecStmt.effects` concludes about a result: if it carries a state, the frame still
belongs to the contract, no local has a name in `B`, and the state is `R`-related to the initial
one. -/
def Post (contract : ContractDecl) (B : List Ident) (R : Evm fork Meter → Evm fork Meter → Prop)
    (evm : Evm fork Meter) : ExecResult fork Meter → Prop
  | .ok s e => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .returned s e _ => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .break s e => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .continue s e => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .reverted => True
  | .noMatch => True
  | .decodingFailed => True
  | .staticViolation => True

section

variable {contract : ContractDecl} {B : List Ident} {R : Evm fork Meter → Evm fork Meter → Prop}

theorem Post.trans (htrans : ∀ x y z, R x y → R y z → R x z) {evm evm' : Evm fork Meter}
    {r : ExecResult fork Meter} (h : R evm evm') (hr : Post contract B R evm' r) : Post contract B R evm r := by
  cases r <;> first | exact trivial | exact ⟨hr.1, hr.2.1, htrans _ _ _ h hr.2.2⟩

/-- The parameters of a callee are its only locals. -/
theorem noShadow_of_bindParams {params : List FunctionParam} {args : List Value} {locals : Store}
    (h : bindParams? params args = some locals) (hparams : ∀ p ∈ params, p.name ∉ B) :
    NoShadow B locals := by
  induction params generalizing args locals with
  | nil =>
    cases args with
    | nil =>
      simp only [bindParams?, Option.some.injEq] at h
      subst h
      intro b _
      simp
    | cons _ _ => simp [bindParams?] at h
  | cons p ps ih =>
    cases args with
    | nil => simp [bindParams?] at h
    | cons v vs =>
      simp only [bindParams?] at h
      cases hrest : bindParams? ps vs with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact (ih hrest (fun q hq => hparams q (List.mem_cons_of_mem _ hq))).insert
          (hparams p (List.mem_cons_self)) v

end

/-- The state a result carries is related to the initial one. -/
theorem Post.of_resultState {contract : ContractDecl} {B : List Ident}
    {R : Evm fork Meter → Evm fork Meter → Prop} {evm evm' : Evm fork Meter} {r : ExecResult fork Meter}
    (h : Post contract B R evm r) (hr : Reasoning.Theory.resultState? r = some evm') :
    R evm evm' := by
  cases r <;> simp only [Reasoning.Theory.resultState?, Option.some.injEq, reduceCtorEq] at hr <;>
    first | (subst hr; exact h.2.2)

/-- The hypotheses of `ExecStmt.effects`: `R` is reflexive and transitive, and holds across every
assignment to a storage reference in `W` and across every typed external call. -/
structure EffectRules (fork : Fork) (cfg : Config) (contract : ContractDecl)
    (B : List Ident) (W : StorageRef → Prop) (D : Expr → Prop)
    (R : Evm fork Meter → Evm fork Meter → Prop) : Prop where
  refl : ∀ evm, R evm evm
  trans : ∀ {x y z}, R x y → R y z → R x z
  /-- An assignment to a storage reference in `W`. -/
  assign : ∀ {stele : Frame} {evm : Evm fork Meter} {slot : StorageRef} {value : Value}
    {stele' : Frame} {evm' : Evm fork Meter},
    stele.contract = contract → NoShadow B stele.locals → W slot →
    assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm') → R evm evm'
  /-- A typed external call: the calldata is the encoding of the arguments. -/
  typedCall : ∀ {evm : Evm fork Meter} {target : Address} {name : Ident} {value : ℤ}
    {args : List Value} {z : Bool} {evm' : Evm fork Meter} {out : ByteArray} {perm : Bool},
    typedCallViaEVM fork cfg evm target name value args (z, evm', out) perm → R evm evm'
  /-- A low-level call whose calldata is the value of an expression in `D`. -/
  rawCall : ∀ {stele : Frame} {evm : Evm fork Meter} {cdata : Expr} {target : Address} {value : ℤ}
    {calldata : ByteArray} {z : Bool} {evm' : Evm fork Meter} {out : ByteArray} {perm : Bool},
    stele.contract = contract → D cdata →
    evalExpr? cfg stele evm cdata = .ok (.bytes calldata) →
    callViaEVM fork evm target value calldata (z, evm', out) perm → R evm evm'

section

variable {cfg : Config} {contract : ContractDecl} {B : List Ident} {W : StorageRef → Prop}
  {D : Expr → Prop}
  {R : Evm fork Meter → Evm fork Meter → Prop}

theorem EffectRules.post_trans (rules : EffectRules fork cfg contract B W D R)
    {evm evm' : Evm fork Meter} {r : ExecResult fork Meter} (h : R evm evm') (hr : Post contract B R evm' r) :
    Post contract B R evm r :=
  Post.trans (R := R) (fun _ _ _ => rules.trans) h hr

/-- An assignment to a local changes neither the contract of the frame nor the EVM state. -/
theorem assignLocal_ok {stele stele' : Frame} {evm evm' : Evm fork Meter} {slot : StorageRef}
    {value : Value} (hns : NoShadow B stele.locals)
    (h : assignStorageRef? cfg stele evm .localVar slot value = .ok (stele', evm')) :
    stele'.contract = stele.contract ∧ NoShadow B stele'.locals ∧ evm' = evm := by
  simp only [assignStorageRef?] at h
  split at h
  · rename_i root hroot
    cases hupd : updateLocalPath? cfg stele evm root slot.steps value with
    | ok root' =>
      simp only [hupd, bind, EvalResult.bind, pure, EvalResult.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hns.insert_of_get? hroot root', rfl⟩
    | revert => simp [hupd, bind, EvalResult.bind] at h
    | error e => simp [hupd, bind, EvalResult.bind] at h
  · simp at h

/-- An assignment to storage leaves the frame alone. -/
theorem assignStorage_frame {stele stele' : Frame} {evm evm' : Evm fork Meter} {slot : StorageRef}
    {value : Value}
    (h : assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm')) :
    stele' = stele := by
  unfold assignStorageRef? at h
  cases hres : resolveStorageRef? cfg stele evm slot with
  | ok res =>
    obtain ⟨er, ty⟩ := res
    cases hw : cfg.storageBackend.write er ty value (ownStorage evm) with
    | ok s'' =>
      simp only [hres, hw, bind, EvalResult.bind, pure, EvalResult.ok.injEq, Prod.mk.injEq] at h
      exact h.1.symm
    | revert => simp [hres, hw, bind, EvalResult.bind] at h
    | error e => simp [hres, hw, bind, EvalResult.bind] at h
  | revert => simp [hres, bind, EvalResult.bind] at h
  | error e => simp [hres, bind, EvalResult.bind] at h

/-- **Effects of a statement.**  See the file header. -/
theorem ExecStmt.effects (rules : EffectRules fork cfg contract B W D R)
    {stele : Frame} {evm : Evm fork Meter} {stmt : Stmt} {r : ExecResult fork Meter}
    (h : ExecStmt fork cfg stele evm stmt r) :
    stele.contract = contract → NoShadow B stele.locals → Effects contract B W D stmt →
      Post contract B R evm r := by
  induction h using ExecStmt.rec
    (motive_2 := fun stele evm _ post body r _ =>
      stele.contract = contract → NoShadow B stele.locals → EffectsBlock contract B W D post →
        EffectsBlock contract B W D body → Post contract B R evm r)
    (motive_3 := fun stele evm body r _ =>
      stele.contract = contract → NoShadow B stele.locals → EffectsBlock contract B W D body →
        Post contract B R evm r)
    (motive_4 := fun stele evm body r _ =>
      stele.contract = contract → NoShadow B stele.locals → EffectsBlock contract B W D body →
        Post contract B R evm r)
  -- statement forms that `Effects` does not cover
  all_goals try (intro hc hns heff; cases heff; done)
  -- results without a state
  all_goals try (intros; exact True.intro)
  case letDecl =>
    intros; rename_i hc hns heff
    cases heff with
    | letDecl hname => exact ⟨hc, hns.insert hname _, rules.refl _⟩
  case letGas =>
    intros; rename_i hc hns heff
    cases heff with
    | letGas hname => exact ⟨hc, hns.insert hname _, rules.refl _⟩
  case assign =>
    intros; rename_i hassign hc hns heff
    cases heff with
    | assignLocal =>
      obtain ⟨h1, h2, h3⟩ := assignLocal_ok hns hassign
      subst h3
      exact ⟨h1.trans hc, h2, rules.refl _⟩
    | assignStorage hW =>
      have hfr := assignStorage_frame hassign
      subst hfr
      exact ⟨hc, hns, rules.assign hc hns hW hassign⟩
  case requireTrue => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case whileFalse => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case whileTrue =>
    intros; rename_i ihb ihr hc hns heff
    cases heff with
    | «while» hbody =>
      obtain ⟨hc', hns', hR⟩ := ihb hc hns hbody
      exact rules.post_trans hR (ihr hc' hns' (.while hbody))
  case whileReturn =>
    intros; rename_i ihb hc hns heff
    cases heff with
    | «while» hbody => exact ihb hc hns hbody
  case whileBreak =>
    intros; rename_i ihb hc hns heff
    cases heff with
    | «while» hbody => exact ihb hc hns hbody
  case whileContinue =>
    intros; rename_i ihb ihr hc hns heff
    cases heff with
    | «while» hbody =>
      obtain ⟨hc', hns', hR⟩ := ihb hc hns hbody
      exact rules.post_trans hR (ihr hc' hns' (.while hbody))
  case «for» =>
    intros; rename_i ihinit ihloop hc hns heff
    cases heff with
    | «for» hinit hpost hbody =>
      obtain ⟨hc', hns', hR⟩ := ihinit hc hns hinit
      exact rules.post_trans hR (ihloop hc' hns' hpost hbody)
  case forInitReturn =>
    intros; rename_i ih hc hns heff
    cases heff with
    | «for» hinit hpost hbody => exact ih hc hns hinit
  case iteTrue =>
    intros; rename_i ih hc hns heff
    cases heff with
    | ite hthen helse => exact ih hc hns hthen
  case iteFalse =>
    intros; rename_i ih hc hns heff
    cases heff with
    | ite hthen helse => exact ih hc hns helse
  case internalCallReturn =>
    intros; rename_i hlookup hbind hbody ih hc hns heff
    cases heff with
    | internalCall hret hparams hcallee =>
      rw [hc] at hlookup
      obtain ⟨-, -, hR⟩ :=
        ih hc (noShadow_of_bindParams hbind (hparams _ hlookup)) (hcallee _ hlookup)
      exact ⟨hc, hns.insert hret _, hR⟩
  case externalCallSuccess =>
    intros; rename_i hcall hdecode hc hns heff
    cases heff with
    | externalCall hret => exact ⟨hc, hns.insert hret _, rules.typedCall hcall⟩
  case checkedCallSuccess =>
    intros; rename_i hcall hdecode hblock ih hc hns heff
    cases heff with
    | checkedCall hret herr hsucc hfail =>
      exact rules.post_trans (rules.typedCall hcall) (ih hc (hns.insert hret _) hsucc)
  case checkedCallFail =>
    intros; rename_i hcall hblock ih hc hns heff
    cases heff with
    | checkedCall hret herr hsucc hfail =>
      exact rules.post_trans (rules.typedCall hcall) (ih hc (hns.insert herr _) hfail)
  case lowLevelCallSuccess =>
    intros; rename_i hdata hcall hc hns heff
    cases heff with
    | lowLevelCall hok hdat hD =>
      exact ⟨hc, (hns.insert hok _).insert hdat _, rules.rawCall hc hD hdata hcall⟩
  case lowLevelCallFailure =>
    intros; rename_i hdata hcall hc hns heff
    cases heff with
    | lowLevelCall hok hdat hD =>
      exact ⟨hc, (hns.insert hok _).insert hdat _, rules.rawCall hc hD hdata hcall⟩
  case «return» => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case «break» => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case «continue» => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case emit => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  -- the loop of a `for`
  case falseDone => rename_i hc hns hpost hbody; exact ⟨hc, hns, rules.refl _⟩
  case bodyReturn => rename_i ih hc hns hpost hbody; exact ih hc hns hbody
  case bodyBreak => rename_i ih hc hns hpost hbody; exact ih hc hns hbody
  case iterate =>
    rename_i ihb ihp ihl hc hns hpost hbody
    obtain ⟨hc₁, hns₁, hR₁⟩ := ihb hc hns hbody
    obtain ⟨hc₂, hns₂, hR₂⟩ := ihp hc₁ hns₁ hpost
    exact rules.post_trans hR₁
      (rules.post_trans hR₂ (ihl hc₂ hns₂ hpost hbody))
  case continueIter =>
    rename_i ihb ihp ihl hc hns hpost hbody
    obtain ⟨hc₁, hns₁, hR₁⟩ := ihb hc hns hbody
    obtain ⟨hc₂, hns₂, hR₂⟩ := ihp hc₁ hns₁ hpost
    exact rules.post_trans hR₁
      (rules.post_trans hR₂ (ihl hc₂ hns₂ hpost hbody))
  -- blocks
  case nil => rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case consNormal =>
    rename_i ihs ihb hc hns heff
    cases heff with
    | cons hs hss =>
      obtain ⟨hc', hns', hR⟩ := ihs hc hns hs
      exact rules.post_trans hR (ihb hc' hns' hss)
  case consReturn =>
    rename_i ih hc hns heff
    cases heff with
    | cons hs hss => exact ih hc hns hs
  case consBreak =>
    rename_i ih hc hns heff
    cases heff with
    | cons hs hss => exact ih hc hns hs
  case consContinue =>
    rename_i ih hc hns heff
    cases heff with
    | cons hs hss => exact ih hc hns hs
  -- function bodies
  case execBlockOK => rename_i ih hc hns heff; exact ih hc hns heff
  case execBlockRet => rename_i ih hc hns heff; exact ih hc hns heff
  case execBlockBreak => rename_i ih hc hns heff; exact ih hc hns heff
  case execBlockContinue => rename_i ih hc hns heff; exact ih hc hns heff

/-- **Effects of a block.** -/
theorem ExecBlock.effects (rules : EffectRules fork cfg contract B W D R)
    {stele : Frame} {evm : Evm fork Meter} {body : List Stmt} {r : ExecResult fork Meter}
    (h : ExecBlock fork cfg stele evm body r)
    (hc : stele.contract = contract) (hns : NoShadow B stele.locals)
    (heff : EffectsBlock contract B W D body) : Post contract B R evm r :=
  ExecStmt.effects rules
    (ExecStmt.iteTrue (condExpr := .boolLit true) (elseB := []) (by rw [evalExpr?]; rfl) h)
    hc hns (.ite heff .nil)

/-- **Effects of a function body.** -/
theorem ExecFuncBody.effects (rules : EffectRules fork cfg contract B W D R)
    {stele : Frame} {evm : Evm fork Meter} {body : List Stmt} {r : ExecResult fork Meter}
    (h : ExecFuncBody fork cfg stele evm body r)
    (hc : stele.contract = contract) (hns : NoShadow B stele.locals)
    (heff : EffectsBlock contract B W D body) : Post contract B R evm r := by
  cases h with
  | execBlockOK hb => have h := ExecBlock.effects rules hb hc hns heff; exact h
  | execBlockRet hb => exact ExecBlock.effects rules hb hc hns heff
  | execBlockRevert _ => exact True.intro
  | execBlockBreak hb => have h := ExecBlock.effects rules hb hc hns heff; exact h
  | execBlockContinue hb => have h := ExecBlock.effects rules hb hc hns heff; exact h
  | execBlockStatic _ => exact True.intro

/-- A function body that returns relates its initial state to its final one. -/
theorem ExecFuncBody.effects_returned (rules : EffectRules fork cfg contract B W D R)
    {stele stele' : Frame} {evm evm' : Evm fork Meter} {body : List Stmt} {ret : Option (List Value)}
    (h : ExecFuncBody fork cfg stele evm body (.returned stele' evm' ret))
    (hc : stele.contract = contract) (hns : NoShadow B stele.locals)
    (heff : EffectsBlock contract B W D body) : R evm evm' :=
  (ExecFuncBody.effects rules h hc hns heff).2.2

end

/-! ## Storage assignments

A storage backend acts on the executing account's storage map; the semantics writes the map back
into EthLib's `TransactionState` with `OwnStorage.setOwnStorage`.  The lemmas below say what such
a write is: one slot of the map (`assignStorageRef_storage_scalar_inv`), which becomes the word
that `getStorage` reads, and nothing else of the state. -/

section

open EthLib.Execution.State (TransactionState StorageMap)

/-- A successful write to a storage location is one slot write to the storage map. -/
theorem storageLocStore_some {s s' : SlotMap} {loc : StorageLoc} {value : Value}
    (h : storageLocStore s loc value = some s') :
    ∃ w, s' = s.store loc.slot w := by
  unfold storageLocStore at h
  cases hv : valueToWord value with
  | none => simp [hv, bind, Option.bind] at h
  | some word =>
    simp only [hv, bind, Option.bind, Option.some.injEq] at h
    exact ⟨_, h.symm⟩

/-- An assignment to an elementary storage location, when it succeeds, is one slot write to the
executing account's storage and leaves the frame alone. -/
theorem assignStorageRef_storage_scalar_inv {cfg : Config} {layout : StorageLayout}
    {stele stele' : Frame} {evm evm' : Evm fork Meter}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType} {loc : StorageLoc}
    {value : Value}
    (hbase : stele.locals.get? slot.base = none)
    (her : evalStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.storage er = some ty)
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (h : assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm')) :
    stele' = stele ∧ ∃ w, evm' = setOwnStorage evm ((ownStorage evm).store loc.slot w) := by
  cases hstore : storageLocStore (ownStorage evm) loc value with
  | some s'' =>
    have hok := Reasoning.Theory.assignStorageRef_storage_scalar_value hbase her hty hbackend hloc
      hleaf (evm' := setOwnStorage evm s'') (by rw [hstore]; rfl)
    rw [hok] at h
    simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨w, rfl⟩ := storageLocStore_some hstore
    exact ⟨rfl, w, rfl⟩
  | none =>
    exfalso
    rcases hleaf with ⟨t, rfl⟩ | ⟨name, rfl⟩ <;>
      simp [assignStorageRef?, Reasoning.Theory.resolveStorageRef?_ok hbase her hty, hbackend,
        solidityStorageBackend, solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, hstore,
        EvalResult.ofOption, EvalResult.bind, bind] at h

/-- The words of `words` where it has one, those of `base` elsewhere. -/
theorem getElem?_overlay (base words : SlotMap) (k : Bytes32) :
    (base.overlay words)[k]? = words[k]?.or base[k]? := by
  unfold SlotMap.overlay
  cases h : words[k]? with
  | some v =>
    rw [Std.ExtTreeMap.getElem?_insertMany_list_of_mem (k := k) Std.ReflCmp.compare_self
      Std.ExtTreeMap.distinct_keys_toList (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h)]
    rfl
  | none =>
    rw [Std.ExtTreeMap.getElem?_insertMany_list_of_contains_eq_false]
    · rfl
    · rw [Std.ExtTreeMap.map_fst_toList_eq_keys, Std.ExtTreeMap.contains_keys,
        Std.ExtTreeMap.contains_eq_isSome_getElem?, h]
      rfl

theorem slot_eq_getElem? (m : StorageMap) (a : Address) (key : Bytes32) :
    StorageMap.slot m a key = (m[a]?.getD ∅)[key]? := by
  rw [StorageMap.slot]
  cases m[a]? <;> simp

/-- The storage map of an account holds, at each key, the word that EthLib's `getStorage` reads
there. -/
theorem getD_ownStorage (tx : TransactionState) (a : Address) (key : Bytes32) :
    (OwnStorage.ownStorage tx a).getD key 0 = tx.getStorage a key := by
  simp only [OwnStorage.ownStorage, TransactionState.getStorage,
    EthLib.Execution.State.State.getStorage, Std.ExtTreeMap.getD_eq_getD_getElem? (a := key),
    Std.ExtTreeMap.getElem?_filter', slot_eq_getElem?]
  split_ifs <;>
    simp only [getElem?_overlay, Std.ExtTreeMap.getElem?_empty,
      Std.ExtTreeMap.getD_eq_getD_getElem?] <;>
    cases (tx.storageWrites[a]?.getD ∅)[key]? <;>
    cases (tx.parent.storageWrites[a]?.getD ∅)[key]? <;>
    cases (tx.parent.preState.storage[a]?.getD ∅)[key]? <;>
    simp [Option.filter] <;> split <;> simp_all

/-- A Stele storage read is a read of EthLib's `getStorage`. -/
theorem load_ownStorage (tx : TransactionState) (a : Address) (k : U256) :
    (OwnStorage.ownStorage tx a).load k = tx.getStorage a (U256.toBeBytes k) :=
  getD_ownStorage tx a _

theorem getElem?_foldl_insert (l : List Bytes32) (f : Bytes32 → U256) (m : SlotMap)
    (key : Bytes32) :
    (l.foldl (fun w k => w.insert k (f k)) m)[key]? = if key ∈ l then some (f key) else m[key]? := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Std.ExtTreeMap.getElem?_insert]
    by_cases h1 : key ∈ xs
    · simp [h1]
    · by_cases h2 : x = key
      · subst h2; simp
      · simp [h1, h2, Ne.symm h2]

/-- After `setOwnStorage`, `getStorage` reads the words of the new map at the account. -/
theorem getStorage_setOwnStorage (tx : TransactionState) (a : Address) (s : SlotMap)
    (key : Bytes32) :
    (OwnStorage.setOwnStorage tx a s).getStorage a key = s.getD key 0 := by
  have hown := getD_ownStorage tx a key
  simp only [OwnStorage.setOwnStorage]
  generalize OwnStorage.ownStorage tx a = old at hown ⊢
  have hslot : ∀ w : StorageMap, StorageMap.slot w a key = (w.getD a ∅)[key]? := by
    intro w; rw [slot_eq_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?]
  simp only [TransactionState.getStorage] at hown ⊢
  rw [hslot, Std.ExtTreeMap.getD_insert_self, getElem?_foldl_insert]
  by_cases hk : key ∈ List.filter (fun key => s.getD key 0 != old.getD key 0) (old.keys ++ s.keys)
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    rw [← hslot, ← hown]
    simp only [List.mem_filter, List.mem_append, Std.ExtTreeMap.mem_keys, bne_iff_ne, ne_eq,
      not_and] at hk
    by_cases ho : key ∈ old
    · exact (Decidable.not_not.mp (hk (Or.inl ho))).symm
    · by_cases hs : key ∈ s
      · exact (Decidable.not_not.mp (hk (Or.inr hs))).symm
      · rw [Std.ExtTreeMap.getD_eq_fallback ho, Std.ExtTreeMap.getD_eq_fallback hs]

/-- `setOwnStorage` at one account leaves the storage of the others. -/
theorem getStorage_setOwnStorage_ne (tx : TransactionState) {a b : Address} (h : b ≠ a)
    (s : SlotMap) (key : Bytes32) :
    (OwnStorage.setOwnStorage tx a s).getStorage b key = tx.getStorage b key := by
  have hslot : StorageMap.slot (OwnStorage.setOwnStorage tx a s).storageWrites b key =
      StorageMap.slot tx.storageWrites b key := by
    simp only [OwnStorage.setOwnStorage, StorageMap.slot, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm h, ite_false]
  simp only [TransactionState.getStorage, hslot]
  rfl

/-- A Stele storage write sets one word of the account's storage. -/
theorem getStorage_setOwnStorage_store (tx : TransactionState) (a : Address) (k w : U256)
    (key : Bytes32) :
    (OwnStorage.setOwnStorage tx a ((OwnStorage.ownStorage tx a).store k w)).getStorage a key =
      if key = U256.toBeBytes k then w else tx.getStorage a key := by
  rw [getStorage_setOwnStorage, SlotMap.store]
  split_ifs with hw hk hk
  · subst hk; rw [Std.ExtTreeMap.getD_erase_self, hw]
  · rw [Std.ExtTreeMap.getD_erase, getD_ownStorage]
    simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hk]
  · subst hk; rw [Std.ExtTreeMap.getD_insert_self]
  · rw [Std.ExtTreeMap.getD_insert, getD_ownStorage]
    simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hk]

/-- A Stele storage write changes no account: no balance, no nonce, no code hash. -/
theorem getAccountOptional_setOwnStorage (tx : TransactionState) (a : Address) (s : SlotMap)
    (x : Address) :
    (OwnStorage.setOwnStorage tx a s).getAccountOptional x = tx.getAccountOptional x := rfl

/-- A Stele storage write changes no code. -/
theorem getCode_setOwnStorage (tx : TransactionState) (a : Address) (s : SlotMap)
    (codeHash : Hash32) :
    (OwnStorage.setOwnStorage tx a s).getCode codeHash = tx.getCode codeHash := rfl

end

end Reasoning.Theory
