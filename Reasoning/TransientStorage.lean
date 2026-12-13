import Reasoning.Storage
import Reasoning.SteleBody

/-!
# Transient storage reasoning

A transient backend acts on the executing account's transient slot map (`ownTransient`), and the
result is written back with `setOwnTransient`.  The `SlotMap` load/store and Solidity encoding
lemmas of `Reasoning.Storage`/`Reasoning.PackedStorage` apply to that map unchanged.

EthLib's `TSTORE` (`TransactionState.setTransientStorage`, the state `RD.tstore` produces) is
literally a write-back of the stored map (`setOwnTransient_ownTransient_store`), and `TLOAD` reads
the map's `load` (`load_ownTransient`).  Unlike persistent storage there is no write log, so the
two meet as equal states, not only up to `EVM.StateEquiv`.
-/

open ABI EthLib.Base EthLib.Execution.Evm Stele
open EthLib.Execution.State (TransactionState StorageMap)

namespace Reasoning.Theory

variable {fork : Fork} {Meter : Type}

/-! ## The transient map of a transaction state -/

/-- The executing account's transient word: what `TLOAD slot` pushes. -/
abbrev codeOwnerTransientWord (ee : Message fork) (σ : TransactionState) (slot : U256) : U256 :=
  σ.getTransientStorage ee.currentTarget (U256.toBeBytes slot)

theorem getD_ownTransient (tx : TransactionState) (a : Address) (key : Bytes32) :
    (OwnStorage.ownTransient tx a).getD key 0 = tx.getTransientStorage a key := by
  simp only [OwnStorage.ownTransient, TransactionState.getTransientStorage, StorageMap.slot,
    Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases tx.transientStorage[a]? <;> simp

theorem load_ownTransient (tx : TransactionState) (a : Address) (k : U256) :
    (OwnStorage.ownTransient tx a).load k = tx.getTransientStorage a (U256.toBeBytes k) :=
  getD_ownTransient tx a _

@[simp] theorem ownTransient_setOwnTransient (tx : TransactionState) (a : Address) (s : SlotMap) :
    OwnStorage.ownTransient (OwnStorage.setOwnTransient tx a s) a = s := by
  simp [OwnStorage.ownTransient, OwnStorage.setOwnTransient]

theorem getTransientStorage_setOwnTransient (tx : TransactionState) (a : Address) (s : SlotMap)
    (b : Address) (key : Bytes32) :
    (OwnStorage.setOwnTransient tx a s).getTransientStorage b key =
      if b = a then s.getD key 0 else tx.getTransientStorage b key := by
  rw [← getD_ownTransient, ← getD_ownTransient]
  by_cases hb : b = a
  · subst hb; simp
  · have hcmp : compare a b ≠ .eq := fun h => hb (Std.LawfulEqCmp.eq_of_compare h).symm
    simp [OwnStorage.ownTransient, OwnStorage.setOwnTransient, hb,
      Std.ExtTreeMap.getD_insert, hcmp]

/-- A transient write-back of a stored map is EthLib's `TSTORE`. -/
theorem setOwnTransient_ownTransient_store (tx : TransactionState) (a : Address) (k v : U256) :
    OwnStorage.setOwnTransient tx a ((OwnStorage.ownTransient tx a).store k v) =
      tx.setTransientStorage a (U256.toBeBytes k) v := rfl

/-- The last transient write-back wins. -/
@[simp] theorem setOwnTransient_setOwnTransient (tx : TransactionState) (a : Address)
    (s₁ s₂ : SlotMap) :
    OwnStorage.setOwnTransient (OwnStorage.setOwnTransient tx a s₁) a s₂ =
      OwnStorage.setOwnTransient tx a s₂ := by
  simp only [OwnStorage.setOwnTransient, extTreeMap_insert_insert_self]

/-- A transient write-back of a map that differs by one store is that `TSTORE`. -/
theorem setOwnTransient_store (tx : TransactionState) (a : Address) (s : SlotMap) (k v : U256) :
    OwnStorage.setOwnTransient tx a (s.store k v) =
      (OwnStorage.setOwnTransient tx a s).setTransientStorage a (U256.toBeBytes k) v := by
  rw [← setOwnTransient_ownTransient_store, ownTransient_setOwnTransient,
    setOwnTransient_setOwnTransient]

@[simp] theorem ownStorage_setOwnTransient (tx : TransactionState) (a b : Address) (s : SlotMap) :
    OwnStorage.ownStorage (OwnStorage.setOwnTransient tx a s) b = OwnStorage.ownStorage tx b := rfl

@[simp] theorem ownTransient_setOwnStorage (tx : TransactionState) (a b : Address) (s : SlotMap) :
    OwnStorage.ownTransient (OwnStorage.setOwnStorage tx a s) b = OwnStorage.ownTransient tx b :=
  rfl

namespace StateEquiv

/-- States that read alike read alike after the same transient write-back. -/
theorem setOwnTransient {s t : TransactionState} (h : EVM.StateEquiv s t) (a : Address)
    (m : SlotMap) :
    EVM.StateEquiv (OwnStorage.setOwnTransient s a m) (OwnStorage.setOwnTransient t a m) :=
  ⟨h.accounts, h.storage, h.original, h.code, fun b k => by
    simp only [getTransientStorage_setOwnTransient, h.transient b k], h.created⟩

end StateEquiv

/-- Writing back the transient map of an account changes no read. -/
theorem stateEquiv_setOwnTransient_ownTransient (tx : TransactionState) (a : Address) :
    EVM.StateEquiv (OwnStorage.setOwnTransient tx a (OwnStorage.ownTransient tx a)) tx := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun b k => ?_, rfl⟩
  rw [getTransientStorage_setOwnTransient]
  split
  · subst b; exact getD_ownTransient tx _ k
  · rfl

/-- Transient write-backs of maps that read alike read alike. -/
theorem stateEquiv_setOwnTransient_congr (tx : TransactionState) (a : Address) {m m' : SlotMap}
    (h : ∀ key, m.getD key 0 = m'.getD key 0) :
    EVM.StateEquiv (OwnStorage.setOwnTransient tx a m) (OwnStorage.setOwnTransient tx a m') := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun b k => ?_, rfl⟩
  simp only [getTransientStorage_setOwnTransient, h]

/-! ## The executing account's transient map -/

@[simp] theorem setOwnTransient_message (evm : Evm fork Meter) (s : SlotMap) :
    (setOwnTransient evm s).message = evm.message := rfl

@[simp] theorem setOwnTransient_substate (evm : Evm fork Meter) (s : SlotMap) :
    (setOwnTransient evm s).substate = evm.substate := rfl

@[simp] theorem ownTransient_setOwnTransient_frame (evm : Evm fork Meter) (s : SlotMap) :
    ownTransient (setOwnTransient evm s) = s :=
  ownTransient_setOwnTransient evm.state _ s

@[simp] theorem setOwnTransient_setOwnTransient_frame (evm : Evm fork Meter) (s₁ s₂ : SlotMap) :
    setOwnTransient (setOwnTransient evm s₁) s₂ = setOwnTransient evm s₂ := by
  simp only [setOwnTransient, setOwnTransient_setOwnTransient]

@[simp] theorem ownStorage_setOwnTransient_frame (evm : Evm fork Meter) (s : SlotMap) :
    ownStorage (setOwnTransient evm s) = ownStorage evm := rfl

@[simp] theorem ownTransient_setOwnStorage_frame (evm : Evm fork Meter) (s : SlotMap) :
    ownTransient (setOwnStorage evm s) = ownTransient evm := rfl

/-- Writing back the executing account's transient map changes no read. -/
theorem setOwnTransient_ownTransient (evm : Evm fork Meter) :
    EVMStateEquiv (setOwnTransient evm (ownTransient evm)) evm :=
  ⟨rfl, stateEquiv_setOwnTransient_ownTransient evm.state _⟩

/-- Transient reads at entry are `TLOAD`s of the state. -/
theorem codeOwnerTransientWord_initState {σ : TransactionState} {A : Substate} {g : Meter}
    {I : Message fork} (slot : U256) :
    (ownTransient (startFrame I σ A g)).load slot = codeOwnerTransientWord I σ slot :=
  load_ownTransient σ _ slot

/-- Reads of the executing account's transient map are `TLOAD`s of the state. -/
theorem transient_load_eq_codeOwnerTransientWord (evm : Evm fork Meter) (k : U256) :
    (ownTransient evm).load k = codeOwnerTransientWord evm.message evm.state k :=
  load_ownTransient _ _ k

/-- A Stele write of one transient slot of the executing account is a `TSTORE`. -/
theorem setOwnTransient_transient_store (evm : Evm fork Meter) (k v : U256) :
    (setOwnTransient evm ((ownTransient evm).store k v)).state =
      evm.state.setTransientStorage evm.message.currentTarget (U256.toBeBytes k) v := rfl

/-- A transient write-back of a map that differs by one store is that `TSTORE`. -/
theorem setOwnTransient_store_state (evm : Evm fork Meter) (s : SlotMap) (k v : U256) :
    (setOwnTransient evm (s.store k v)).state =
      (setOwnTransient evm s).state.setTransientStorage evm.message.currentTarget
        (U256.toBeBytes k) v :=
  setOwnTransient_store evm.state _ s k v

namespace EVMStateEquiv

theorem transientLoad {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂) (k : U256) :
    (ownTransient evm₁).load k = (ownTransient evm₂).load k := by
  simp only [ownTransient, load_ownTransient, h.message, h.state.transient]

/-- Frames that read alike read alike after writing back the same transient map. -/
theorem setTransient {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂) (s : SlotMap) :
    EVMStateEquiv (setOwnTransient evm₁ s) (setOwnTransient evm₂ s) := by
  refine ⟨h.message, ?_⟩
  show EVM.StateEquiv (OwnStorage.setOwnTransient evm₁.state evm₁.message.currentTarget s)
    (OwnStorage.setOwnTransient evm₂.state evm₂.message.currentTarget s)
  rw [h.message]
  exact StateEquiv.setOwnTransient h.state _ s

/-- Storing the same word into the transient maps of frames that read alike. -/
theorem transientStore {evm₁ evm₂ : Evm fork Meter} (h : EVMStateEquiv evm₁ evm₂)
    (k : U256) {v₁ v₂ : U256} (hv : v₁ = v₂) :
    EVMStateEquiv (setOwnTransient evm₁ ((ownTransient evm₁).store k v₁))
      (setOwnTransient evm₂ ((ownTransient evm₂).store k v₂)) := by
  subst hv
  refine ⟨h.message, ?_⟩
  have ha : evm₁.message.currentTarget = evm₂.message.currentTarget :=
    congrArg (·.currentTarget) h.message
  have hm : ∀ key, ((ownTransient evm₁).store k v₁).getD key 0 =
      ((ownTransient evm₂).store k v₁).getD key 0 := fun key => by
    rw [SlotMap.getD_store, SlotMap.getD_store]
    simp only [ownTransient, getD_ownTransient, h.state.transient, ha]
  show EVM.StateEquiv
    (OwnStorage.setOwnTransient evm₁.state evm₁.message.currentTarget
      ((ownTransient evm₁).store k v₁))
    (OwnStorage.setOwnTransient evm₂.state evm₂.message.currentTarget
      ((ownTransient evm₂).store k v₁))
  rw [ha]
  exact StateEquiv.trans (StateEquiv.setOwnTransient h.state _ _)
    (stateEquiv_setOwnTransient_congr _ _ hm)

end EVMStateEquiv

/-! ## Scalar `.transient` reads and writes

The transient backend is a Solidity backend (`solidityTransientStorage!` expands to
`solidityStorageBackend`), applied to the executing account's transient map. -/

/-- Resolve a transient reference from the transient declarations. -/
theorem resolveTransientStorageRef?_ok {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty) :
    resolveTransientStorageRef? cfg stele evm slot = .ok (er, ty) := by
  unfold resolveTransientStorageRef?
  simp only [her, hty, EvalResult.ofOption, bind, EvalResult.bind, pure]

/-- Read a transient reference using a result from any configured transient backend. -/
theorem evalExpr_transient_of_read {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType} {value : Value}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty)
    (hread : cfg.transientBackend.read er ty (ownTransient evm) = .ok value) :
    evalExpr? cfg stele evm (.transient slot) = .ok value := by
  rw [evalExpr?]
  simp only [resolveTransientStorageRef?_ok her hty, bind, EvalResult.bind, hread]

/-- Write a transient reference through any configured transient backend: the backend's result
    becomes the executing account's transient map. -/
theorem assignStorageRef_transient_of_write {cfg : Config} {stele : Frame} {evm : Evm fork Meter}
    {s' : SlotMap} {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType} {value : Value}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty)
    (hwrite : cfg.transientBackend.write er ty value (ownTransient evm) = .ok s') :
    assignStorageRef? cfg stele evm .transient slot value =
      .ok (stele, setOwnTransient evm s') := by
  simp only [assignStorageRef?, resolveTransientStorageRef?_ok her hty, hwrite, bind,
    EvalResult.bind, pure]

/-- A scalar transient read collapses to a single `storageLocLoad` on the transient map. -/
theorem evalExpr_transient_scalar {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm : Evm fork Meter} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some (.elem t))
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc)) :
    evalExpr? cfg stele evm (.transient slot) = .ok (storageLocLoad (ownTransient evm) loc) :=
  evalExpr_transient_of_read her hty (by
    rw [hbackend]; exact solidityStorageBackend_read_elem layout er t _ loc hloc)

/-- A scalar transient read with an already-normalized value. -/
theorem evalExpr_transient_scalar_value {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm : Evm fork Meter} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc} {value : Value}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some (.elem t))
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hload : storageLocLoad (ownTransient evm) loc = value) :
    evalExpr? cfg stele evm (.transient slot) = .ok value := by
  rw [evalExpr_transient_scalar her hty hbackend hloc]
  exact congrArg EvalResult.ok hload

/-- A scalar transient assignment collapses to a single `storageLocStore` on the transient map,
    whose result becomes the executing account's transient map. -/
theorem assignStorageRef_transient_scalar_value {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm evm' : Evm fork Meter} {slot : StorageRef}
    {er : EvaledStorageRef} {ty : StorageType} {loc : StorageLoc} {value : Value}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty)
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore (ownTransient evm) loc value).map (setOwnTransient evm) =
      some evm') :
    assignStorageRef? cfg stele evm .transient slot value = .ok (stele, evm') := by
  cases hs : storageLocStore (ownTransient evm) loc value with
  | none => rw [hs] at hstore; cases hstore
  | some s' =>
      rw [hs] at hstore
      cases hstore
      apply assignStorageRef_transient_of_write her hty
      rw [hbackend]
      rcases hleaf with ⟨t, rfl⟩ | ⟨name, rfl⟩
      · simp [solidityStorageBackend, solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, hs,
          EvalResult.ofOption, EvalResult.bind, bind]
      · simp [solidityStorageBackend, solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, hs,
          EvalResult.ofOption, EvalResult.bind, bind]

theorem assignStorageRef_transient_scalar {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm evm' : Evm fork Meter} {slot : StorageRef}
    {er : EvaledStorageRef} {ty : StorageType} {loc : StorageLoc} {n : Int}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty)
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore (ownTransient evm) loc (.int n)).map (setOwnTransient evm) =
      some evm') :
    assignStorageRef? cfg stele evm .transient slot (.int n) = .ok (stele, evm') :=
  assignStorageRef_transient_scalar_value her hty hbackend hloc hleaf hstore

end Reasoning.Theory
