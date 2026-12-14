import Stele.Refine
import Reasoning.SteleBody
import Reasoning.WordArithmetic
import Examples.TinyImmutable.Selectors
import Examples.TinyImmutable.ImmutableCode
import Examples.TinyImmutable.Bytecode
import Examples.TinyImmutable.CreationBytecode
import Reasoning.Dispatch
import Reasoning.Solc
import Reasoning.Immutables

/-!
# TinyImmutable — shared facts

The immutables store of a valuation `v` (`immStore v`), the runtime deployed for it
(`deployedRuntime v`, the template patched with `wordsOf (immStore v)`), the words the patched
sites push, and the Stele dispatch facts.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open Reasoning.Immutables
open TinyImmutable.Immutables

namespace TinyImmutable

set_option maxRecDepth 10000

theorem tinyImmutableBytecode_size : tinyImmutableBytecode.size = 432 := by
  decide +kernel

/-- The constructor prefix of the creation code (`creation.hex`); solc's creation code is this
    prefix followed by the runtime template. -/
theorem tinyImmutableCreationBytecode_size : tinyImmutableCreationBytecode.size = 202 := by
  decide +kernel

/-- The immutables a contract deployed with `v` runs with. -/
def immStore (v : TinyImmutables) : Store :=
  ((∅ : Store).insert "owner" (.address v.owner)).insert "scale" (.int (Int.ofNat v.scale.toNat))

@[simp] theorem immStore_get_owner (v : TinyImmutables) :
    (immStore v).get? "owner" = some (.address v.owner) := by
  grind [immStore]

@[simp] theorem immStore_get_scale (v : TinyImmutables) :
    (immStore v).get? "scale" = some (.int (Int.ofNat v.scale.toNat)) := by
  grind [immStore]

@[simp] theorem wordsOf_immStore_owner (v : TinyImmutables) :
    wordsOf (immStore v) "owner" = v.owner.toU256 :=
  wordsOf_of_get (immStore_get_owner v) rfl

@[simp] theorem wordsOf_immStore_scale (v : TinyImmutables) :
    wordsOf (immStore v) "scale" = v.scale :=
  wordsOf_of_get (immStore_get_scale v) (by
    simp only [valueToWord, pure, wordOfInt_ofNat_eq, u256_ofNat_toNat])

/-- The runtime deployed with the immutables `v`. -/
def deployedRuntime (v : TinyImmutables) : ByteArray :=
  immutableLayout.deployed tinyImmutableBytecode (immStore v)

/-- The deployed runtime is the layout's runtime for the words of `v`, the code the generated
    summaries run on. -/
theorem deployedRuntime_eq (v : TinyImmutables) :
    deployedRuntime v = immutableLayout.runtime tinyImmutableBytecode (wordsOf (immStore v)) :=
  rfl

theorem deployedRuntime_size (v : TinyImmutables) : (deployedRuntime v).size = 432 := by
  rw [deployedRuntime_eq, Examples.TinyImmutable.Bytecode.immutableRuntime_size,
    tinyImmutableBytecode_size]

theorem evalImmutable_owner {fork : Fork} {Meter : Type} [GasMeter Meter] (cfg : Config)
    (C : ContractDecl) (locals : Store) (evm : Evm fork Meter) (v : TinyImmutables) :
    evalExpr? cfg { contract := C, locals := locals, immutables := immStore v } evm
      (.immutable "owner") = .ok (.address v.owner) := by
  simp only [evalExpr?, immStore_get_owner, EvalResult.ofOption]

theorem evalImmutable_scale {fork : Fork} {Meter : Type} [GasMeter Meter] (cfg : Config)
    (C : ContractDecl) (locals : Store) (evm : Evm fork Meter) (v : TinyImmutables) :
    evalExpr? cfg { contract := C, locals := locals, immutables := immStore v } evm
      (.immutable "scale") = .ok (.int (Int.ofNat v.scale.toNat)) := by
  simp only [evalExpr?, immStore_get_scale, EvalResult.ofOption]

/-- Every patch site is a declared immutable. -/
theorem immutableLayout_keys :
    ∀ site ∈ immutableLayout.sites, site.2.2 ∈ contract.immutables.map (·.name) := by
  decide

/-- A well-typed immutables store runs as the store of some valuation. -/
theorem restrictImmutables_of_fit {imms : Store} (h : immutablesFit contract imms) :
    ∃ v, restrictImmutables contract imms = immStore v := by
  obtain ⟨vo, hvo, hfo⟩ := h ⟨"owner", .address⟩ (by simp [contract])
  obtain ⟨vs, hvs, hfs⟩ := h ⟨"scale", .int uint256Int⟩ (by simp [contract])
  simp only at hvo hvs
  cases vo <;> simp [elemValueFits] at hfo
  cases vs <;> simp [elemValueFits, uint256Int] at hfs
  rename_i a i
  have hlt : i.toNat < 2 ^ 256 := by omega
  have hword : (BitVec.ofNat 256 i.toNat).toNat = i.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hi : Int.ofNat i.toNat = i := Int.toNat_of_nonneg hfs.1
  exact ⟨⟨a, BitVec.ofNat 256 i.toNat⟩,
    by simp only [restrictImmutables, contract, List.foldl, immStore, hvo, hvs, hword, hi]⟩

/-! ## Dispatch -/

theorem ownerSelBytes_size : ownerSelBytes.size = 4 := rfl
theorem quoteSelBytes_size : quoteSelBytes.size = 4 := rfl
theorem scaleSelBytes_size : scaleSelBytes.size = 4 := rfl

theorem tinyDispatch_none_short {cd : ByteArray} (hcd : cd.size < 4) :
    dispatchMsg contract cd = none := by
  rw [dispatchMsg_eq_dispatchList contract cd]
  refine dispatchList_none_short transitions ?_ hcd
  intro t ht
  simp [transitions] at ht
  rcases ht with ht | ht | ht
  · subst t
    rw [ownerSelectorOf, ownerSelBytes_size]
  · subst t
    rw [quoteSelectorOf, quoteSelBytes_size]
  · subst t
    rw [scaleSelectorOf, scaleSelBytes_size]

theorem tinyDispatch_owner {cd : ByteArray}
    (hmatch : (ownerSelBytes == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some ownerTransition := by
  apply dispatchMsg_eq_some_of_split (pre := []) (post := [quoteTransition, scaleTransition])
    (htr := rfl)
  · intro t ht
    simp at ht
  · rw [ownerSelectorOf]
    exact hmatch

theorem tinyDispatch_quote {cd : ByteArray}
    (howner : (ownerSelBytes == cd.extract 0 4) = false)
    (hmatch : (quoteSelBytes == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some quoteTransition := by
  apply dispatchMsg_eq_some_of_split (pre := [ownerTransition]) (post := [scaleTransition])
    (htr := rfl)
  · intro t ht
    simp at ht
    subst t
    rw [ownerSelectorOf]
    exact howner
  · rw [quoteSelectorOf]
    exact hmatch

theorem tinyDispatch_scale {cd : ByteArray}
    (howner : (ownerSelBytes == cd.extract 0 4) = false)
    (hquote : (quoteSelBytes == cd.extract 0 4) = false)
    (hmatch : (scaleSelBytes == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some scaleTransition := by
  apply dispatchMsg_eq_some_of_split (pre := [ownerTransition, quoteTransition]) (post := [])
    (htr := rfl)
  · intro t ht
    simp at ht
    rcases ht with ht | ht
    · subst t
      rw [ownerSelectorOf]
      exact howner
    · subst t
      rw [quoteSelectorOf]
      exact hquote
  · rw [scaleSelectorOf]
    exact hmatch

theorem tinyDispatch_none_nomatch {cd : ByteArray}
    (howner : (ownerSelBytes == cd.extract 0 4) = false)
    (hquote : (quoteSelBytes == cd.extract 0 4) = false)
    (hscale : (scaleSelBytes == cd.extract 0 4) = false) :
    dispatchMsg contract cd = none := by
  refine dispatchMsg_none_of_all_ne (h := fun t ht => ?_)
  simp [contract, transitions] at ht
  rcases ht with ht | ht | ht
  · subst t
    rw [ownerSelectorOf]
    exact howner
  · subst t
    rw [quoteSelectorOf]
    exact hquote
  · subst t
    rw [scaleSelectorOf]
    exact hscale

/-- The `owner()` arm's `EQ` against the selector word is Stele's 4-byte comparison. -/
theorem tinyOwnerEvmSelector {fork : Fork} (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (2376452955 : U256) (solcSelectorWord msg) =
      if (ownerSelBytes == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := ownerSelBytes) rfl

/-- The `quote(uint256)` arm's `EQ`. -/
theorem tinyQuoteEvmSelector {fork : Fork} (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (3978024812 : U256) (solcSelectorWord msg) =
      if (quoteSelBytes == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := quoteSelBytes) rfl

/-- The `scale()` arm's `EQ`. -/
theorem tinyScaleEvmSelector {fork : Fork} (msg : Message fork) (hsz : 4 ≤ msg.data.size) :
    equal (4112390170 : U256) (solcSelectorWord msg) =
      if (scaleSelBytes == msg.data.extract 0 4) then 1 else 0 :=
  solcSelectorWord_equal msg hsz (sel := scaleSelBytes) rfl

/-- The owner word is a canonical address, so solc's address mask keeps it. -/
theorem tinyOwnerWord_clean (v : TinyImmutables) :
    bitwiseAnd v.owner.toU256 solcAddrMask = v.owner.toU256 :=
  solcAddrMask_clean (Address.toNat_toU256_lt v.owner)

end TinyImmutable
