import Proofs.ERC20.Balances
import Examples.ERC20.Correct
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# ERC20 contract invariant — `totalSupply = Σ balances`

The classic ERC20 supply invariant `totalSupply = Σ_a balanceOf[a]`, stated on the contract's
storage map, and its preservation by the storage maps the spec's mutating bodies produce:
`transferPostSlots`, `transferFromPostSlots`, `approveSlots`, and the constructor's `erc20CtorSlots`
(all from `Examples/ERC20`).  `Proofs.ERC20.API` lifts these to every execution of every ABI entry
point.

The sum `Σ_a balanceOf[a]` ranges over *all* addresses.  Because `Address` is a finite type
(`Vector UInt8 20`, see `Proofs.ERC20.Balances`), `∑ a : Address, balOf s a` is a genuine
`Finset.univ` sum — finitely supported automatically, with no auxiliary "set of holders" and no
new axioms.  Each theorem assumes only that the slots its call writes are not shared (`BalClean`,
`AllowClean`; the constructor also `SupplyClean`; see `Proofs.ERC20.Balances`).
-/

open Stele ABI EthLib.Base Reasoning.Theory
open scoped BigOperators

namespace ERC20

/-! ## The invariant -/

/-- The sum of every account's `balanceOf` (a `Finset.univ` sum over the finite address type). -/
noncomputable def totalBalances (s : SlotMap) : ℕ :=
  ∑ a : Address, balOf s a

/-- The ERC20 supply invariant: stored `totalSupply` equals the sum of all balances. -/
def Inv (s : SlotMap) : Prop :=
  totalSupplyVal s = totalBalances s

/-- `Inv` reads only slots: maps that read alike satisfy it alike. -/
theorem Inv_congr {s t : SlotMap} (h : ∀ k, s.load k = t.load k) : Inv s ↔ Inv t := by
  have hb : balOf s = balOf t := funext fun a => by rw [balOf, balOf, h]
  unfold Inv totalBalances totalSupplyVal
  rw [h, hb]

/-! ## Generic two-point "transfer" sum lemma

Moving `v` units from `x` to `y` (`x ≠ y`, `v ≤ f x`) leaves the total unchanged.  This is the
combinatorial heart of every balance-conserving transition. -/

theorem sum_transfer_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) {x y : α} (hxy : x ≠ y)
    (v : ℕ) (hv : v ≤ f x) :
    (∑ a, Function.update (Function.update f x (f x - v)) y (f y + v) a) = ∑ a, f a := by
  have hx' : x ∈ (Finset.univ : Finset α) \ {y} :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxy]⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ y),
      Finset.sum_update_of_mem hx']
  have hRy : (∑ a, f a) = f y + ∑ a ∈ (Finset.univ : Finset α) \ {y}, f a := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ y) f (f y), Function.update_eq_self]
  have hRx : (∑ a ∈ (Finset.univ : Finset α) \ {y}, f a)
      = f x + ∑ a ∈ ((Finset.univ : Finset α) \ {y}) \ {x}, f a := by
    rw [← Finset.sum_update_of_mem hx' f (f x), Function.update_eq_self]
  rw [hRy, hRx]
  omega

/-! ## `transfer` preserves the invariant -/

section Transfer

variable (s : SlotMap) (caller : Address) (cd : ByteArray)

/-- The recipient, as the spec decodes it. -/
abbrev transferTo (cd : ByteArray) : Address := toAddressMasked (transferToWord cd)

/-- The sender's pre-balance, as named by the spec, *is* `balOf` at the caller. -/
theorem balOf_source_eq :
    balOf s caller = (transferFromBalanceOf s caller).toNat := rfl

/-- `transfer` leaves `totalSupply` untouched: both balance writes hit `balanceOf` slots, distinct
    from the `totalSupply` slot. -/
theorem totalSupplyVal_transferPostSlots (hcs : BalClean caller) (hct : BalClean (transferTo cd)) :
    totalSupplyVal (transferPostSlots s caller cd) = totalSupplyVal s := by
  unfold totalSupplyVal transferPostSlots transferDebitSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferToSlot] using hct.ne_supply.symm),
    SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.ne_supply.symm)]

/-- The debit word's value is the sender's balance minus the transferred amount. -/
theorem transferDebitOf_toNat_balOf (henough : (transferValueWord cd).toNat ≤ balOf s caller) :
    (transferDebitOf s caller cd).toNat = balOf s caller - (transferValueWord cd).toNat :=
  transferDebitOf_toNat s caller cd henough

/-- The recipient's pre-balance, as named by the spec, *is* `balOf` at the recipient. -/
theorem transferToBalanceOf_toNat (hcs : BalClean caller) (hne : caller ≠ transferTo cd) :
    (transferToBalanceOf s caller cd).toNat = balOf s (transferTo cd) := by
  unfold transferToBalanceOf transferDebitSlots balOf
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferToSlot, transferSenderSlotI] using hcs.unshared _ (Ne.symm hne))]
  rfl

/-- Recipient's post-balance: `balOf s to + value`. -/
theorem balOf_transferPostSlots_to (hcs : BalClean caller) (hne : caller ≠ transferTo cd)
    (hfit : transferNewToNatOf s caller cd < 2 ^ 256) :
    balOf (transferPostSlots s caller cd) (transferTo cd) =
      balOf s (transferTo cd) + (transferValueWord cd).toNat := by
  rw [balOf, show erc20BalanceOfSlot (KeyValue.address (transferTo cd)) = transferToSlot cd
    from rfl]
  unfold transferPostSlots
  rw [SlotMap.load_store_self, transferNewToWordOf_toNat s caller cd hfit, transferNewToNatOf,
    transferToBalanceOf_toNat s caller cd hcs hne]

/-- Caller's post-balance: `balOf s from - value`. -/
theorem balOf_transferPostSlots_from (hct : BalClean (transferTo cd))
    (hne : caller ≠ transferTo cd) (henough : (transferValueWord cd).toNat ≤ balOf s caller) :
    balOf (transferPostSlots s caller cd) caller = balOf s caller - (transferValueWord cd).toNat := by
  rw [balOf]
  unfold transferPostSlots
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferToSlot, transferSenderSlotI] using hct.unshared _ hne)]
  unfold transferDebitSlots
  rw [show erc20BalanceOfSlot (KeyValue.address caller) = transferSenderSlotI caller from rfl,
    SlotMap.load_store_self, transferDebitOf_toNat_balOf s caller cd henough]

/-- Any third party's balance is untouched by `transfer`. -/
theorem balOf_transferPostSlots_other (hcs : BalClean caller) (hct : BalClean (transferTo cd))
    (a : Address) (hat : a ≠ transferTo cd) (has : a ≠ caller) :
    balOf (transferPostSlots s caller cd) a = balOf s a := by
  rw [balOf, balOf]
  unfold transferPostSlots transferDebitSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferToSlot] using hct.unshared a hat),
    SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.unshared a has)]

/-- **Pointwise balance effect of `transfer`** between distinct accounts: the post balances are
    exactly the pre balances with `value` moved from the caller to the recipient. -/
theorem balOf_transferPostSlots (hcs : BalClean caller) (hct : BalClean (transferTo cd))
    (hne : caller ≠ transferTo cd) (henough : (transferValueWord cd).toNat ≤ balOf s caller)
    (hfit : transferNewToNatOf s caller cd < 2 ^ 256) :
    balOf (transferPostSlots s caller cd) =
      Function.update
        (Function.update (balOf s) caller (balOf s caller - (transferValueWord cd).toNat))
        (transferTo cd) (balOf s (transferTo cd) + (transferValueWord cd).toNat) := by
  funext a
  by_cases hat : a = transferTo cd
  · rw [hat, Function.update_self, balOf_transferPostSlots_to s caller cd hcs hne hfit]
  · by_cases has : a = caller
    · rw [has, Function.update_of_ne (by rwa [← has]), Function.update_self,
        balOf_transferPostSlots_from s caller cd hct hne henough]
    · rw [Function.update_of_ne hat, Function.update_of_ne has,
        balOf_transferPostSlots_other s caller cd hcs hct a hat has]

/-! ### Self-transfer (`to = msg.sender`) -/

theorem transferToSlot_eq_of_self (hself : caller = transferTo cd) :
    transferToSlot cd = transferSenderSlotI caller := by
  simp only [transferToSlot, transferSenderSlotI, transferTo] at hself ⊢
  rw [hself]

/-- A self-transfer credits back exactly what it debited. -/
theorem transferNewToNatOf_of_self (hself : caller = transferTo cd)
    (henough : (transferValueWord cd).toNat ≤ balOf s caller) :
    transferNewToNatOf s caller cd = balOf s caller := by
  rw [transferNewToNatOf, transferToBalanceOf, transferToSlot_eq_of_self caller cd hself,
    transferDebitSlots, SlotMap.load_store_self, transferDebitOf_toNat_balOf s caller cd henough]
  omega

/-- **Pointwise balance effect of a self-transfer**: no balance changes. -/
theorem balOf_transferPostSlots_self (hcs : BalClean caller) (hself : caller = transferTo cd)
    (henough : (transferValueWord cd).toNat ≤ balOf s caller) :
    balOf (transferPostSlots s caller cd) = balOf s := by
  funext a
  by_cases ha : a = caller
  · rw [ha]
    have hfit : transferNewToNatOf s caller cd < 2 ^ 256 := by
      rw [transferNewToNatOf_of_self s caller cd hself henough]
      exact BitVec.isLt _
    rw [balOf]
    unfold transferPostSlots
    rw [show erc20BalanceOfSlot (KeyValue.address caller) = transferToSlot cd from
      (transferToSlot_eq_of_self caller cd hself).symm]
    rw [SlotMap.load_store_self, transferNewToWordOf_toNat s caller cd hfit,
      transferNewToNatOf_of_self s caller cd hself henough]
  · rw [balOf, balOf]
    unfold transferPostSlots transferDebitSlots
    rw [transferToSlot_eq_of_self caller cd hself]
    rw [SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.unshared a ha),
      SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.unshared a ha)]

/-- **`transfer` preserves the supply invariant**, for any sender and recipient (including
    `to = msg.sender`), whenever its two `require`/range checks pass. -/
theorem transfer_preserves_inv (hcs : BalClean caller) (hct : BalClean (transferTo cd))
    (henough : (transferValueWord cd).toNat ≤ balOf s caller)
    (hfit : transferNewToNatOf s caller cd < 2 ^ 256)
    (hInv : Inv s) : Inv (transferPostSlots s caller cd) := by
  unfold Inv totalBalances at *
  rw [totalSupplyVal_transferPostSlots s caller cd hcs hct, hInv]
  by_cases hself : caller = transferTo cd
  · rw [balOf_transferPostSlots_self s caller cd hcs hself henough]
  · rw [balOf_transferPostSlots s caller cd hcs hct hself henough hfit]
    exact (sum_transfer_eq (balOf s) hself (transferValueWord cd).toNat henough).symm

end Transfer

/-! ## `approve` preserves the invariant

`approve` writes only an `allowance` slot — by `AllowClean`, disjoint from every `balanceOf` slot
and from `totalSupply` — so it perturbs neither side of the invariant. -/

section Approve

variable (s : SlotMap) (caller : Address) (cd : ByteArray)

/-- The spender, as the spec decodes it. -/
abbrev approveSpender (cd : ByteArray) : Address := toAddressMasked (approveSpenderWord cd)

theorem balOf_approveSlots (hca : AllowClean caller (approveSpender cd)) (a : Address) :
    balOf (approveSlots s caller cd) a = balOf s a := by
  rw [balOf, balOf]
  unfold approveSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [approveSlot] using (hca.ne_balanceOf a).symm)]

theorem totalSupplyVal_approveSlots (hca : AllowClean caller (approveSpender cd)) :
    totalSupplyVal (approveSlots s caller cd) = totalSupplyVal s := by
  unfold totalSupplyVal approveSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [approveSlot] using hca.ne_supply.symm)]

/-- **`approve` preserves the supply invariant** (it touches no balance and not `totalSupply`). -/
theorem approve_preserves_inv (hca : AllowClean caller (approveSpender cd)) (hInv : Inv s) :
    Inv (approveSlots s caller cd) := by
  unfold Inv totalBalances at *
  rw [totalSupplyVal_approveSlots s caller cd hca, hInv]
  exact Finset.sum_congr rfl (fun a _ => (balOf_approveSlots s caller cd hca a).symm)

end Approve

/-! ## `transferFrom` preserves the invariant

`transferFrom` does everything `transfer` does — move `value` from `from` to `to` — plus a write to
the `allowance[from][msg.sender]` slot, which `AllowClean` makes disjoint from all balance slots
and from `totalSupply`.  So the balance-conservation argument is identical, with one extra
disjoint write to frame past. -/

section TransferFrom

variable (s : SlotMap) (caller : Address) (cd : ByteArray)

/-- `from` and `to`, as the spec decodes them. -/
abbrev tfFrom (cd : ByteArray) : Address := toAddressMasked (transferFromFromWord cd)
abbrev tfTo (cd : ByteArray) : Address := toAddressMasked (transferFromToWord cd)

/-- The `from` balance, read past the allowance write, is the entry balance. -/
theorem transferFromFromBalanceOf_allowanceSlots (hca : AllowClean (tfFrom cd) caller) :
    transferFromFromBalanceOf (transferFromAllowanceSlots s caller cd) cd =
      transferFromFromBalanceOf s cd := by
  unfold transferFromFromBalanceOf transferFromAllowanceSlots
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferFromFromSlot, transferFromAllowanceSlot] using
      (hca.ne_balanceOf (tfFrom cd)).symm)]

/-- The recipient's pre-balance under `transferFrom`, read through the allowance and `from` writes. -/
theorem transferFromToBalanceOf_toNat (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hft : tfFrom cd ≠ tfTo cd) :
    (transferFromToBalanceOf s caller cd).toNat = balOf s (tfTo cd) := by
  unfold transferFromToBalanceOf transferFromAfterBalanceSlots transferFromAllowanceSlots balOf
  rw [SlotMap.load_store_ne _ _
      (by simpa [transferFromToSlot, transferFromFromSlot] using hcf.unshared _ hft.symm),
    SlotMap.load_store_ne _ _
      (by simpa [transferFromToSlot, transferFromAllowanceSlot] using
        (hca.ne_balanceOf (tfTo cd)).symm)]
  rfl

/-- The `from`-balance debit value: `balOf s from - value` (read past the allowance write). -/
theorem transferFromBalanceDebitOf_toNat (hca : AllowClean (tfFrom cd) caller)
    (henough : (transferFromValueWord cd).toNat ≤ balOf s (tfFrom cd)) :
    (transferFromBalanceDebitOf (transferFromAllowanceSlots s caller cd) cd).toNat =
      balOf s (tfFrom cd) - (transferFromValueWord cd).toNat := by
  unfold transferFromBalanceDebitOf
  rw [transferFromFromBalanceOf_allowanceSlots s caller cd hca]
  exact usub_toNat henough

/-- Recipient's post-balance under `transferFrom`: `balOf s to + value`. -/
theorem balOf_transferFromPostSlots_to (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hft : tfFrom cd ≠ tfTo cd)
    (hfit : transferFromNewToNatOf s caller cd < 2 ^ 256) :
    balOf (transferFromPostSlots s caller cd) (tfTo cd) =
      balOf s (tfTo cd) + (transferFromValueWord cd).toNat := by
  rw [balOf, show erc20BalanceOfSlot (KeyValue.address (tfTo cd)) = transferFromToSlot cd
    from rfl]
  unfold transferFromPostSlots
  rw [SlotMap.load_store_self, transferFromNewToWordOf_toNat s caller cd hfit,
    transferFromNewToNatOf, transferFromToBalanceOf_toNat s caller cd hca hcf hft]

/-- Sender's (`from`) post-balance under `transferFrom`: `balOf s from - value`. -/
theorem balOf_transferFromPostSlots_from (hca : AllowClean (tfFrom cd) caller)
    (hct : BalClean (tfTo cd)) (hft : tfFrom cd ≠ tfTo cd)
    (henough : (transferFromValueWord cd).toNat ≤ balOf s (tfFrom cd)) :
    balOf (transferFromPostSlots s caller cd) (tfFrom cd) =
      balOf s (tfFrom cd) - (transferFromValueWord cd).toNat := by
  rw [balOf]
  unfold transferFromPostSlots
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferFromToSlot, transferFromFromSlot] using hct.unshared _ hft)]
  unfold transferFromAfterBalanceSlots
  rw [show erc20BalanceOfSlot (KeyValue.address (tfFrom cd)) = transferFromFromSlot cd from rfl,
    SlotMap.load_store_self, transferFromBalanceDebitOf_toNat s caller cd hca henough]

/-- Any third party's balance is untouched by `transferFrom`. -/
theorem balOf_transferFromPostSlots_other (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hct : BalClean (tfTo cd)) (a : Address)
    (hfrom : a ≠ tfFrom cd) (hto : a ≠ tfTo cd) :
    balOf (transferFromPostSlots s caller cd) a = balOf s a := by
  rw [balOf, balOf]
  unfold transferFromPostSlots transferFromAfterBalanceSlots transferFromAllowanceSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferFromToSlot] using hct.unshared a hto),
    SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.unshared a hfrom),
    SlotMap.load_store_ne _ _
      (by simpa [transferFromAllowanceSlot] using (hca.ne_balanceOf a).symm)]

/-- **Pointwise balance effect of `transferFrom`** between distinct accounts. -/
theorem balOf_transferFromPostSlots (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hct : BalClean (tfTo cd)) (hft : tfFrom cd ≠ tfTo cd)
    (henough : (transferFromValueWord cd).toNat ≤ balOf s (tfFrom cd))
    (hfit : transferFromNewToNatOf s caller cd < 2 ^ 256) :
    balOf (transferFromPostSlots s caller cd) =
      Function.update
        (Function.update (balOf s) (tfFrom cd)
          (balOf s (tfFrom cd) - (transferFromValueWord cd).toNat))
        (tfTo cd) (balOf s (tfTo cd) + (transferFromValueWord cd).toNat) := by
  funext a
  by_cases hat : a = tfTo cd
  · rw [hat, Function.update_self, balOf_transferFromPostSlots_to s caller cd hca hcf hft hfit]
  · by_cases haf : a = tfFrom cd
    · rw [haf, Function.update_of_ne (by rwa [← haf]), Function.update_self,
        balOf_transferFromPostSlots_from s caller cd hca hct hft henough]
    · rw [Function.update_of_ne hat, Function.update_of_ne haf,
        balOf_transferFromPostSlots_other s caller cd hca hcf hct a haf hat]

theorem totalSupplyVal_transferFromPostSlots (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hct : BalClean (tfTo cd)) :
    totalSupplyVal (transferFromPostSlots s caller cd) = totalSupplyVal s := by
  unfold totalSupplyVal transferFromPostSlots transferFromAfterBalanceSlots
    transferFromAllowanceSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferFromToSlot] using hct.ne_supply.symm),
    SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.ne_supply.symm),
    SlotMap.load_store_ne _ _ (by simpa [transferFromAllowanceSlot] using hca.ne_supply.symm)]

/-! ### Self-transfer (`from = to`) -/

theorem transferFromToSlot_eq_of_self (hself : tfFrom cd = tfTo cd) :
    transferFromToSlot cd = transferFromFromSlot cd := by
  simp only [transferFromToSlot, transferFromFromSlot, tfFrom, tfTo] at hself ⊢
  rw [hself]

/-- A self-`transferFrom` credits back exactly what it debited. -/
theorem transferFromNewToNatOf_of_self (hca : AllowClean (tfFrom cd) caller)
    (hself : tfFrom cd = tfTo cd)
    (henough : (transferFromValueWord cd).toNat ≤ balOf s (tfFrom cd)) :
    transferFromNewToNatOf s caller cd = balOf s (tfFrom cd) := by
  rw [transferFromNewToNatOf, transferFromToBalanceOf, transferFromToSlot_eq_of_self cd hself,
    transferFromAfterBalanceSlots, SlotMap.load_store_self,
    transferFromBalanceDebitOf_toNat s caller cd hca henough]
  omega

/-- **Pointwise balance effect of a self-`transferFrom`**: no balance changes. -/
theorem balOf_transferFromPostSlots_self (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hself : tfFrom cd = tfTo cd)
    (henough : (transferFromValueWord cd).toNat ≤ balOf s (tfFrom cd)) :
    balOf (transferFromPostSlots s caller cd) = balOf s := by
  funext a
  by_cases ha : a = tfFrom cd
  · rw [ha]
    have hfit : transferFromNewToNatOf s caller cd < 2 ^ 256 := by
      rw [transferFromNewToNatOf_of_self s caller cd hca hself henough]
      exact BitVec.isLt _
    rw [balOf]
    unfold transferFromPostSlots
    rw [show erc20BalanceOfSlot (KeyValue.address (tfFrom cd)) = transferFromToSlot cd from
      (transferFromToSlot_eq_of_self cd hself).symm]
    rw [SlotMap.load_store_self, transferFromNewToWordOf_toNat s caller cd hfit,
      transferFromNewToNatOf_of_self s caller cd hca hself henough]
  · rw [balOf, balOf]
    unfold transferFromPostSlots transferFromAfterBalanceSlots transferFromAllowanceSlots
    rw [transferFromToSlot_eq_of_self cd hself]
    rw [SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.unshared a ha),
      SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.unshared a ha),
      SlotMap.load_store_ne _ _
        (by simpa [transferFromAllowanceSlot] using (hca.ne_balanceOf a).symm)]

/-- **`transferFrom` preserves the supply invariant**, for any `from` and `to` (including
    `from = to`), whenever its checks pass. -/
theorem transferFrom_preserves_inv (hca : AllowClean (tfFrom cd) caller)
    (hcf : BalClean (tfFrom cd)) (hct : BalClean (tfTo cd))
    (henough : (transferFromValueWord cd).toNat ≤ balOf s (tfFrom cd))
    (hfit : transferFromNewToNatOf s caller cd < 2 ^ 256)
    (hInv : Inv s) : Inv (transferFromPostSlots s caller cd) := by
  unfold Inv totalBalances at *
  rw [totalSupplyVal_transferFromPostSlots s caller cd hca hcf hct, hInv]
  by_cases hself : tfFrom cd = tfTo cd
  · rw [balOf_transferFromPostSlots_self s caller cd hca hcf hself henough]
  · rw [balOf_transferFromPostSlots s caller cd hca hcf hct hself henough hfit]
    exact (sum_transfer_eq (balOf s) hself (transferFromValueWord cd).toNat henough).symm

end TransferFrom

/-! ## The constructor establishes the invariant (base case)

`constructor(initialSupply)` mints `initialSupply` to the deployer and sets `totalSupply`
(`erc20CtorSlots`, from `Examples/ERC20/Initcode`).  From a fresh deploy state (all balances zero)
the result satisfies `Inv`: the only non-zero balance is the deployer's, equal to
`totalSupply`. -/

section Constructor

variable (s : SlotMap) (caller : Address)

/-- A single mint to `x` of a state with otherwise-zero balances sums to that mint. -/
theorem totalBalances_update_zero {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (x : α)
    (v : ℕ) (hz : ∀ a, a ≠ x → f a = 0) :
    (∑ a, Function.update f x v a) = v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ x),
    Finset.sum_eq_zero (fun a ha => hz a (by simpa using (Finset.mem_sdiff.mp ha).2)), Nat.add_zero]

theorem balOf_erc20CtorSlots (v : U256) (hsup : SupplyClean) (hcd : BalClean caller) :
    balOf (erc20CtorSlots s caller v) = Function.update (balOf s) caller v.toNat := by
  funext a
  by_cases ha : a = caller
  · rw [ha, balOf]
    unfold erc20CtorSlots erc20CtorBalanceSlots
    rw [SlotMap.load_store_ne _ _ hcd.ne_supply, SlotMap.load_store_self, Function.update_self]
  · rw [Function.update_of_ne ha, balOf, balOf]
    unfold erc20CtorSlots erc20CtorBalanceSlots
    rw [SlotMap.load_store_ne _ _ (hsup a), SlotMap.load_store_ne _ _ (hcd.unshared a ha)]

theorem totalSupplyVal_erc20CtorSlots (v : U256) :
    totalSupplyVal (erc20CtorSlots s caller v) = v.toNat := by
  unfold totalSupplyVal erc20CtorSlots
  rw [SlotMap.load_store_self]

/-- **The constructor establishes `Inv`** from a fresh (all-balances-zero) deploy state. -/
theorem constructor_establishes_inv (v : U256) (hsup : SupplyClean) (hcd : BalClean caller)
    (hzero : ∀ a, balOf s a = 0) : Inv (erc20CtorSlots s caller v) := by
  unfold Inv totalBalances
  rw [totalSupplyVal_erc20CtorSlots s caller v, balOf_erc20CtorSlots s caller v hsup hcd,
    totalBalances_update_zero (balOf s) caller v.toNat (fun a _ => hzero a)]

end Constructor

end ERC20
