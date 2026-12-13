import Examples.ERC20.Spec
import Reasoning.Storage
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# ERC20 invariant — balance / totalSupply readers, slot assumptions

This is the foundation for the *spec-level* ERC20 contract invariant
`totalSupply = Σ balances` (see `Proofs.ERC20.Invariant`).  Unlike the equivalence proofs in
`Examples/ERC20`, nothing here talks about bytecode: we reason purely about the contract's storage
map (`SlotMap`), which the trusted Stele spec's bodies update with `SlotMap.store`.

It provides:

* `balOf s a` / `totalSupplyVal s` — the storage reads of `balanceOf[a]` and `totalSupply`, as `ℕ`.
* `BalClean a`, `AllowClean o s`, `SupplyClean` — the slot assumptions.  Keccak collision-freedom
  is not axiomatized; instead each invariant theorem assumes that the slots its call writes are not
  shared with another balance or with `totalSupply`.
* `Fintype` instances for `UInt8` and `Address` (`Vector UInt8 20`), so that `Σ_a` over all
  addresses is a `Finset.univ` sum.
-/

open Stele ABI EthLib.Base

/-! ## Finiteness of addresses -/

/-- `UInt8` is finite: it is `Fin 256`. -/
instance : Fintype UInt8 :=
  Fintype.ofEquiv (Fin 256)
    { toFun := UInt8.ofFin, invFun := UInt8.toFin,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Addresses (`Vector UInt8 20`) are finite: they are the functions `Fin 20 → UInt8`. -/
noncomputable instance : Fintype Address :=
  Fintype.ofEquiv (Fin 20 → UInt8)
    { toFun := Vector.ofFn, invFun := fun v i => v[i],
      left_inv := fun f => by funext i; simp,
      right_inv := fun v => by ext i hi; simp }

namespace ERC20

/-! ## Balance / totalSupply readers -/

/-- `balanceOf[a]` read from the storage map `s`, as a `ℕ`. -/
def balOf (s : SlotMap) (a : Address) : ℕ :=
  (s.load (erc20BalanceOfSlot (.address a))).toNat

/-- `totalSupply` (storage slot `2`) read from the storage map `s`, as a `ℕ`. -/
def totalSupplyVal (s : SlotMap) : ℕ :=
  (s.load 2).toNat

/-! ## Slot assumptions

The invariant reads the `totalSupply` slot (`2`) and the `balanceOf` slot of every address.  A call
can only break it through the slots it writes, so each call assumes only that those slots are not
shared.  No global injectivity is assumed: over all keys it is false (`allowance` alone has `2^320`
address pairs and only `2^256` slots). -/

/-- `balanceOf[a]`'s slot is used by `a` alone and is not the `totalSupply` slot. -/
structure BalClean (a : Address) : Prop where
  ne_supply : erc20BalanceOfSlot (.address a) ≠ (2 : U256)
  unshared : ∀ b : Address, b ≠ a →
    erc20BalanceOfSlot (.address b) ≠ erc20BalanceOfSlot (.address a)

/-- `allowance[o][s]`'s slot is neither the `totalSupply` slot nor any `balanceOf` slot. -/
structure AllowClean (o s : Address) : Prop where
  ne_supply : erc20AllowanceSlot (.address o) (.address s) ≠ (2 : U256)
  ne_balanceOf : ∀ a : Address,
    erc20AllowanceSlot (.address o) (.address s) ≠ erc20BalanceOfSlot (.address a)

/-- No `balanceOf` slot is the `totalSupply` slot.  The one global assumption; only the
    constructor needs it. -/
def SupplyClean : Prop :=
  ∀ a : Address, erc20BalanceOfSlot (.address a) ≠ (2 : U256)

end ERC20
