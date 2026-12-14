import Examples.TinyImmutable.Common
import Examples.TinyImmutable.RuntimeBlocks
import Reasoning.Memory

/-!
# TinyImmutable — the runtime dispatcher and return paths

The bytecode runs compose the generated block summaries of `RuntimeBlocks.lean`
(`scripts/generate_rd_blocks.py --layout-term`), which run on the template patched with an
arbitrary word map `w` (`immutableLayout.runtime tinyImmutableBytecode w`); a patched `PUSH32`
pushes `w "owner"` or `w "scale"`.  The deployed runtime of a valuation is the instance
`w = wordsOf (immStore v)` (`deployedRuntime_eq`).
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.Evm.Logic (Holds)
open EthLib.Execution.State (TransactionState)
open Reasoning.Immutables
open TinyImmutable.Immutables

namespace TinyImmutable

set_option maxRecDepth 100000

variable {fork : Fork}

/-- The template patched with the word map `w`. -/
abbrev tinyRuntime (w : String → U256) : ByteArray :=
  immutableLayout.runtime tinyImmutableBytecode w

section Runs

open Examples.TinyImmutable.RuntimeBlocks

variable (hF : Fork.dencun ≤ fork) {w : String → U256} {msg : Message fork}
  {state : TransactionState} {substate : Substate} {g : Nat}
include hF

/-- `callvalue ≠ 0`: the non-payable guard reverts. -/
theorem tinyBlocksX_callvalue_ne (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  tinyImmutable_block_12 hF (by rd_ov)
    (tinyImmutable_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv)
      (RD.initState hcode hg))

/-- `callvalue = 0`: the guard jumps to pc 15, the free pointer stored. -/
theorem tinyGuard (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas) (hwv : msg.value = 0) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 15 [msg.value]
      solcFreePtrMem .empty state C :=
  ⟨_, tinyImmutable_block_0_taken hF (by rd_ov) (by rw [hwv, isZero_zero]; decide)
    (RD.initState hcode hg)⟩

/-- Call data shorter than a selector: the size check reverts. -/
theorem tinyBlocksX_short (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : msg.data.size < 4) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := tinyGuard hF (state := state) (substate := substate) hcode hg hwv
  tinyImmutable_block_63 hF (by rd_ov)
    (tinyImmutable_block_15_taken hF (by rd_ov) (lt_four_ne_zero_of_lt hsz) h)

/-- Past the size check, at the selector load (pc 25). -/
theorem tinyBlocksReachSelector (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 25 []
      solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := tinyGuard hF (state := state) (substate := substate) hcode hg hwv
  ⟨_, tinyImmutable_block_15_fallthrough hF (by rd_ov) (lt_four_eq_zero_of_ge hsz hsize) h⟩

/-- The `owner()` arm (pc 67). -/
theorem tinyBlocksReachOwnerBody (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = true) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 67
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := tinyBlocksReachSelector hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize
  ⟨_, tinyImmutable_block_25_taken hF (by rd_ov)
    (ne_of_eq_of_ne (tinyOwnerEvmSelector msg hsz) (by rw [howner]; decide)) h⟩

/-- Past the `owner()` arm, at the `quote(uint256)` arm (pc 41). -/
theorem tinyBlocksReachQuoteArm (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 41
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := tinyBlocksReachSelector hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize
  ⟨_, tinyImmutable_block_25_fallthrough hF (by rd_ov)
    ((tinyOwnerEvmSelector msg hsz).trans (by rw [howner]; rfl)) h⟩

/-- The `quote(uint256)` wrapper (pc 148). -/
theorem tinyBlocksReachQuoteBody (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false)
    (hquote : (quoteSelBytes == msg.data.extract 0 4) = true) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 148
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := tinyBlocksReachQuoteArm hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize howner
  ⟨_, tinyImmutable_block_41_taken hF (by rd_ov)
    (ne_of_eq_of_ne (tinyQuoteEvmSelector msg hsz) (by rw [hquote]; decide)) h⟩

/-- Past the `quote(uint256)` arm, at the `scale()` arm (pc 52). -/
theorem tinyBlocksReachScaleArm (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false)
    (hquote : (quoteSelBytes == msg.data.extract 0 4) = false) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 52
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := tinyBlocksReachQuoteArm hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize howner
  ⟨_, tinyImmutable_block_41_fallthrough hF (by rd_ov)
    ((tinyQuoteEvmSelector msg hsz).trans (by rw [hquote]; rfl)) h⟩

/-- The `scale()` getter (pc 181). -/
theorem tinyBlocksReachScaleBody (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false)
    (hquote : (quoteSelBytes == msg.data.extract 0 4) = false)
    (hscale : (scaleSelBytes == msg.data.extract 0 4) = true) :
    ∃ C, RD fork (tinyRuntime w) msg g (startFrame msg state substate g) 181
      [solcSelectorWord msg] solcFreePtrMem .empty state C :=
  let ⟨_, h⟩ := tinyBlocksReachScaleArm hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize howner hquote
  ⟨_, tinyImmutable_block_52_taken hF (by rd_ov)
    (ne_of_eq_of_ne (tinyScaleEvmSelector msg hsz) (by rw [hscale]; decide)) h⟩

/-- No selector matches: the fallthrough reverts. -/
theorem tinyBlocksX_noMatch (hcode : msg.code = tinyRuntime w) (hg : g ≤ msg.gas)
    (hwv : msg.value = 0) (hsz : 4 ≤ msg.data.size) (hsize : msg.data.size < 2 ^ 256)
    (howner : (ownerSelBytes == msg.data.extract 0 4) = false)
    (hquote : (quoteSelBytes == msg.data.extract 0 4) = false)
    (hscale : (scaleSelBytes == msg.data.extract 0 4) = false) :
    RDrev fork msg (startFrame msg state substate g) :=
  let ⟨_, h⟩ := tinyBlocksReachScaleArm hF (state := state) (substate := substate) hcode hg hwv
    hsz hsize howner hquote
  tinyImmutable_block_63 hF (by rd_ov)
    (tinyImmutable_block_52_fallthrough hF (by rd_ov)
      ((tinyScaleEvmSelector msg hsz).trans (by rw [hscale]; rfl)) h)

omit hF in
/-- The memory a one-word return leaves: the word at the free pointer `128`. -/
theorem tinyReturnMem (x : U256) : writeWord solcFreePtrMem 128 x = solcReturnMem x := rfl

/-- solc's one-word return tail (pc 139), from `solcReturnMem x` with the end pointer `160`. -/
theorem RD.tinyBlocksReturnWord139 {e0 : Evm fork Nat} {C : Nat} {R : List U256} {x : U256}
    (hR : R.length + 3 ≤ 1024)
    (h : RD fork (tinyRuntime w) msg g e0 139 ((32 + 128) :: R) (solcReturnMem x) .empty
      state C) :
    RDret fork msg e0 state (wordBytes x) :=
  tinyImmutable_block_139 hF hR (solcReturnMem_holds64 x) (solcReturnMem_holds128 x)
    (by rw [size_wordBytes]; decide) h

end Runs

end TinyImmutable
