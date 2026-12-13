import EVM.Disassembly.Tree
import Lean.ToExpr
import Lean.Elab.Deriving.ToExpr

/-!
# Computing the sections

A bytecode file computes its sections when it is elaborated, with Mathlib's `eval%`:

```
noncomputable def tree : Tree := eval% Tree.ofSections (sectionsOf fooBytecode [])
```

`sectionsOf` returns the same sections as `disassemble` but is written to run fast in the
interpreter, and `Tree.ofSections` builds a balanced tree from them. The `ToExpr` instances are
what `eval%` needs to turn the result into a term.

None of this is trusted: the bytecode file checks the result against `disassemble` in the kernel.
-/

open EthLib.Base EthLib.Execution.Evm Lean

set_option autoImplicit false

deriving instance ToExpr for EthLib.Execution.Evm.Op

namespace EVM.Disassembly

deriving instance ToExpr for Instr
deriving instance ToExpr for Tree

/-- Decodes `code` from offset `pc` on, appending to `acc`. A push whose immediate starts at one of
the `sites` becomes an immutable. -/
partial def instrsFrom (code : Array UInt8) (sites : List (Nat × Nat)) (pc : Nat)
    (acc : Array (Nat × Instr)) : Array (Nat × Instr) :=
  if h : pc < code.size then
    let b := code[pc]
    let i : Instr :=
      match Op.decode b with
      | some (.push n) =>
        if n.val = 0 then .push n 0
        else match sites.lookup (pc + 1) with
          | some k => .immutable k
          | none =>
            .push n (ByteOrder.ofBE (immediate n.val (code.extract (pc + 1) (pc + 1 + n.val)).toList))
      | some o => .op o
      | none => .invalid b
    instrsFrom code sites (pc + i.width) (acc.push (pc, i))
  else acc

/-- The sections of `code`, with the pushes at `sites` as immutables. -/
def sectionsOf (code : ByteArray) (sites : List (Nat × Nat)) :
    List (Nat × List Instr) := Id.run do
  let mut out : Array (Nat × List Instr) := #[]
  let mut cur : Option (Nat × Array Instr) := none
  for (pc, i) in instrsFrom code.data sites 0 #[] do
    match cur with
    | some (o, is) =>
      if i.isJumpdest then
        out := out.push (o, is.toList)
        cur := some (pc, #[i])
      else cur := some (o, is.push i)
    | none => cur := some (pc, #[i])
  if let some (o, is) := cur then out := out.push (o, is.toList)
  return out.toList

/-- A balanced tree of `xs[lo:hi]`. -/
def Tree.ofArray (xs : Array (Nat × List Instr)) (lo hi : Nat) : Tree :=
  if lo < hi then
    .node (Tree.ofArray xs lo ((lo + hi) / 2)) xs[(lo + hi) / 2]!
      (Tree.ofArray xs ((lo + hi) / 2 + 1) hi)
  else .empty
termination_by hi - lo

/-- A balanced tree of the sections. -/
def Tree.ofSections (t : List (Nat × List Instr)) : Tree :=
  let xs := t.toArray
  Tree.ofArray xs 0 xs.size

end EVM.Disassembly
