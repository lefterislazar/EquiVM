import Benchmarks.LeanXMSS.DiffTarget

/-!
# LeanXmssVerifier: the specification against the bytecode on the leanXMSS test vectors

```
lake env lean --run Benchmarks/LeanXMSS/VectorTest.lean [file]
```

`lake exe stele-difftest --only LeanXmssVerifier` only reaches the size check: the bytecode has
no selector, and the suite's calldata for a contract without transitions is at most 100 bytes.
This runs the suite's own comparison (`Stele.DiffTest.runCase`: the bytecode in evmlean, the
specification in the executable Stele semantics, the two results compared with the cases of
`runtimeRefinementFor`) on the test vectors of `ethereum/leanxmss-evm-verifier`, as
`ethereum/sys-asm` copies them (`HANDOFF.md` has the commits).

`file` (default `Benchmarks/LeanXMSS/vectors/cases.txt`) has a case per line,
`<path> <output> <calldata hex>`, written by `vectors/select_vectors.py`: the output is the one
of the case's `data.yaml`, and the calldata is `public_key ‖ message ‖ signature`.

A case passes when the two sides agree and they agree on what the vector says: a successful
execution exactly when the output is `true`.  `false` (the signature doesn't verify) and `null`
(a field has another size) are both a revert.  Every case that verifies is also run with call
value and in static mode, where it has to succeed too: the bytecode checks neither.

The exit status is nonzero when a case fails.
-/

open Stele Stele.DiffTest Ethereum

namespace Benchmarks.LeanXMSS.VectorTest

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => return none
  return some out

structure Vector where
  path : String
  /-- whether the vector's output is `true` -/
  verifies : Bool
  calldata : ByteArray

def parseLine (line : String) : Except String Vector :=
  match line.splitOn " " with
  | [path, output, hex] =>
      match parseHex hex with
      | none => .error s!"{path}: the calldata is not hex"
      | some calldata =>
          if output == "true" then .ok { path, verifies := true, calldata }
          else if output == "false" || output == "null" then .ok { path, verifies := false, calldata }
          else .error s!"{path}: unknown output `{output}`"
  | _ => .error s!"expected `<path> <output> <calldata hex>`: {line.take 60}"

/-- One message to the verifier, on both sides. -/
def run (calldata : ByteArray) (value : Nat := 0) (perm : Bool := true) : Verdict :=
  let t := diffTarget
  let caller := t.callers.headD t.selfAddress
  let σ := transferValue t.world caller t.selfAddress value
  (runCase t { label := "", σ, I := t.env t.runtime caller value calldata perm }).verdict

/-- The two sides agree, and on the expected outcome. -/
def passes (verifies : Bool) (v : Verdict) : Bool :=
  match v with
  | .agree how => (how == "success") == verifies
  | _ => false

def main (args : List String) : IO UInt32 := do
  let file := args.headD "Benchmarks/LeanXMSS/vectors/cases.txt"
  let lines := (← IO.FS.lines file).toList.filter (· != "")
  let mut cases := 0
  let mut successful := 0
  let mut failed := 0
  for line in lines do
    match parseLine line with
    | .error why =>
        IO.println s!"FAIL {why}"
        failed := failed + 1
    | .ok v =>
        let variants : List (String × Nat × Bool) :=
          [("", 0, true)] ++ (if v.verifies then [(" value=1", 1, true), (" static", 0, false)] else [])
        for (tag, value, perm) in variants do
          let verdict := run v.calldata value perm
          cases := cases + 1
          if passes v.verifies verdict then
            if v.verifies then successful := successful + 1
          else
            failed := failed + 1
            IO.println s!"FAIL {v.path}{tag}: expected {if v.verifies then "success" else "revert"}, {verdict.describe}"
  IO.println s!"LeanXmssVerifier vectors ({file}): {cases} cases from {lines.length} vectors, \
    {cases - failed} pass ({successful} successful), {failed} fail"
  return if failed == 0 then 0 else 1

end Benchmarks.LeanXMSS.VectorTest

def main (args : List String) : IO UInt32 := Benchmarks.LeanXMSS.VectorTest.main args
