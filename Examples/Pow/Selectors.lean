import Examples.Pow.Spec
import Stele.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele
open EthLib.Cryptography.Hash.Exports (keccak256)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("pow2(uint256)")[0:4] = 0x442b7ffb`. -/
theorem powSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr Pow.powTransition))).extract 0 4
      = ⟨#[0x44, 0x2b, 0x7f, 0xfb]⟩ := by
  have hsig : Stele.transitionSigStr Pow.powTransition = "pow2(uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      Pow.powTransition, Pow.uint256, ABI.abiToSigStr, ABI.elemToSigStr,
      ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
  rw [hsig]
  decide +kernel
