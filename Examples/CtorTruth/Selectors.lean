import Examples.CtorTruth.Spec

/-! Selector facts (keccak of each function signature). -/

open Stele
open EthLib.Cryptography.Hash.Exports (keccak256)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The 4-byte function selector of `truth()` is `0x9e9f51d2`. -/
theorem ctorTruthSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr CtorTruth.truthTransition))).extract 0 4
      = ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ := by
  decide +kernel
