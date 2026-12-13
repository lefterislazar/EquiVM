import Examples.StringStoreLite.Spec
import Stele.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele
open EthLib.Cryptography.Hash.Exports (keccak256)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("set(string)")[0:4] = 0x4ed3885e`. -/
theorem setSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr StringStoreLite.setTransition))).extract
      0 4 = ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ := by
  have hsig : Stele.transitionSigStr StringStoreLite.setTransition = "set(string)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      StringStoreLite.setTransition, StringStoreLite.stringTy, ABI.abiToSigStr]
  rw [hsig]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("clearCurrent()")[0:4] = 0xa6dfa262`. -/
theorem clearCurrentSelectorBytes :
    (keccak256 (String.toByteArray
      (Stele.transitionSigStr StringStoreLite.clearCurrentTransition))).extract 0 4
      = ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("currentLength()")[0:4] = 0xa3d35f36`. -/
theorem currentLengthSelectorBytes :
    (keccak256 (String.toByteArray
      (Stele.transitionSigStr StringStoreLite.currentLengthGetter))).extract 0 4
      = ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ := by
  decide +kernel
