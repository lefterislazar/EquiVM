import Examples.ERC20.Spec
import Stele.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele
open EthLib.Cryptography.Hash.Exports (keccak256)

private theorem natRepr256 : Nat.repr 256 = "256" := by
  decide +kernel

private theorem erc20ApproveSigStr :
    Stele.transitionSigStr ERC20.approveTransition = "approve(address,uint256)" := by
  simp [ERC20.approveTransition, Stele.transitionSigStr, ABI.printSignature,
    transitionSignature, ERC20.uint256, ERC20.addr, ABI.abiToSigStr, ABI.elemToSigStr,
    ERC20.uint256Int, ABI.intTypeToSigStr, natRepr256]

private theorem erc20TotalSupplySigStr :
    Stele.transitionSigStr ERC20.totalSupplyTransition = "totalSupply()" := by
  rfl

private theorem erc20TransferFromSigStr :
    Stele.transitionSigStr ERC20.transferFromTransition =
      "transferFrom(address,address,uint256)" := by
  simp [ERC20.transferFromTransition, Stele.transitionSigStr, ABI.printSignature,
    transitionSignature, ERC20.uint256, ERC20.addr, ABI.abiToSigStr, ABI.elemToSigStr,
    ERC20.uint256Int, ABI.intTypeToSigStr, natRepr256]

private theorem erc20BalanceOfSigStr :
    Stele.transitionSigStr ERC20.balanceOfTransition = "balanceOf(address)" := by
  simp [ERC20.balanceOfTransition, Stele.transitionSigStr, ABI.printSignature,
    transitionSignature, ERC20.addr, ABI.abiToSigStr, ABI.elemToSigStr]

private theorem erc20TransferSigStr :
    Stele.transitionSigStr ERC20.transferTransition = "transfer(address,uint256)" := by
  simp [ERC20.transferTransition, Stele.transitionSigStr, ABI.printSignature,
    transitionSignature, ERC20.uint256, ERC20.addr, ABI.abiToSigStr, ABI.elemToSigStr,
    ERC20.uint256Int, ABI.intTypeToSigStr, natRepr256]

private theorem erc20AllowanceSigStr :
    Stele.transitionSigStr ERC20.allowanceTransition = "allowance(address,address)" := by
  simp [ERC20.allowanceTransition, Stele.transitionSigStr, ABI.printSignature,
    transitionSignature, ERC20.addr, ABI.abiToSigStr, ABI.elemToSigStr]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("approve(address,uint256)")[0:4] = 0x095ea7b3`. -/
theorem erc20ApproveSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr ERC20.approveTransition))).extract 0 4
      = ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ := by
  rw [erc20ApproveSigStr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("totalSupply()")[0:4] = 0x18160ddd`. -/
theorem erc20TotalSupplySelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr ERC20.totalSupplyTransition))).extract 0 4
      = ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ := by
  rw [erc20TotalSupplySigStr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("transferFrom(address,address,uint256)")[0:4] = 0x23b872dd`. -/
theorem erc20TransferFromSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr ERC20.transferFromTransition))).extract 0 4
      = ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ := by
  rw [erc20TransferFromSigStr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("balanceOf(address)")[0:4] = 0x70a08231`. -/
theorem erc20BalanceOfSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr ERC20.balanceOfTransition))).extract 0 4
      = ⟨#[0x70, 0xa0, 0x82, 0x31]⟩ := by
  rw [erc20BalanceOfSigStr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("transfer(address,uint256)")[0:4] = 0xa9059cbb`. -/
theorem erc20TransferSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr ERC20.transferTransition))).extract 0 4
      = ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ := by
  rw [erc20TransferSigStr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("allowance(address,address)")[0:4] = 0xdd62ed3e`. -/
theorem erc20AllowanceSelectorBytes :
    (keccak256 (String.toByteArray (Stele.transitionSigStr ERC20.allowanceTransition))).extract 0 4
      = ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ := by
  rw [erc20AllowanceSigStr]
  decide +kernel
