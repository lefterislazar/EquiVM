import Examples.UniswapV2Pair.Common
import Examples.UniswapV2Pair.RuntimeBlocks_001
import Examples.UniswapV2Pair.RuntimeBlocks_002
import Examples.UniswapV2Pair.RuntimeBlocks_003
import Examples.UniswapV2Pair.RuntimeBlocks_004
import Mathlib.Tactic.IntervalCases

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

theorem uniswapSelWord_eq_of_beq (I : ExecutionEnv) (hsz : 4 ≤ I.calldata.size)
    (c0 c1 c2 c3 : UInt8) (sel : UInt256)
    (hsel : (fromBytesBigEndian [c0, c1, c2, c3] : ℕ) = sel.toNat)
    (hmatch : ((⟨#[c0, c1, c2, c3]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    uniswapSelWord I = sel := by
  exact solcSelectorWord_eq_of_beq I hsz c0 c1 c2 c3 sel hsel hmatch

/-- Uniswap V2 Pair selectors in `contract.transitions` order. -/
def uniswapSelBytes : ℕ → ByteArray
  | 0 => ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩
  | 1 => ⟨#[0x06, 0xfd, 0xde, 0x03]⟩
  | 2 => ⟨#[0x09, 0x02, 0xf1, 0xac]⟩
  | 3 => ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩
  | 4 => ⟨#[0x0d, 0xfe, 0x16, 0x81]⟩
  | 5 => ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩
  | 6 => ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩
  | 7 => ⟨#[0x30, 0xad, 0xf8, 0x1f]⟩
  | 8 => ⟨#[0x31, 0x3c, 0xe5, 0x67]⟩
  | 9 => ⟨#[0x36, 0x44, 0xe5, 0x15]⟩
  | 10 => ⟨#[0x48, 0x5c, 0xc9, 0x55]⟩
  | 11 => ⟨#[0x59, 0x09, 0xc0, 0xd5]⟩
  | 12 => ⟨#[0x5a, 0x3d, 0x54, 0x93]⟩
  | 13 => ⟨#[0x6a, 0x62, 0x78, 0x42]⟩
  | 14 => ⟨#[0x70, 0xa0, 0x82, 0x31]⟩
  | 15 => ⟨#[0x74, 0x64, 0xfc, 0x3d]⟩
  | 16 => ⟨#[0x7e, 0xce, 0xbe, 0x00]⟩
  | 17 => ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩
  | 18 => ⟨#[0x95, 0xd8, 0x9b, 0x41]⟩
  | 19 => ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩
  | 20 => ⟨#[0xba, 0x9a, 0x7a, 0x56]⟩
  | 21 => ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩
  | 22 => ⟨#[0xc4, 0x5a, 0x01, 0x55]⟩
  | 23 => ⟨#[0xd2, 0x12, 0x20, 0xa7]⟩
  | 24 => ⟨#[0xd5, 0x05, 0xac, 0xcf]⟩
  | 25 => ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩
  | _ => ⟨#[0xff, 0xf6, 0xca, 0xe9]⟩

/-! ## Stele dispatch routing

The generic `Reasoning.Dispatch` facts reduce `dispatchMsg` to the ordered transition list.  These
contract-local lemmas only attach Uniswap's selector byte facts to that generic machinery.
-/

attribute [local simp]
  uniswapSwapSelectorBytes
  uniswapNameSelectorBytes
  uniswapGetReservesSelectorBytes
  uniswapApproveSelectorBytes
  uniswapToken0SelectorBytes
  uniswapTotalSupplySelectorBytes
  uniswapTransferFromSelectorBytes
  uniswapPermitTypehashSelectorBytes
  uniswapDecimalsSelectorBytes
  uniswapDomainSeparatorSelectorBytes
  uniswapInitializeSelectorBytes
  uniswapPrice0CumulativeLastSelectorBytes
  uniswapPrice1CumulativeLastSelectorBytes
  uniswapMintSelectorBytes
  uniswapBalanceOfSelectorBytes
  uniswapKLastSelectorBytes
  uniswapNoncesSelectorBytes
  uniswapBurnSelectorBytes
  uniswapSymbolSelectorBytes
  uniswapTransferSelectorBytes
  uniswapMinimumLiquiditySelectorBytes
  uniswapSkimSelectorBytes
  uniswapFactorySelectorBytes
  uniswapToken1SelectorBytes
  uniswapPermitSelectorBytes
  uniswapAllowanceSelectorBytes
  uniswapSyncSelectorBytes

theorem uniswapDispatchSwap {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩) :
    dispatchMsg contract I.calldata = some swapTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchName {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x06, 0xfd, 0xde, 0x03]⟩) :
    dispatchMsg contract I.calldata = some nameTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x06, 0xfd, 0xde, 0x03]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchGetReserves {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x09, 0x02, 0xf1, 0xac]⟩) :
    dispatchMsg contract I.calldata = some getReservesTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x09, 0x02, 0xf1, 0xac]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchApprove {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩) :
    dispatchMsg contract I.calldata = some approveTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchToken0 {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x0d, 0xfe, 0x16, 0x81]⟩) :
    dispatchMsg contract I.calldata = some token0Transition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x0d, 0xfe, 0x16, 0x81]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchTotalSupply {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩) :
    dispatchMsg contract I.calldata = some totalSupplyTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchTransferFrom {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩) :
    dispatchMsg contract I.calldata = some transferFromTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchPermitTypehash {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x30, 0xad, 0xf8, 0x1f]⟩) :
    dispatchMsg contract I.calldata = some permitTypehashTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x30, 0xad, 0xf8, 0x1f]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchDecimals {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x31, 0x3c, 0xe5, 0x67]⟩) :
    dispatchMsg contract I.calldata = some decimalsTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x31, 0x3c, 0xe5, 0x67]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchDomainSeparator {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x36, 0x44, 0xe5, 0x15]⟩) :
    dispatchMsg contract I.calldata = some domainSeparatorTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x36, 0x44, 0xe5, 0x15]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchInitialize {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x48, 0x5c, 0xc9, 0x55]⟩) :
    dispatchMsg contract I.calldata = some initializeTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x48, 0x5c, 0xc9, 0x55]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchPrice0CumulativeLast {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x59, 0x09, 0xc0, 0xd5]⟩) :
    dispatchMsg contract I.calldata = some price0CumulativeLastTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x59, 0x09, 0xc0, 0xd5]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchPrice1CumulativeLast {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x5a, 0x3d, 0x54, 0x93]⟩) :
    dispatchMsg contract I.calldata = some price1CumulativeLastTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x5a, 0x3d, 0x54, 0x93]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchMint {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x6a, 0x62, 0x78, 0x42]⟩) :
    dispatchMsg contract I.calldata = some mintTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x6a, 0x62, 0x78, 0x42]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchBalanceOf {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x70, 0xa0, 0x82, 0x31]⟩) :
    dispatchMsg contract I.calldata = some balanceOfTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x70, 0xa0, 0x82, 0x31]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchKLast {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x74, 0x64, 0xfc, 0x3d]⟩) :
    dispatchMsg contract I.calldata = some kLastTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x74, 0x64, 0xfc, 0x3d]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchNonces {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x7e, 0xce, 0xbe, 0x00]⟩) :
    dispatchMsg contract I.calldata = some noncesTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x7e, 0xce, 0xbe, 0x00]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchBurn {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩) :
    dispatchMsg contract I.calldata = some burnTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x89, 0xaf, 0xcb, 0x44]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchSymbol {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x95, 0xd8, 0x9b, 0x41]⟩) :
    dispatchMsg contract I.calldata = some symbolTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0x95, 0xd8, 0x9b, 0x41]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchTransfer {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩) :
    dispatchMsg contract I.calldata = some transferTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchMinimumLiquidity {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xba, 0x9a, 0x7a, 0x56]⟩) :
    dispatchMsg contract I.calldata = some minimumLiquidityTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xba, 0x9a, 0x7a, 0x56]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchSkim {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩) :
    dispatchMsg contract I.calldata = some skimTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xbc, 0x25, 0xcf, 0x77]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchFactory {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xc4, 0x5a, 0x01, 0x55]⟩) :
    dispatchMsg contract I.calldata = some factoryTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xc4, 0x5a, 0x01, 0x55]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchToken1 {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xd2, 0x12, 0x20, 0xa7]⟩) :
    dispatchMsg contract I.calldata = some token1Transition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xd2, 0x12, 0x20, 0xa7]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchPermit {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xd5, 0x05, 0xac, 0xcf]⟩) :
    dispatchMsg contract I.calldata = some permitTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xd5, 0x05, 0xac, 0xcf]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchAllowance {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩) :
    dispatchMsg contract I.calldata = some allowanceTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatchSync {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xff, 0xf6, 0xca, 0xe9]⟩) :
    dispatchMsg contract I.calldata = some syncTransition := by
  have hcd : I.calldata.extract 0 4 = (⟨#[0xff, 0xf6, 0xca, 0xe9]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  simp [dispatchMsg_eq_dispatchList, contract, dispatchList, selectorOf, hcd]

theorem uniswapDispatch_none_short {cd : ByteArray} (h : cd.size < 4) :
    dispatchMsg contract cd = none := by
  rw [dispatchMsg_eq_dispatchList contract cd (by rfl)]
  change dispatchList
    [ swapTransition, nameTransition, getReservesTransition, approveTransition, token0Transition,
      totalSupplyTransition, transferFromTransition, permitTypehashTransition, decimalsTransition,
      domainSeparatorTransition, initializeTransition, price0CumulativeLastTransition,
      price1CumulativeLastTransition, mintTransition, balanceOfTransition, kLastTransition,
      noncesTransition, burnTransition, symbolTransition, transferTransition,
      minimumLiquidityTransition, skimTransition, factoryTransition, token1Transition,
      permitTransition, allowanceTransition, syncTransition ] cd = none
  exact dispatchList_none_short _ (by
    intro t ht
    simp at ht
    rcases ht with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · rw [selectorOf, uniswapSwapSelectorBytes]; rfl
    · rw [selectorOf, uniswapNameSelectorBytes]; rfl
    · rw [selectorOf, uniswapGetReservesSelectorBytes]; rfl
    · rw [selectorOf, uniswapApproveSelectorBytes]; rfl
    · rw [selectorOf, uniswapToken0SelectorBytes]; rfl
    · rw [selectorOf, uniswapTotalSupplySelectorBytes]; rfl
    · rw [selectorOf, uniswapTransferFromSelectorBytes]; rfl
    · rw [selectorOf, uniswapPermitTypehashSelectorBytes]; rfl
    · rw [selectorOf, uniswapDecimalsSelectorBytes]; rfl
    · rw [selectorOf, uniswapDomainSeparatorSelectorBytes]; rfl
    · rw [selectorOf, uniswapInitializeSelectorBytes]; rfl
    · rw [selectorOf, uniswapPrice0CumulativeLastSelectorBytes]; rfl
    · rw [selectorOf, uniswapPrice1CumulativeLastSelectorBytes]; rfl
    · rw [selectorOf, uniswapMintSelectorBytes]; rfl
    · rw [selectorOf, uniswapBalanceOfSelectorBytes]; rfl
    · rw [selectorOf, uniswapKLastSelectorBytes]; rfl
    · rw [selectorOf, uniswapNoncesSelectorBytes]; rfl
    · rw [selectorOf, uniswapBurnSelectorBytes]; rfl
    · rw [selectorOf, uniswapSymbolSelectorBytes]; rfl
    · rw [selectorOf, uniswapTransferSelectorBytes]; rfl
    · rw [selectorOf, uniswapMinimumLiquiditySelectorBytes]; rfl
    · rw [selectorOf, uniswapSkimSelectorBytes]; rfl
    · rw [selectorOf, uniswapFactorySelectorBytes]; rfl
    · rw [selectorOf, uniswapToken1SelectorBytes]; rfl
    · rw [selectorOf, uniswapPermitSelectorBytes]; rfl
    · rw [selectorOf, uniswapAllowanceSelectorBytes]; rfl
    · rw [selectorOf, uniswapSyncSelectorBytes]; rfl) h

theorem uniswapDispatch_none_nomatch {cd : ByteArray}
    (hnm : ∀ i, i < 27 → (uniswapSelBytes i == cd.extract 0 4) = false) :
    dispatchMsg contract cd = none := by
  apply dispatchMsg_none_of_all_ne (contract := contract) (cd := cd) (hfallback := by rfl)
  intro t ht
  simp [contract] at ht
  rcases ht with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · rw [selectorOf, uniswapSwapSelectorBytes]; simpa [uniswapSelBytes] using hnm 0 (by omega)
  · rw [selectorOf, uniswapNameSelectorBytes]; simpa [uniswapSelBytes] using hnm 1 (by omega)
  · rw [selectorOf, uniswapGetReservesSelectorBytes]
    simpa [uniswapSelBytes] using hnm 2 (by omega)
  · rw [selectorOf, uniswapApproveSelectorBytes]; simpa [uniswapSelBytes] using hnm 3 (by omega)
  · rw [selectorOf, uniswapToken0SelectorBytes]; simpa [uniswapSelBytes] using hnm 4 (by omega)
  · rw [selectorOf, uniswapTotalSupplySelectorBytes]
    simpa [uniswapSelBytes] using hnm 5 (by omega)
  · rw [selectorOf, uniswapTransferFromSelectorBytes]
    simpa [uniswapSelBytes] using hnm 6 (by omega)
  · rw [selectorOf, uniswapPermitTypehashSelectorBytes]
    simpa [uniswapSelBytes] using hnm 7 (by omega)
  · rw [selectorOf, uniswapDecimalsSelectorBytes]
    simpa [uniswapSelBytes] using hnm 8 (by omega)
  · rw [selectorOf, uniswapDomainSeparatorSelectorBytes]
    simpa [uniswapSelBytes] using hnm 9 (by omega)
  · rw [selectorOf, uniswapInitializeSelectorBytes]
    simpa [uniswapSelBytes] using hnm 10 (by omega)
  · rw [selectorOf, uniswapPrice0CumulativeLastSelectorBytes]
    simpa [uniswapSelBytes] using hnm 11 (by omega)
  · rw [selectorOf, uniswapPrice1CumulativeLastSelectorBytes]
    simpa [uniswapSelBytes] using hnm 12 (by omega)
  · rw [selectorOf, uniswapMintSelectorBytes]; simpa [uniswapSelBytes] using hnm 13 (by omega)
  · rw [selectorOf, uniswapBalanceOfSelectorBytes]
    simpa [uniswapSelBytes] using hnm 14 (by omega)
  · rw [selectorOf, uniswapKLastSelectorBytes]; simpa [uniswapSelBytes] using hnm 15 (by omega)
  · rw [selectorOf, uniswapNoncesSelectorBytes]; simpa [uniswapSelBytes] using hnm 16 (by omega)
  · rw [selectorOf, uniswapBurnSelectorBytes]; simpa [uniswapSelBytes] using hnm 17 (by omega)
  · rw [selectorOf, uniswapSymbolSelectorBytes]; simpa [uniswapSelBytes] using hnm 18 (by omega)
  · rw [selectorOf, uniswapTransferSelectorBytes]
    simpa [uniswapSelBytes] using hnm 19 (by omega)
  · rw [selectorOf, uniswapMinimumLiquiditySelectorBytes]
    simpa [uniswapSelBytes] using hnm 20 (by omega)
  · rw [selectorOf, uniswapSkimSelectorBytes]; simpa [uniswapSelBytes] using hnm 21 (by omega)
  · rw [selectorOf, uniswapFactorySelectorBytes]
    simpa [uniswapSelBytes] using hnm 22 (by omega)
  · rw [selectorOf, uniswapToken1SelectorBytes]
    simpa [uniswapSelBytes] using hnm 23 (by omega)
  · rw [selectorOf, uniswapPermitSelectorBytes]
    simpa [uniswapSelBytes] using hnm 24 (by omega)
  · rw [selectorOf, uniswapAllowanceSelectorBytes]
    simpa [uniswapSelBytes] using hnm 25 (by omega)
  · rw [selectorOf, uniswapSyncSelectorBytes]; simpa [uniswapSelBytes] using hnm 26 (by omega)

theorem uniswapBodyReverts_nonPayable (t : TransitionDecl) (ht : t ∈ contract.transitions)
    (evm : EVM.State) (locals : Store) (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork config contract evm locals t.body .reverted := by
  simp [contract] at ht
  rcases ht with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> exact bodyReverts_nonPayable h

/-! ## Dispatcher traces

The dispatcher is the chain of generated block summaries `uniswapV2Pair_block_0` …
`uniswapV2Pair_block_425`: the callvalue and calldata-size guards (blocks 0, 16), the selector
load and root split (block 26), the `GT` splits (43, 54, 151, 249, 261) and the `EQ` arms of each
selector group, which fall through to the no-match revert at 425. -/

open uniswapV2PairBlocks

/-- The prologue with zero callvalue and at least four bytes of calldata reaches the selector
load (pc 26). -/
theorem uniswapReachSelectorLoad {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) (UInt256.ofNat 26) []
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have r0 : RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := uniswapV2Pair_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  simp only [rd_block] at r1
  exact ⟨_, _, uniswapV2Pair_block_16_fallthrough (by rd_stack)
    (lt_four_eq_zero_of_ge hsz hsize) r1⟩

/-- Selectors below `mint`'s (`0x6a627842`) take the root split to pc 249. -/
theorem uniswapReachLow {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hroot : UInt256.gt (UInt256.ofNat 1784838210) (uniswapSelWord I) ≠ UInt256.ofNat 0) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) (UInt256.ofNat 249)
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := uniswapReachSelectorLoad (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  exact ⟨_, _, uniswapV2Pair_block_26_taken (by rd_stack) hroot r⟩

/-- The other selectors fall through the root split to pc 43. -/
theorem uniswapReachHigh {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hroot : UInt256.gt (UInt256.ofNat 1784838210) (uniswapSelWord I) = UInt256.ofNat 0) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) (UInt256.ofNat 43)
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, r⟩ := uniswapReachSelectorLoad (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  exact ⟨_, _, uniswapV2Pair_block_26_fallthrough (by rd_stack) hroot r⟩

theorem uniswapX_callvalue_ne {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  have r0 : RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  exact uniswapV2Pair_block_12 (by rd_stack)
    (uniswapV2Pair_block_0_fallthrough (by rd_stack) (isZero_eq_zero_of_ne hwv) r0)

theorem uniswapX_short {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : I.calldata.size < 4) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  have r0 : RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨0⟩ [] ByteArray.empty
      (UInt256.ofNat 0) ByteArray.empty σ 0 0 := RD.initState hcode
  have r1 := uniswapV2Pair_block_0_taken (by rd_stack) (by rw [hwv]; decide) r0
  simp only [rd_block] at r1
  exact uniswapV2Pair_block_425 (by rd_stack)
    (uniswapV2Pair_block_16_taken (by rd_stack) (lt_four_ne_zero_of_lt hsz) r1)

theorem uniswapX_noMatch {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hnm : ∀ i, i < 27 → (uniswapSelBytes i == I.calldata.extract 0 4) = false) :
    RDrev fork uniswapV2PairBytecode g (initState σ g A I) := by
  have hne (i : ℕ) (hi : i < 27) (c0 c1 c2 c3 : UInt8) (sel : ℕ)
      (hsel : (fromBytesBigEndian [c0, c1, c2, c3] : ℕ) = (UInt256.ofNat sel).toNat)
      (hbytes : uniswapSelBytes i = (⟨#[c0, c1, c2, c3]⟩ : ByteArray)) :
      UInt256.eq (UInt256.ofNat sel) (uniswapSelWord I) = UInt256.ofNat 0 := by
    dsimp [uniswapSelWord]
    rw [evmSelectorDecode hsz c0 c1 c2 c3 _ hsel]
    have hno := hnm i hi
    rw [hbytes] at hno
    simp [hno]
    rfl
  obtain ⟨_, _, r⟩ := uniswapReachSelectorLoad (σ := σ) (A := A) (g := g) hcode hwv hsz hsize
  by_cases hroot : UInt256.gt (UInt256.ofNat 1784838210) (uniswapSelWord I) = UInt256.ofNat 0
  · have r := uniswapV2Pair_block_26_fallthrough (by rd_stack) hroot r
    simp only [rd_block] at r
    by_cases h43 : UInt256.gt (UInt256.ofNat 3130686038) (uniswapSelWord I) = UInt256.ofNat 0
    · have r := uniswapV2Pair_block_43_fallthrough (by rd_stack) h43 r
      by_cases h54 : UInt256.gt (UInt256.ofNat 3524403367) (uniswapSelWord I) = UInt256.ofNat 0
      · exact uniswapV2Pair_block_425 (by rd_stack) (r
          |> uniswapV2Pair_block_54_fallthrough (by rd_stack) h54
          |> uniswapV2Pair_block_65_fallthrough (by rd_stack)
            (hne 23 (by omega) 0xd2 0x12 0x20 0xa7 _ (by decide) rfl)
          |> uniswapV2Pair_block_76_fallthrough (by rd_stack)
            (hne 24 (by omega) 0xd5 0x05 0xac 0xcf _ (by decide) rfl)
          |> uniswapV2Pair_block_87_fallthrough (by rd_stack)
            (hne 25 (by omega) 0xdd 0x62 0xed 0x3e _ (by decide) rfl)
          |> uniswapV2Pair_block_98_fallthrough (by rd_stack)
            (hne 26 (by omega) 0xff 0xf6 0xca 0xe9 _ (by decide) rfl)
          |> uniswapV2Pair_block_109 (by rd_stack))
      · exact uniswapV2Pair_block_425 (by rd_stack) (r
          |> uniswapV2Pair_block_54_taken (by rd_stack) h54
          |> uniswapV2Pair_block_113_fallthrough (by rd_stack)
            (hne 20 (by omega) 0xba 0x9a 0x7a 0x56 _ (by decide) rfl)
          |> uniswapV2Pair_block_125_fallthrough (by rd_stack)
            (hne 21 (by omega) 0xbc 0x25 0xcf 0x77 _ (by decide) rfl)
          |> uniswapV2Pair_block_136_fallthrough (by rd_stack)
            (hne 22 (by omega) 0xc4 0x5a 0x01 0x55 _ (by decide) rfl)
          |> uniswapV2Pair_block_147 (by rd_stack))
    · have r := uniswapV2Pair_block_43_taken (by rd_stack) h43 r
      by_cases h151 : UInt256.gt (UInt256.ofNat 2127478272) (uniswapSelWord I) = UInt256.ofNat 0
      · exact uniswapV2Pair_block_425 (by rd_stack) (r
          |> uniswapV2Pair_block_151_fallthrough (by rd_stack) h151
          |> uniswapV2Pair_block_163_fallthrough (by rd_stack)
            (hne 16 (by omega) 0x7e 0xce 0xbe 0x00 _ (by decide) rfl)
          |> uniswapV2Pair_block_174_fallthrough (by rd_stack)
            (hne 17 (by omega) 0x89 0xaf 0xcb 0x44 _ (by decide) rfl)
          |> uniswapV2Pair_block_185_fallthrough (by rd_stack)
            (hne 18 (by omega) 0x95 0xd8 0x9b 0x41 _ (by decide) rfl)
          |> uniswapV2Pair_block_196_fallthrough (by rd_stack)
            (hne 19 (by omega) 0xa9 0x05 0x9c 0xbb _ (by decide) rfl)
          |> uniswapV2Pair_block_207 (by rd_stack))
      · exact uniswapV2Pair_block_425 (by rd_stack) (r
          |> uniswapV2Pair_block_151_taken (by rd_stack) h151
          |> uniswapV2Pair_block_211_fallthrough (by rd_stack)
            (hne 13 (by omega) 0x6a 0x62 0x78 0x42 _ (by decide) rfl)
          |> uniswapV2Pair_block_223_fallthrough (by rd_stack)
            (hne 14 (by omega) 0x70 0xa0 0x82 0x31 _ (by decide) rfl)
          |> uniswapV2Pair_block_234_fallthrough (by rd_stack)
            (hne 15 (by omega) 0x74 0x64 0xfc 0x3d _ (by decide) rfl)
          |> uniswapV2Pair_block_245 (by rd_stack))
  · have r := uniswapV2Pair_block_26_taken (by rd_stack) hroot r
    simp only [rd_block] at r
    by_cases h249 : UInt256.gt (UInt256.ofNat 599290589) (uniswapSelWord I) = UInt256.ofNat 0
    · have r := uniswapV2Pair_block_249_fallthrough (by rd_stack) h249 r
      by_cases h261 : UInt256.gt (UInt256.ofNat 910484757) (uniswapSelWord I) = UInt256.ofNat 0
      · exact uniswapV2Pair_block_425 (by rd_stack) (r
          |> uniswapV2Pair_block_261_fallthrough (by rd_stack) h261
          |> uniswapV2Pair_block_272_fallthrough (by rd_stack)
            (hne 9 (by omega) 0x36 0x44 0xe5 0x15 _ (by decide) rfl)
          |> uniswapV2Pair_block_283_fallthrough (by rd_stack)
            (hne 10 (by omega) 0x48 0x5c 0xc9 0x55 _ (by decide) rfl)
          |> uniswapV2Pair_block_294_fallthrough (by rd_stack)
            (hne 11 (by omega) 0x59 0x09 0xc0 0xd5 _ (by decide) rfl)
          |> uniswapV2Pair_block_305_fallthrough (by rd_stack)
            (hne 12 (by omega) 0x5a 0x3d 0x54 0x93 _ (by decide) rfl)
          |> uniswapV2Pair_block_316 (by rd_stack))
      · exact uniswapV2Pair_block_425 (by rd_stack) (r
          |> uniswapV2Pair_block_261_taken (by rd_stack) h261
          |> uniswapV2Pair_block_320_fallthrough (by rd_stack)
            (hne 6 (by omega) 0x23 0xb8 0x72 0xdd _ (by decide) rfl)
          |> uniswapV2Pair_block_332_fallthrough (by rd_stack)
            (hne 7 (by omega) 0x30 0xad 0xf8 0x1f _ (by decide) rfl)
          |> uniswapV2Pair_block_343_fallthrough (by rd_stack)
            (hne 8 (by omega) 0x31 0x3c 0xe5 0x67 _ (by decide) rfl)
          |> uniswapV2Pair_block_354 (by rd_stack))
    · exact uniswapV2Pair_block_425 (by rd_stack) (r
        |> uniswapV2Pair_block_249_taken (by rd_stack) h249
        |> uniswapV2Pair_block_358_fallthrough (by rd_stack)
          (hne 0 (by omega) 0x02 0x2c 0x0d 0x9f _ (by decide) rfl)
        |> uniswapV2Pair_block_370_fallthrough (by rd_stack)
          (hne 1 (by omega) 0x06 0xfd 0xde 0x03 _ (by decide) rfl)
        |> uniswapV2Pair_block_381_fallthrough (by rd_stack)
          (hne 2 (by omega) 0x09 0x02 0xf1 0xac _ (by decide) rfl)
        |> uniswapV2Pair_block_392_fallthrough (by rd_stack)
          (hne 3 (by omega) 0x09 0x5e 0xa7 0xb3 _ (by decide) rfl)
        |> uniswapV2Pair_block_403_fallthrough (by rd_stack)
          (hne 4 (by omega) 0x0d 0xfe 0x16 0x81 _ (by decide) rfl)
        |> uniswapV2Pair_block_414_fallthrough (by rd_stack)
          (hne 5 (by omega) 0x18 0x16 0x0d 0xdd _ (by decide) rfl))

theorem uniswapNonPayable {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue ≠ ⟨0⟩) :
    runtimeRefinementFor fork config contract σ g A I := by
  exact (uniswapX_callvalue_ne (g := Sat256.ofUInt256 g) hcode hwv).reEquivElim hcode
    fun _ _ hrev => by
      by_cases hdisp : dispatchMsg contract I.calldata = none
      · exact reEquiv_noDispatch hdisp hrev
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdisp
        have htmem : t ∈ contract.transitions := by
          rw [dispatchMsg_eq_dispatchList contract I.calldata (by rfl)] at ht
          exact dispatchList_some_mem ht
        by_cases hdec : config.externalABI.decodeCalldata? (t.params.map Param.name)
            (transitionSignature t).paramTypes I.calldata = none
        · exact reEquiv_decodingFailed ht hdec hrev
        · obtain ⟨callargs, hca⟩ := Option.ne_none_iff_exists'.mp hdec
          exact reEquiv_execution ht hca
            (uniswapBodyReverts_nonPayable t htmem
              (initState σ (Sat256.ofUInt256 g) A I)
              callargs (by simp only [initState]; exact hwv))
            (by rw [hrev]; exact execResultsEquiv.revert rfl rfl)

theorem uniswapShortRevert {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz : I.calldata.size < 4) :
    runtimeRefinementFor fork config contract σ g A I := by
  exact (uniswapX_short (g := Sat256.ofUInt256 g) hcode hwv hsz).reEquivNoDispatch hcode
    (uniswapDispatch_none_short hsz)

theorem uniswapNoDispatch {σ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hnm : ∀ i, i < 27 → (uniswapSelBytes i == I.calldata.extract 0 4) = false) :
    runtimeRefinementFor fork config contract σ g A I := by
  by_cases hsz : 4 ≤ I.calldata.size
  · exact (uniswapX_noMatch (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hnm)
      |>.reEquivNoDispatch hcode (uniswapDispatch_none_nomatch hnm)
  · have hshort : I.calldata.size < 4 := by omega
    exact (uniswapX_short (g := Sat256.ofUInt256 g) hcode hwv hshort)
      |>.reEquivNoDispatch hcode (uniswapDispatch_none_short hshort)

/-- Reach the `PERMIT_TYPEHASH()` body entry through the optimized dispatcher. -/
theorem uniswapReachPermitTypehashBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x30, 0xad, 0xf8, 0x1f]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨933⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x30adf81f⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x30 0xad 0xf8 0x1f ⟨0x30adf81f⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_320_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_332_taken (by rd_stack) (by decide)⟩

/-- Reach the `decimals()` body entry through the optimized dispatcher. -/
theorem uniswapReachDecimalsBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x31, 0x3c, 0xe5, 0x67]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨941⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x313ce567⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x31 0x3c 0xe5 0x67 ⟨0x313ce567⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_320_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_332_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_343_taken (by rd_stack) (by decide)⟩

/-- Reach the `transferFrom(address,address,uint256)` body entry through the optimized dispatcher. -/
theorem uniswapReachTransferFromBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨879⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x23b872dd⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x23 0xb8 0x72 0xdd ⟨0x23b872dd⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_320_taken (by rd_stack) (by decide)⟩

/-- Reach the `DOMAIN_SEPARATOR()` body entry through the optimized dispatcher. -/
theorem uniswapReachDomainSeparatorBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x36, 0x44, 0xe5, 0x15]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨971⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x3644e515⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x36 0x44 0xe5 0x15 ⟨0x3644e515⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_272_taken (by rd_stack) (by decide)⟩

/-- Reach the `initialize(address,address)` body entry through the optimized dispatcher. -/
theorem uniswapReachInitializeBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x48, 0x5c, 0xc9, 0x55]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨979⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x485cc955⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x48 0x5c 0xc9 0x55 ⟨0x485cc955⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_272_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_283_taken (by rd_stack) (by decide)⟩

/-- Reach the `price0CumulativeLast()` body entry through the optimized dispatcher. -/
theorem uniswapReachPrice0CumulativeLastBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x59, 0x09, 0xc0, 0xd5]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1025⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x5909c0d5⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x59 0x09 0xc0 0xd5 ⟨0x5909c0d5⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_272_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_283_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_294_taken (by rd_stack) (by decide)⟩

/-- Reach the `price1CumulativeLast()` body entry through the optimized dispatcher. -/
theorem uniswapReachPrice1CumulativeLastBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x5a, 0x3d, 0x54, 0x93]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1033⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x5a3d5493⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x5a 0x3d 0x54 0x93 ⟨0x5a3d5493⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_261_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_272_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_283_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_294_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_305_taken (by rd_stack) (by decide)⟩

/-- Reach the `balanceOf(address)` body entry through the optimized dispatcher. -/
theorem uniswapReachBalanceOfBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x70, 0xa0, 0x82, 0x31]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1079⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x70a08231⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x70 0xa0 0x82 0x31 ⟨0x70a08231⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_151_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_211_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_223_taken (by rd_stack) (by decide)⟩

/-- Reach the `kLast()` body entry through the optimized dispatcher. -/
theorem uniswapReachKLastBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x74, 0x64, 0xfc, 0x3d]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1117⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x7464fc3d⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x74 0x64 0xfc 0x3d ⟨0x7464fc3d⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_151_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_211_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_223_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_234_taken (by rd_stack) (by decide)⟩

/-- Reach the `nonces(address)` body entry through the optimized dispatcher. -/
theorem uniswapReachNoncesBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x7e, 0xce, 0xbe, 0x00]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1125⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x7ecebe00⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x7e 0xce 0xbe 0x00 ⟨0x7ecebe00⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_151_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_163_taken (by rd_stack) (by decide)⟩

/-- Reach the `MINIMUM_LIQUIDITY()` body entry through the optimized dispatcher. -/
theorem uniswapReachMinimumLiquidityBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xba, 0x9a, 0x7a, 0x56]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1278⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xba9a7a56⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xba 0x9a 0x7a 0x56 ⟨0xba9a7a56⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_54_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_113_taken (by rd_stack) (by decide)⟩

/-- Reach the `factory()` body entry through the optimized dispatcher. -/
theorem uniswapReachFactoryBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xc4, 0x5a, 0x01, 0x55]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1324⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xc45a0155⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xc4 0x5a 0x01 0x55 ⟨0xc45a0155⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_54_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_113_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_125_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_136_taken (by rd_stack) (by decide)⟩

/-- Reach the `token1()` body entry through the optimized dispatcher. -/
theorem uniswapReachToken1Body {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xd2, 0x12, 0x20, 0xa7]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1332⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xd21220a7⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xd2 0x12 0x20 0xa7 ⟨0xd21220a7⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_54_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_65_taken (by rd_stack) (by decide)⟩

/-- Reach the `allowance(address,address)` body entry through the optimized dispatcher. -/
theorem uniswapReachAllowanceBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1421⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xdd62ed3e⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xdd 0x62 0xed 0x3e ⟨0xdd62ed3e⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_54_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_65_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_76_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_87_taken (by rd_stack) (by decide)⟩

/-- Reach the `sync()` body entry through the optimized dispatcher. -/
theorem uniswapReachSyncBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xff, 0xf6, 0xca, 0xe9]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1467⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xfff6cae9⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xff 0xf6 0xca 0xe9 ⟨0xfff6cae9⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_54_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_65_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_76_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_87_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_98_taken (by rd_stack) (by decide)⟩

/-- Reach the `skim(address)` body entry through the optimized dispatcher. -/
theorem uniswapReachSkimBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1286⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xbc25cf77⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xbc 0x25 0xcf 0x77 ⟨0xbc25cf77⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_54_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_113_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_125_taken (by rd_stack) (by decide)⟩

/-- Reach the `getReserves()` body entry through the optimized dispatcher. -/
theorem uniswapReachGetReservesBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x09, 0x02, 0xf1, 0xac]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨697⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x0902f1ac⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x09 0x02 0xf1 0xac ⟨0x0902f1ac⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_358_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_370_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_381_taken (by rd_stack) (by decide)⟩

/-- Reach the `token0()` body entry through the optimized dispatcher. -/
theorem uniswapReachToken0Body {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x0d, 0xfe, 0x16, 0x81]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨817⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x0dfe1681⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x0d 0xfe 0x16 0x81 ⟨0x0dfe1681⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_358_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_370_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_381_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_392_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_403_taken (by rd_stack) (by decide)⟩

/-- Reach the `approve(address,uint256)` body entry through the optimized dispatcher. -/
theorem uniswapReachApproveBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨753⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x095ea7b3⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x09 0x5e 0xa7 0xb3 ⟨0x095ea7b3⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_358_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_370_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_381_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_392_taken (by rd_stack) (by decide)⟩

/-- Reach the `totalSupply()` body entry through the optimized dispatcher. -/
theorem uniswapReachTotalSupplyBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨853⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0x18160ddd⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0x18 0x16 0x0d 0xdd ⟨0x18160ddd⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachLow hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_249_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_358_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_370_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_381_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_392_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_403_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_414_taken (by rd_stack) (by decide)⟩

/-- Reach the `transfer(address,uint256)` body entry through the optimized dispatcher. -/
theorem uniswapReachTransferBody {σ A I} {g : Sat256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ g A I) ⟨1234⟩
        [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hword : uniswapSelWord I = ⟨0xa9059cbb⟩ :=
    uniswapSelWord_eq_of_beq I hsz 0xa9 0x05 0x9c 0xbb ⟨0xa9059cbb⟩ (by decide) hsel
  obtain ⟨_, _, r⟩ := uniswapReachHigh hcode hwv hsz hsize (by rw [hword]; decide)
  rw [hword] at r ⊢
  exact ⟨_, _, r
    |> uniswapV2Pair_block_43_taken (by rd_stack) (by decide)
    |> uniswapV2Pair_block_151_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_163_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_174_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_185_fallthrough (by rd_stack) (by decide)
    |> uniswapV2Pair_block_196_taken (by rd_stack) (by decide)⟩

end UniswapV2Pair
