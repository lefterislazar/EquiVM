import Examples.SimpleAuction.Common
import Examples.SimpleAuction.InitcodeBlocks
import Reasoning.Constructor
import Reasoning.Storage
import Reasoning.SteleBody
import Reasoning.VyperImmutables
import Reasoning.WordArithmetic

/-! # SimpleAuction — the constructor

`constructor(uint biddingTime, address beneficiaryAddress)` rejects call value, stores
`beneficiary = beneficiaryAddress` and `auctionEndTime = block.timestamp + biddingTime` (checked),
and deploys the runtime code.

The creation code (`CreationBytecode.lean`) is hand-assembled, not solc output (see there).  Its
runs are the generated summaries of `InitcodeBlocks.lean`: call value (0 → 6, revert), overflow
(0 → 9 → 111, revert), success (0 → 9 → 92, return). -/

namespace SimpleAuction

open Stele ABI EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm.Logic (Holds holds_self)
open Reasoning.VyperImmutables (holds_append_right holds_copy copy_eq_writeWord)
open InitcodeBlocks

set_option maxRecDepth 100000

variable {fork : Fork}

/-! ## Deployment -/

/-- The initcode: the constructor prefix, then the deployed runtime. -/
def simpleAuctionInitcode : ByteArray := simpleAuctionCreationBytecode ++ simpleAuctionBytecode

/-- The ABI-encoded constructor arguments. -/
abbrev ctorArgBytes (bt : U256) (a : Address) : ByteArray := wordBytes bt ++ wordBytes a.toU256

/-- What follows the constructor prefix in a deployment: the runtime, then the arguments. -/
abbrev ctorTail (bt : U256) (a : Address) : ByteArray := simpleAuctionBytecode ++ ctorArgBytes bt a

/-- Solidity deployment accepts an in-range `uint256` and an address, appended as two words. -/
theorem simpleAuctionDeployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    simpleAuctionConfig.selfDeployment simpleAuctionInitcode args =
      some deployedInitcode →
    ∃ (bt : U256) (a : Address), args = [.int (Int.ofNat bt.toNat), .address a] ∧
      deployedInitcode = simpleAuctionCreationBytecode ++ ctorTail bt a := by
  intro h
  rcases args with _ | ⟨v, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
  · simp [simpleAuctionConfig, genSolidityConstructorDeployment, simpleAuctionContract,
      constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256,
      addr] at h
  · cases v <;>
      simp [simpleAuctionConfig, genSolidityConstructorDeployment, simpleAuctionContract,
        constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, addr,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h
  · cases v <;> cases v2 <;>
      simp [simpleAuctionConfig, genSolidityConstructorDeployment, simpleAuctionContract,
        constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, addr,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?, uint256Int] at h
    rename_i i a
    by_cases hb : 0 ≤ i ∧ i < ((EVM.twoPow 256 : Nat) : Int)
    · rw [if_pos hb] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      refine ⟨BitVec.ofNat 256 i.toNat, a, ?_, ?_⟩
      · have hlt : i.toNat < 2 ^ 256 := by
          have := hb.2; simp [EVM.twoPow] at this; omega
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hb.1]
        rw [Int.emod_eq_of_lt hb.1]; simpa [EVM.twoPow] using hb.2
      · rw [← h]
        simp [simpleAuctionInitcode, ctorArgBytes, toByteArray_eq_toBytesBE,
          List.toByteArray_append, ByteArray.append_assoc]
    · rw [if_neg hb] at h
      simp at h
  · cases v <;> cases v2 <;>
      simp [simpleAuctionConfig, genSolidityConstructorDeployment, simpleAuctionContract,
        constructorDecl, encodeABIValues?, encodeABIValuesFrom?, abiTupleHeadSize?, uint256, addr,
        staticABIEncodedSize?, isDynamicABIType, encodeABIValue?, encodeABIWord?] at h

/-! ## The Stele constructor -/

section Stele

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The constructor's parameter store. -/
abbrev ctorLocals (bt : U256) (a : Address) : Store :=
  Std.HashMap.ofList (List.zip (simpleAuctionContract.ctor.params.map Param.name)
    [.int (Int.ofNat bt.toNat), .address a])

theorem ctorLocals_eq (bt : U256) (a : Address) :
    ctorLocals bt a = (((∅ : Store).insert "biddingTime" (.int (Int.ofNat bt.toNat))).insert
      "beneficiaryAddress" (.address a)) := rfl

/-- The constructor's frame. -/
abbrev ctorF (bt : U256) (a : Address) : Frame :=
  { contract := simpleAuctionContract, locals := ctorLocals bt a, immutables := ∅ }

/-- The `beneficiary = beneficiaryAddress` write. -/
abbrev ctorAfterBeneficiary (a : Address) (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store 0 (setAddressOffset0Word ((ownStorage evm).load 0)
    a.toU256))

/-- The `auctionEndTime = block.timestamp + biddingTime` write. -/
abbrev ctorAfterEndTime (bt : U256) (evm : Evm fork Meter) : Evm fork Meter :=
  setOwnStorage evm ((ownStorage evm).store 1 (evm.message.blockEnv.timestamp + bt))

theorem evalExpr_ctor_beneficiaryAddress (bt : U256) (a : Address) (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (ctorF bt a) evm (.var "beneficiaryAddress") =
      .ok (.address a) := by
  simp only [evalExpr?, ctorLocals_eq, store_get_self, EvalResult.ofOption]

theorem evalExpr_ctor_biddingTime (bt : U256) (a : Address) (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (ctorF bt a) evm (.var "biddingTime") =
      .ok (.int (Int.ofNat bt.toNat)) := by
  simp only [evalExpr?, ctorLocals_eq, store_get_ne _ _ (by decide : ("beneficiaryAddress" ==
    "biddingTime") = false), store_get_self, EvalResult.ofOption]

theorem evalExpr_ctor_now (bt : U256) (a : Address) (evm : Evm fork Meter) :
    evalExpr? simpleAuctionConfig (ctorF bt a) evm now =
      .ok (.int (Int.ofNat evm.message.blockEnv.timestamp.toNat)) := by
  simp [now, evalExpr?, envValue, EvalResult.ofOption, pure]

theorem ctorAssignBeneficiary (bt : U256) (a : Address) (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (ctorF bt a) evm .storage beneficiaryRef (.address a) =
      .ok (ctorF bt a, ctorAfterBeneficiary a evm) := by
  refine assignStorageRef_storage_scalar_value (layout := simpleAuctionStorageLayout)
    (er := { base := "beneficiary", steps := [] })
    (hbase := by simp only [ctorLocals_eq, beneficiaryRef]; simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_beneficiary)
    (hleaf := Or.inl ⟨_, rfl⟩) ?_
  have h := storageLocStore_address_offset0 (ownStorage evm) 0 a.toU256
    (Address.toNat_toU256_lt _)
  rw [toAddressMasked_toU256] at h
  exact storageLocStore_plain h

theorem ctorAssignEndTime (bt : U256) (a : Address) (evm : Evm fork Meter) :
    assignStorageRef? simpleAuctionConfig (ctorF bt a) evm .storage auctionEndTimeRef
        (.int (Int.ofNat (evm.message.blockEnv.timestamp + bt).toNat)) =
      .ok (ctorF bt a, ctorAfterEndTime bt evm) :=
  assignStorageRef_storage_scalar (layout := simpleAuctionStorageLayout)
    (er := { base := "auctionEndTime", steps := [] })
    (hbase := by simp only [ctorLocals_eq, auctionEndTimeRef]; simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, auctionEndTimeRef, EvalResult.bind,
      pure, bind])
    (hty := rfl) (hbackend := rfl) (hloc := simpleAuctionConfig_storage_auctionEndTime)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_uint256 (ownStorage evm) 1 _))

theorem simpleAuctionSteleCtorExecReverts_nonpayable (bt : U256) (a : Address)
    (evm : Evm fork Meter) (hv : evm.message.value ≠ 0) :
    steleCtorExec fork simpleAuctionConfig simpleAuctionContract
      [.int (Int.ofNat bt.toNat), .address a] evm .reverted := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact bodyReverts_nonPayable hv

theorem simpleAuctionSteleCtorExecReverts_overflow (bt : U256) (a : Address)
    (evm : Evm fork Meter) (hv : evm.message.value = 0) (hs : evm.message.isStatic = false)
    (hover : 2 ^ 256 ≤ evm.message.blockEnv.timestamp.toNat + bt.toNat) :
    steleCtorExec fork simpleAuctionConfig simpleAuctionContract
      [.int (Int.ofNat bt.toNat), .address a] evm .reverted := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_ctor_beneficiaryAddress bt a evm) (ctorAssignBeneficiary bt a evm)) <|
    ExecBlock.consRevert <| ExecStmt.assignExprRevert
      (checkedAddSourceOverflow (evalExpr_ctor_now bt a _) (evalExpr_ctor_biddingTime bt a _)
        hover)

theorem simpleAuctionSteleCtorExecSuccess (bt : U256) (a : Address)
    (evm : Evm fork Meter) (hv : evm.message.value = 0) (hs : evm.message.isStatic = false)
    (hfit : evm.message.blockEnv.timestamp.toNat + bt.toNat < 2 ^ 256) :
    steleCtorExec fork simpleAuctionConfig simpleAuctionContract
      [.int (Int.ofNat bt.toNat), .address a] evm
      (.returned (ctorF bt a) (ctorAfterEndTime bt (ctorAfterBeneficiary a evm)) none) := by
  refine steleCtorExec.intro rfl rfl ?_
  rw [initialImmutables_noImmutables rfl]
  exact ExecFuncBody.execBlockOK <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (evalExpr_ctor_beneficiaryAddress bt a evm) (ctorAssignBeneficiary bt a evm)) <|
    ExecBlock.consNormal (ExecStmt.assign (Or.inr hs)
      (checkedAddSourceOk (evalExpr_ctor_now bt a _) (evalExpr_ctor_biddingTime bt a _) hfit)
      (ctorAssignEndTime bt a _)) ExecBlock.nil

end Stele

/-! ## The initcode runs -/

/-- Bytes held by the first part of a concatenation. -/
theorem holds_append_left {a b bytes : ByteArray} {off : Nat} (h : Holds a off bytes) :
    Holds (a ++ b) off bytes :=
  Holds.of_byteAtOrZero (by rw [ByteArray.size_append]; have := h.1; omega) fun i hi => by
    rw [EthLib.Base.byteAtOrZero_append, if_pos (by have := h.1; omega)]
    exact h.byteAtOrZero_eq hi

theorem simpleAuctionCreationBytecode_size : simpleAuctionCreationBytecode.size = 115 := by
  decide +kernel

theorem simpleAuctionBytecode_size : simpleAuctionBytecode.size = 1047 := by decide +kernel

/-- The runtime code sits in the initcode at offset 115. -/
theorem ctorHoldsRuntime (bt : U256) (a : Address) :
    Holds (simpleAuctionCreationBytecode ++ ctorTail bt a) 115 simpleAuctionBytecode := by
  have h := holds_append_right (a := simpleAuctionCreationBytecode) (off := 0)
    (holds_append_left (b := ctorArgBytes bt a) (holds_self simpleAuctionBytecode))
  rwa [simpleAuctionCreationBytecode_size] at h

theorem ctorArg_holds_biddingTime (bt : U256) (a : Address) :
    Holds (simpleAuctionCreationBytecode ++ ctorTail bt a) 1162 (wordBytes bt) := by
  have h := holds_append_right (a := simpleAuctionCreationBytecode)
    (holds_append_right (a := simpleAuctionBytecode) (off := 0)
      (holds_append_left (b := wordBytes a.toU256) (holds_self (wordBytes bt))))
  rwa [simpleAuctionCreationBytecode_size, simpleAuctionBytecode_size] at h

theorem ctorArg_holds_beneficiary (bt : U256) (a : Address) :
    Holds (simpleAuctionCreationBytecode ++ ctorTail bt a) 1194 (wordBytes a.toU256) := by
  have h := holds_append_right (a := simpleAuctionCreationBytecode)
    (holds_append_right (a := simpleAuctionBytecode)
      (holds_append_right (a := wordBytes bt) (off := 0) (holds_self (wordBytes a.toU256))))
  rwa [simpleAuctionCreationBytecode_size, simpleAuctionBytecode_size, size_wordBytes] at h

/-- A word written at 0 is held at 0. -/
theorem holds_writeWord_zero {mem : ByteArray} (hmod : mem.size % 32 = 0) (w : U256) :
    Holds (writeWord mem 0 w) 0 (wordBytes w) :=
  holds_writeWord hmod 0 w

/-- The packed word that the initcode stores in slot 0 is the Stele address write. -/
theorem ctorBeneficiaryWord_eq (old : U256) (a : Address) :
    bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256)) old)
        (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) a.toU256) =
      setAddressOffset0Word old a.toU256 := by
  rw [show (0xffffffffffffffffffffffffffffffffffffffff : U256) = solcAddrMask from rfl,
    solcAddrMask_clean_left (Address.toNat_toU256_lt a)]
  unfold setAddressOffset0Word
  rw [solcAddrMask_clean (Address.toNat_toU256_lt a), u256_land_comm (bitwiseNot solcAddrMask) old]

section Runs

variable (hF : Fork.dencun ≤ fork) {msg : Message fork} {state : TransactionState}
  {substate : Substate} {g : Nat} {bt : U256} {a : Address}
  (hcode : msg.code = simpleAuctionCreationBytecode ++ ctorTail bt a) (hg : g ≤ msg.gas)
include hF hcode hg

/-- A non-zero call value reverts. -/
theorem simpleAuctionInitcodeNonpayableRevert (hwv : msg.value ≠ 0) :
    RDrev fork msg (startFrame msg state substate g) :=
  simpleAuctionInit_block_6 hF (by rd_ov)
    (simpleAuctionInit_block_0_fallthrough hF (by rd_ov) (isZero_eq_zero_of_ne hwv)
      (RD.initState (state := state) (substate := substate) hcode hg))

/-- The two argument copies, as word writes. -/
theorem ctorCopy1 :
    memoryWrite (grow .empty [((0 : U256), (32 : U256))]) 0
        ⟨(bufferRead (simpleAuctionCreationBytecode ++ ctorTail bt a) 1194 32).toArray⟩ =
      writeWord .empty 0 a.toU256 :=
  copy_eq_writeWord (ctorArg_holds_beneficiary bt a)

theorem ctorCopy2 :
    memoryWrite (grow (writeWord .empty 0 a.toU256) [((0 : U256), (32 : U256))]) 0
        ⟨(bufferRead (simpleAuctionCreationBytecode ++ ctorTail bt a) 1162 32).toArray⟩ =
      writeWord (writeWord .empty 0 a.toU256) 0 bt :=
  copy_eq_writeWord (ctorArg_holds_biddingTime bt a)

/-- Overflow of `block.timestamp + biddingTime` reverts. -/
theorem simpleAuctionInitcodeOverflowRevert (hwv : msg.value = 0) (hs : msg.isStatic = false)
    (hover : 2 ^ 256 ≤ msg.blockEnv.timestamp.toNat + bt.toNat) :
    RDrev fork msg (startFrame msg state substate g) := by
  have h9 := simpleAuctionInit_block_0_taken hF (by rd_ov) (by rw [hwv]; decide)
    (RD.initState (state := state) (substate := substate) hcode hg)
  obtain ⟨_, -, h111⟩ := simpleAuctionInit_block_9_taken hF (m19 := a.toU256) (m81 := bt)
    (by rd_ov) (by rw [ctorCopy1 hF hcode hg]; exact holds_writeWord rfl 0 _) hs
    (by rw [ctorCopy1 hF hcode hg, ctorCopy2 hF hcode hg]
        exact holds_writeWord (size_writeWord_mod rfl 0 _) 0 _)
    (by
      have e : lessThan (bt + msg.blockEnv.timestamp) msg.blockEnv.timestamp = 1 :=
        checkedAddOverflowGt _ _ hover
      rw [e]; decide) h9
  exact simpleAuctionInit_block_111 hF (by rd_ov) h111

/-- No overflow: both stores, then the runtime code is returned. -/
theorem simpleAuctionInitcodeSuccess (hwv : msg.value = 0) (hs : msg.isStatic = false)
    (hfit : msg.blockEnv.timestamp.toNat + bt.toNat < 2 ^ 256) :
    RDret fork msg (startFrame msg state substate g)
      (sstoreState
        (sstoreState state msg.currentTarget (U256.toBeBytes (0 : U256))
          (bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256))
            (state.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))
            (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) a.toU256)))
        msg.currentTarget (U256.toBeBytes (1 : U256)) (msg.blockEnv.timestamp + bt))
      simpleAuctionBytecode := by
  have h9 := simpleAuctionInit_block_0_taken hF (by rd_ov) (by rw [hwv]; decide)
    (RD.initState (state := state) (substate := substate) hcode hg)
  obtain ⟨_, -, h92⟩ := simpleAuctionInit_block_9_fallthrough hF (m19 := a.toU256) (m81 := bt)
    (by rd_ov) (by rw [ctorCopy1 hF hcode hg]; exact holds_writeWord rfl 0 _) hs
    (by rw [ctorCopy1 hF hcode hg, ctorCopy2 hF hcode hg]
        exact holds_writeWord (size_writeWord_mod rfl 0 _) 0 _)
    (checkedAddNoOverflowGt _ _ hfit) h9
  simp only [simpleAuctionInit_block_9_fallthrough_memory, ctorCopy1 hF hcode hg,
    ctorCopy2 hF hcode hg] at h92
  have hmod : (writeWord (writeWord ByteArray.empty 0 a.toU256) 0 bt).size % 32 = 0 :=
    size_writeWord_mod (size_writeWord_mod rfl 0 _) 0 _
  have hm93 : Holds (writeWord (writeWord ByteArray.empty 0 a.toU256) 0 bt) 0 (wordBytes bt) :=
    holds_writeWord_zero (size_writeWord_mod rfl 0 _) bt
  have hret : Holds (memoryWrite (grow (writeWord (writeWord ByteArray.empty 0 a.toU256) 0 bt)
      [((0 : U256), (1047 : U256))]) 0
      ⟨(bufferRead (simpleAuctionCreationBytecode ++ ctorTail bt a) 115 1047).toArray⟩) 0
      simpleAuctionBytecode :=
    holds_copy (a := (0 : U256)) (len := (1047 : U256)) (off := 0) hmod (by decide)
      (ctorHoldsRuntime bt a) (by rw [simpleAuctionBytecode_size]; decide)
  exact simpleAuctionInit_block_92 hF (m93 := bt) (by rd_ov) hm93 hs hret
    simpleAuctionBytecode_size h92

end Runs

/-! ## Constructor refinement -/

/-- The EVM's final state reads like the Stele constructor's. -/
theorem ctorStateEquiv {msg : Message fork} {state : TransactionState} {substate : Substate}
    {g : Nat} (bt : U256) (a : Address) :
    EVM.StateEquiv
      (sstoreState
        (sstoreState state msg.currentTarget (U256.toBeBytes (0 : U256))
          (bitwiseOr (bitwiseAnd (bitwiseNot (0xffffffffffffffffffffffffffffffffffffffff : U256))
            (state.getStorage msg.currentTarget (U256.toBeBytes (0 : U256))))
            (bitwiseAnd (0xffffffffffffffffffffffffffffffffffffffff : U256) a.toU256)))
        msg.currentTarget (U256.toBeBytes (1 : U256)) (msg.blockEnv.timestamp + bt))
      (ctorAfterEndTime bt (ctorAfterBeneficiary a (startFrame msg state substate g))).state := by
  have h0 : EVM.StateEquiv state (startFrame msg state substate g).state := EVM.StateEquiv.refl _
  have hl : state.getStorage msg.currentTarget (U256.toBeBytes (0 : U256)) =
      (ownStorage (startFrame msg state substate g)).load 0 := frameLoadEquiv h0 0
  rw [ctorBeneficiaryWord_eq, hl]
  exact frameStoreEquiv (frameStoreEquiv h0 0 _) 1 _

/-- **The initcode refines the constructor**, at every supported fork, at the meter `Nat`. -/
theorem simpleAuctionConstructorCorrect :
    typedConstructorRefinementNat simpleAuctionConfig simpleAuctionInitcode simpleAuctionContract
      (fun _ => simpleAuctionBytecode) := by
  intro fork hF msg state substate g held args d hdeploy hcode _ hs
  obtain ⟨bt, a, rfl, rfl⟩ := simpleAuctionDeployment_shape hdeploy
  have hg : g ≤ msg.gas := held
  by_cases hwv : msg.value = 0
  swap
  · rcases RDend.xi (held := held) (simpleAuctionInitcodeNonpayableRevert hF (state := state)
        (substate := substate) hcode hg hwv) with hu | ⟨r, hr, herr⟩
    · exact .unconstrained hu
    · exact .execution (simpleAuctionSteleCtorExecReverts_nonpayable bt a _ hwv)
        (.revert hr herr rfl)
  by_cases hfit : msg.blockEnv.timestamp.toNat + bt.toNat < 2 ^ 256
  · rcases RDend.xi (held := held) (simpleAuctionInitcodeSuccess hF (state := state)
        (substate := substate) hcode hg hwv hs hfit) with hu | ⟨r, hr, herr, hout, hst⟩
    · exact .unconstrained hu
    · exact .execution (simpleAuctionSteleCtorExecSuccess bt a _ hwv hs hfit)
        (.success hr herr rfl ((stateEquiv_of_dropReads hst).trans (ctorStateEquiv bt a)) hout)
  · rcases RDend.xi (held := held) (simpleAuctionInitcodeOverflowRevert hF (state := state)
        (substate := substate) hcode hg hwv hs (Nat.le_of_not_lt hfit)) with hu | ⟨r, hr, herr⟩
    · exact .unconstrained hu
    · exact .execution (simpleAuctionSteleCtorExecReverts_overflow bt a _ hwv hs
        (Nat.le_of_not_lt hfit)) (.revert hr herr rfl)

end SimpleAuction
