import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Reasoning.EVMWord
import Examples.Ballot.Bytecode
import Examples.Ballot.Spec
import Examples.Ballot.Common
import Examples.Ballot.CreationBlocks_001
import Examples.Ballot.CreationBlocks_002
import Reasoning.Initcode
import Reasoning.ABI
import Reasoning.Reach
import Reasoning.Memory
import Reasoning.Solc
import Reasoning.SteleBody
import Reasoning.Dispatch
import Reasoning.JumpDest

variable {fork : Ethereum.Fork}

/-!
# Ballot — constructor / creation-code equivalence

This file proves the creation-code half of `Ballot`'s contract equivalence: the real solc
`--optimize --evm-version shanghai` **creation bytecode** refines the Stele `constructorDecl`.

The creation code is `ballotCtorPrefix ++ ballotBytecode`: the first 442 bytes are the genuine
solc constructor (callvalue guard, `bytes32[]` ABI decoder, `chairperson = msg.sender`,
`voters[chairperson].weight = 1`, the `for` loop pushing `Proposal`s, then `CODECOPY`/`RETURN` of
the runtime).  The embedded runtime window is pinned to the repo's trusted `ballotBytecode` (only the
non-executable trailing metadata hash differs between solc invocations), so the deployed code returned
by the constructor is *exactly* the runtime the existing `ballotCorrect` proof is about.

The constructor's EVM steps are the generated block summaries of `CreationBlocks_*.lean`, which hold
for `ballotCreationBytecode ++ tail` with any `tail`; `ballotInitcode_append` puts the initcode with
its appended arguments in that form.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 10000

namespace Ballot

/-- The genuine solc constructor code (creation code minus the embedded runtime + metadata): the
    bytes of `creation.hex`, listed with their disassembly in `CreationBytecode.lean`. -/
abbrev ballotCtorPrefix : ByteArray := ballotCreationBytecode

/-- Full creation/initcode: real constructor prefix followed by the deployed runtime. -/
def ballotInitcode : ByteArray := ballotCtorPrefix ++ ballotBytecode

theorem ballotCtorPrefix_size : ballotCtorPrefix.size = 442 := by decide +kernel

theorem ballotBytecode_size : ballotBytecode.size = 1926 := by decide +kernel

theorem ballotInitcode_size : ballotInitcode.size = 2368 := by
  rw [ballotInitcode, ByteArray.size_append, ballotCtorPrefix_size, ballotBytecode_size]

/-- The constructor copies the embedded runtime window — which is *exactly* `ballotBytecode`. -/
theorem ballotInitcode_runtime_window :
    ballotInitcode.extract 442 (442 + 1926) = ballotBytecode := by
  unfold ballotInitcode
  exact extract_append_right' ballotCtorPrefix ballotBytecode 442 (442 + 1926)
    ballotCtorPrefix_size.symm (by rw [ballotCtorPrefix_size, ballotBytecode_size])

/-- The initcode followed by the constructor arguments, as the generated creation-block summaries
    (`CreationBlocks_*.lean`, over `ballotCreationBytecode ++ tail`) take it. -/
theorem ballotInitcode_append (tail : ByteArray) :
    ballotInitcode ++ tail = ballotCreationBytecode ++ (ballotBytecode ++ tail) :=
  ByteArray.append_assoc

/-! ## Deployment shape

`ballotConfig.selfDeployment` ABI-encodes the constructor's sole `bytes32[]` argument and appends it
to the initcode.  Any successful deployment therefore has `args = [.array vs]` and the appended bytes
are `offset(0x20) ‖ length ‖ elements`. -/

theorem ballotDeployment_shape {args : List Value} {deployedInitcode : ByteArray} :
    ballotConfig.selfDeployment ballotInitcode args = some deployedInitcode →
    ∃ (vs : List Value) (elemBytes : List UInt8),
      args = [.array vs]
        ∧ ABI.encodeABIStaticArrayElems? Ballot.bytes32 vs = some elemBytes
        ∧ deployedInitcode
            = ballotInitcode
                ++ (ABI.natBytes 32 ++ (ABI.natBytes vs.length ++ elemBytes)).toByteArray := by
  intro h
  simp only [ballotConfig, genSolidityConstructorDeployment, ballotContract, Ballot.constructorDecl,
    List.map_cons, List.map_nil, Option.bind_eq_bind] at h
  match args with
  | [] =>
      simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, ABI.abiTupleHeadSize?,
        ABI.isDynamicABIType] at h
  | [.array vs] =>
      rw [Reasoning.Theory.encodeABIValues_single_dynArray_static
        (by decide : ABI.isDynamicABIType Ballot.bytes32 = false)] at h
      cases he : ABI.encodeABIStaticArrayElems? Ballot.bytes32 vs with
      | none => rw [he] at h; simp at h
      | some elemBytes =>
          rw [he] at h
          simp only [Option.bind_some, Option.some.injEq] at h
          exact ⟨vs, elemBytes, rfl, he, h.symm⟩
  | [.int _] | [.bool _] | [.address _] | [.fixedBytes _ _] | [.bytes _] | [.tuple _]
  | [.struct _ _] | [.unit] | [.storageRef _ _] =>
      simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, ABI.abiTupleHeadSize?,
        ABI.isDynamicABIType, ABI.encodeABIValue?] at h
  | _ :: _ :: _ =>
      simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, ABI.abiTupleHeadSize?,
        ABI.isDynamicABIType] at h

/-! ## Prologue trace (pc 0 → ABI decoder entry at pc 0xd2)

The constructor prologue stores the free-memory pointer, reverts on non-zero call value (the
non-payable guard), `CODECOPY`s the appended ABI arguments into memory at `0x80`, sets the free
pointer past them, and `JUMP`s into solc's `bytes32[]` ABI decoder at pc 210 with
`[dataStart=0x80, dataEnd, retAddr=0x2e]` on the stack.  The argument length `0x0940 - CODESIZE`
(= `argBytes.size`) and the copied memory are carried symbolically. -/

/-- The decoded argument length the constructor computes: `CODESIZE − 0x0940 = argBytes.size`. -/
def ballotArgLen (argBytes : ByteArray) : UInt256 :=
  (UInt256.ofNat (ballotInitcode ++ argBytes).size).sub ⟨2368⟩

/-- Active-words count when the prologue jumps into the ABI decoder. -/
def ballotDecoderAW (argBytes : ByteArray) : UInt256 :=
  UInt256.ofNat (MachineState.M
    (UInt256.ofNat (MachineState.M (UInt256.ofNat 3).toNat 128 (ballotArgLen argBytes).toNat)).toNat 64 32)

/-- Memory image when the prologue jumps into the ABI decoder: the free pointer (`0x80 + argLen`) at
    `0x40`, and the appended ABI argument bytes copied to `[0x80, …)`. -/
def ballotDecoderMem (argBytes : ByteArray) : ByteArray :=
  (⟨128⟩ + ballotArgLen argBytes).toByteArray.write 0
    ((ballotInitcode ++ argBytes).write 2368 solcFreePtrMem 128 (ballotArgLen argBytes).toNat) 64 32

open ballotCreationBlocks in
/-- The genuine solc prologue drives from `initState` (pc 0) to the ABI-decoder entry (pc 210),
    provided the creation message carries no value (`weiValue = 0`; the non-payable guard reverts
    otherwise). -/
theorem ballotReachDecoder

    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256} (argBytes : ByteArray)
    (hcode : I.code = ballotInitcode ++ argBytes) (hwv : I.weiValue = ⟨0⟩) :
    ∃ k C, RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨210⟩
      [⟨128⟩, ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
      (ballotDecoderMem argBytes) (ballotDecoderAW argBytes) ByteArray.empty σ k C := by
  have rd0 : RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨0⟩ []
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  rw [ballotInitcode_append] at rd0
  have r := ballotCreation_block_15 (by rd_stack)
    (ballotCreation_block_0_taken (by rd_stack) (by rw [hwv]; decide) rd0)
  simp only [rd_block] at r
  have hfp : (UInt256.ofNat 128).toByteArray.write 0 ByteArray.empty (UInt256.ofNat 64).toNat 32
      = solcFreePtrMem := rfl
  rw [hfp, ballot_memLoad64_solcFreePtrMem] at r
  have h3 : M (M (UInt256.ofNat 0) (UInt256.ofNat 64) ⟨32⟩) (UInt256.ofNat 64) ⟨32⟩
      = UInt256.ofNat 3 := by decide
  rw [h3] at r
  unfold ballotDecoderMem ballotDecoderAW ballotArgLen
  rw [ballotInitcode_append]
  exact ⟨_, _, r.ballotCast rfl rfl rfl rfl⟩

/-! ## Decoder memory — clean characterization

The decoder reads the ABI argument bytes back out of `ballotDecoderMem`.  Those reads compose two
writes (the free-pointer store at `0x40`, the argument `CODECOPY` at `0x80`), so we first reduce the
inner copy to a clean append `(solcFreePtrMem ++ zeroes 32) ++ argBytes` and pin the computed length
`argLen = CODESIZE − 0x0940` to `argBytes.size`. -/

/-- The constructor's computed argument length is exactly the appended ABI bytes' length (no `UInt256`
    wrap, given the deployed code fits a word — true of any real creation transaction). -/
theorem ballotArgLen_toNat (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) :
    (ballotArgLen argBytes).toNat = argBytes.size := by
  have hsize : (ballotInitcode ++ argBytes).size = 2368 + argBytes.size := by
    rw [ByteArray.size_append, ballotInitcode_size]
  have hofnat : (UInt256.ofNat (ballotInitcode ++ argBytes).size).toNat
      = (ballotInitcode ++ argBytes).size := UInt256.toNat_ofNat_of_lt hsz
  unfold ballotArgLen
  rw [usub_toNat (by rw [hofnat, hsize, show (⟨2368⟩ : UInt256).toNat = 2368 from by decide]; omega),
    hofnat, hsize, show (⟨2368⟩ : UInt256).toNat = 2368 from by decide]
  omega

/-- The inner argument-`CODECOPY` lands entirely past `solcFreePtrMem`'s end (`96 < 128`): the write
    pads `[96,128)` with zeros and appends the argument bytes. -/
theorem ballotInnerMem_eq (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (hpos : 0 < argBytes.size) :
    (ballotInitcode ++ argBytes).write 2368 solcFreePtrMem 128 (ballotArgLen argBytes).toNat
      = (solcFreePtrMem ++ ByteArray.zeroes 32) ++ argBytes := by
  rw [ballotArgLen_toNat argBytes hsz]
  have hcodeS : (ballotInitcode ++ argBytes).size = 2368 + argBytes.size := by
    rw [ByteArray.size_append, ballotInitcode_size]
  have hbiD : ballotInitcode.data.size = 2368 := ballotInitcode_size
  have hsfpD : solcFreePtrMem.data.size = 96 := solcFreePtrMem_size
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg (by omega : ¬ argBytes.size = 0),
      if_neg (show ¬ 2368 ≥ (ballotInitcode ++ argBytes).size from by omega)]
  have e1 : min argBytes.size ((ballotInitcode ++ argBytes).size - 2368) = argBytes.size := by omega
  have e2 : min solcFreePtrMem.size (128 + argBytes.size) = 96 := by rw [solcFreePtrMem_size]; omega
  simp only [ByteArray.data_copySlice, ByteArray.data_append, e1, solcFreePtrMem_size,
    show (128 : ℕ) - 96 = 32 from by norm_num,
    show min 96 (128 + argBytes.size) - (128 + argBytes.size) = 0 from by omega]
  rw [show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
        rw [zeroes_zero (n := 0) (by rfl)]; rfl]
  have hz32 : (ByteArray.zeroes 32).data.size = 32 := by
    show (ByteArray.zeroes 32).size = 32
    exact zeroes_ofNat_size 32 (by norm_num)
  simp only [Array.append_empty, Nat.add_zero]
  have ext1 : (solcFreePtrMem.data ++ (ByteArray.zeroes 32).data).extract 0 128
      = solcFreePtrMem.data ++ (ByteArray.zeroes 32).data :=
    Array.extract_eq_self_of_le (by rw [Array.size_append, hsfpD, hz32])
  have ext2 : (ballotInitcode.data ++ argBytes.data).extract 2368 (2368 + argBytes.size)
      = argBytes.data := by
    rw [show (2368 : ℕ) = ballotInitcode.data.size from hbiD.symm, Array.extract_append_right]
    exact Array.extract_eq_self_of_le (Nat.le_refl _)
  rw [ext1, ext2,
    Array.extract_empty_of_size_le_start (by rw [Array.size_append, hsfpD, hz32]; omega),
    Array.append_empty]

/-- A 32-byte read from the decoder's working memory at `0x80 + k` returns the `k`-th window of the
    ABI argument bytes — the decoder reads the offset (`k=0`), the length (`k=0x20`), and each element
    (`k = 0x40 + 0x20·i`) straight out of the copied arguments. -/
theorem ballotDecoderMem_read (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (hpos : 0 < argBytes.size)
    (k : ℕ) (hk : k + 32 ≤ argBytes.size) :
    (ballotDecoderMem argBytes).readWithPadding (128 + k) 32 = argBytes.readWithPadding k 32 := by
  have hbase : (solcFreePtrMem ++ ByteArray.zeroes 32).size = 128 := by
    rw [ByteArray.size_append, solcFreePtrMem_size, zeroes_ofNat_size 32 (by norm_num)]
  unfold ballotDecoderMem
  rw [ballotInnerMem_eq argBytes hsz hpos,
      write32_read_above _ _ 64 (128 + k) (by simp)
        (by rw [ByteArray.size_append, hbase]; omega) (by omega)
        (by rw [ByteArray.size_append, hbase]; omega),
      readWithPadding_eq_extract _ _ (by rw [ByteArray.size_append, hbase]; omega),
      extract_append_right_window _ _ _ _ (by rw [hbase]; omega), hbase,
      show (128 + k - 128 : ℕ) = k from by omega,
      show (128 + k + 32 - 128 : ℕ) = k + 32 from by omega,
      ← readWithPadding_eq_extract _ _ (by omega)]


/-- The decoder's offset `MLOAD` at `mem[0x80]` reads the ABI offset word `m` (`= 0x20`). -/
theorem ballotDecoderMem_offsetVal (m : ℕ) (rest : List UInt8)
    (hsz : (ballotInitcode ++ (ABI.natBytes m ++ rest).toByteArray).size < UInt256.size)
    (hpos : 0 < (ABI.natBytes m ++ rest).toByteArray.size) (hm : m < UInt256.size) :
    fromByteArrayBigEndian
        ((ballotDecoderMem ((ABI.natBytes m ++ rest).toByteArray)).readWithPadding 128 32) = m := by
  have hrd := ballotDecoderMem_read ((ABI.natBytes m ++ rest).toByteArray) hsz hpos 0
    (by have := natBytes_toByteArray_size m; rw [List.toByteArray_append, ByteArray.size_append]; omega)
  simp only [Nat.add_zero] at hrd
  rw [hrd, natBytes_read0, fromByteArrayBigEndian_natBytes m hm]

/-- The decoder's length `MLOAD` at `mem[0xa0]` reads the array length word `b` (`= n`). -/
theorem ballotDecoderMem_lengthVal (a b : ℕ) (rest : List UInt8)
    (hsz : (ballotInitcode ++ (ABI.natBytes a ++ (ABI.natBytes b ++ rest)).toByteArray).size
            < UInt256.size)
    (hpos : 0 < (ABI.natBytes a ++ (ABI.natBytes b ++ rest)).toByteArray.size) (hb : b < UInt256.size) :
    fromByteArrayBigEndian
        ((ballotDecoderMem ((ABI.natBytes a ++ (ABI.natBytes b ++ rest)).toByteArray)).readWithPadding
          (128 + 32) 32) = b := by
  have hrd := ballotDecoderMem_read ((ABI.natBytes a ++ (ABI.natBytes b ++ rest)).toByteArray)
    hsz hpos 32
    (by have ha := natBytes_toByteArray_size a; have hbb := natBytes_toByteArray_size b
        rw [List.toByteArray_append, List.toByteArray_append, ByteArray.size_append,
          ByteArray.size_append]; omega)
  rw [hrd, natBytes_read1, fromByteArrayBigEndian_natBytes b hb]

/-- The decoder's working memory spans the free-pointer scratch plus the copied arguments. -/
theorem ballotDecoderMem_size (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (hpos : 0 < argBytes.size) :
    (ballotDecoderMem argBytes).size = 128 + argBytes.size := by
  have hbase : ((solcFreePtrMem ++ ByteArray.zeroes 32) ++ argBytes).size
      = 128 + argBytes.size := by
    rw [ByteArray.size_append, ByteArray.size_append, solcFreePtrMem_size,
      zeroes_ofNat_size 32 (by norm_num)]
  unfold ballotDecoderMem
  rw [ballotInnerMem_eq argBytes hsz hpos,
    write_eq_gen _ _ 64 32 (by decide) (by rw [toByteArray_size]) (by rw [hbase]; omega)]
  simp only [ByteArray.size_append, ByteArray.size_extract, toByteArray_size, hbase]
  omega

/-- The decoder's active-words count, in closed form (the args span past `0x80`). -/
theorem ballotDecoderAW_toNat (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size) :
    (ballotDecoderAW argBytes).toNat = max 3 ((159 + argBytes.size) / 32) := by
  have hargsz : argBytes.size < UInt256.size :=
    lt_of_le_of_lt (by rw [ByteArray.size_append]; omega) hsz
  unfold ballotDecoderAW
  rw [ballotArgLen_toNat argBytes hsz]
  obtain ⟨m, hm⟩ : ∃ m, argBytes.size = m + 1 := ⟨argBytes.size - 1, by omega⟩
  rw [hm] at hargsz ⊢
  simp only [MachineState.M, show (UInt256.ofNat 3).toNat = 3 from by decide]
  rw [UInt256.toNat_ofNat_of_lt (show max 3 ((128 + (m + 1) + 31) / 32) < UInt256.size from by omega),
    UInt256.toNat_ofNat_of_lt
      (show max (max 3 ((128 + (m + 1) + 31) / 32)) ((64 + 32 + 31) / 32) < UInt256.size from by omega)]
  omega

/-- A read offset `≤ 0xa0` lies within the decoder's active memory window (no `MLOAD` zero-pad). -/
theorem ballotDecoderAW_mloadBound (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (a : UInt256) (ha : a.toNat ≤ 160) :
    ¬ a ≥ ballotDecoderAW argBytes * ⟨32⟩ := by
  have hszsz : 2368 + argBytes.size < UInt256.size := by
    rw [← ballotInitcode_size, ← ByteArray.size_append]; exact hsz
  have hawval := ballotDecoderAW_toNat argBytes hsz h64
  have hd := Nat.div_mul_le_self (159 + argBytes.size) 32
  have hawge : 6 ≤ (ballotDecoderAW argBytes).toNat := by rw [hawval]; omega
  have haw32 : (ballotDecoderAW argBytes).toNat * 32 < UInt256.size := by
    rw [hawval]
    have hmul := Nat.mul_le_mul_right (k := 32)
      (show max 3 ((159 + argBytes.size) / 32) ≤ (159 + argBytes.size) / 32 + 3 from by omega)
    omega
  intro hge
  have hge' : (ballotDecoderAW argBytes * ⟨32⟩).toNat ≤ a.toNat := hge
  rw [show ballotDecoderAW argBytes * ⟨32⟩ = UInt256.mul (ballotDecoderAW argBytes) ⟨32⟩ from rfl,
    u256_mul_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
    Nat.mod_eq_of_lt haw32] at hge'
  omega

/-- The decoder's offset `MLOAD` reads exactly `UInt256.toByteArray ⟨0x20⟩` (the `mloadWordValue`
    `hread` premise). -/
theorem ballotDecoderOffsetRead (argBytes : ByteArray) (rest : List UInt8)
    (hstruct : argBytes = (ABI.natBytes 32 ++ rest).toByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (hpos : 0 < argBytes.size) :
    (ballotDecoderMem argBytes).readWithPadding 128 32 = UInt256.toByteArray (UInt256.ofNat 32) := by
  have hk : (0 : ℕ) + 32 ≤ argBytes.size := by
    rw [hstruct, List.toByteArray_append, ByteArray.size_append, natBytes_toByteArray_size]; omega
  have hrd := ballotDecoderMem_read argBytes hsz hpos 0 hk
  simp only [Nat.add_zero] at hrd
  rw [hrd, hstruct, natBytes_read0]
  unfold ABI.natBytes
  rw [word_toBytesBE_toByteArray_eq_toByteArray]
  rfl

/-- The decoder's length `MLOAD` reads `UInt256.toByteArray ⟨n⟩` (the array length word). -/
theorem ballotDecoderLengthRead (argBytes : ByteArray) (n : ℕ) (rest : List UInt8)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ rest)).toByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (hpos : 0 < argBytes.size) :
    (ballotDecoderMem argBytes).readWithPadding (128 + 32) 32 = UInt256.toByteArray (UInt256.ofNat n) := by
  have hk : 32 + 32 ≤ argBytes.size := by
    rw [hstruct, List.toByteArray_append, List.toByteArray_append, ByteArray.size_append,
      ByteArray.size_append, natBytes_toByteArray_size, natBytes_toByteArray_size]; omega
  have hrd := ballotDecoderMem_read argBytes hsz hpos 32 hk
  rw [hrd, hstruct, natBytes_read1]
  unfold ABI.natBytes
  rw [word_toBytesBE_toByteArray_eq_toByteArray]
  rfl

/-- The free-pointer `MLOAD` at `mem[0x40]` reads back the stored free pointer `0x80 + argLen` (the
    `OUTER` write of `ballotDecoderMem`, read-self via `write32_read_back`). -/
theorem ballotDecoderFreeptrRead (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (hpos : 0 < argBytes.size) :
    (ballotDecoderMem argBytes).readWithPadding 64 32
      = UInt256.toByteArray (⟨128⟩ + ballotArgLen argBytes) := by
  have hinner : ((ballotInitcode ++ argBytes).write 2368 solcFreePtrMem 128
      (ballotArgLen argBytes).toNat).size = 128 + argBytes.size := by
    rw [ballotInnerMem_eq argBytes hsz hpos, ByteArray.size_append, ByteArray.size_append,
      solcFreePtrMem_size, zeroes_ofNat_size 32 (by norm_num)]
  unfold ballotDecoderMem
  rw [write32_read_back _ _ 64 (by rw [toByteArray_size]) (by rw [hinner]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  simp [Array.extract_eq_self_of_le]

/-- A 32-byte read at offset `≤ 0x80` lies entirely inside the decoder's already-active memory, so it
    does not grow the active-words count.  Keeps the `MLOAD`/`MSTORE` gas trivial across the decoder. -/
theorem ballotDecoderAW_mloadStable (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (off : ℕ) (hoff : off ≤ 160) :
    MachineState.M (ballotDecoderAW argBytes).toNat off 32 = (ballotDecoderAW argBytes).toNat := by
  have hge : 6 ≤ (ballotDecoderAW argBytes).toNat := by
    rw [ballotDecoderAW_toNat argBytes hsz h64]; omega
  unfold MachineState.M
  simp only []
  omega

/-- The decoder's first length-availability check `slt(dataEnd − headStart, 0x20)` is false (the
    appended arguments contain at least the offset + length words), so the guard `JUMPI` is taken. -/
theorem ballotDecoderValid1 (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (h255 : argBytes.size < 2 ^ 255) :
    (((⟨128⟩ + ballotArgLen argBytes).sub ⟨128⟩).slt ⟨32⟩).isZero ≠ ⟨0⟩ := by
  have h128 : (⟨128⟩ : UInt256).toNat = 128 := by decide
  have hszsz : 2368 + argBytes.size < UInt256.size := by
    rw [← ballotInitcode_size, ← ByteArray.size_append]; exact hsz
  have hadd : (⟨128⟩ + ballotArgLen argBytes).toNat = 128 + argBytes.size := by
    rw [uadd_toNat, ballotArgLen_toNat argBytes hsz, h128, Nat.mod_eq_of_lt (by omega)]
  have hsub : (⟨128⟩ + ballotArgLen argBytes).sub ⟨128⟩ = ballotArgLen argBytes := by
    apply u256_inj
    rw [usub_toNat (by rw [hadd, h128]; omega), hadd, h128, ballotArgLen_toNat argBytes hsz]; omega
  rw [hsub,
    show (⟨32⟩ : UInt256) = UInt256.ofNat 32 from by decide,
    slt_lit_zero (by norm_num) (by rw [ballotArgLen_toNat argBytes hsz]; omega)
      (by rw [ballotArgLen_toNat argBytes hsz]; exact h255)]
  decide

/-! ### Remaining decoder bounds checks (offset/length ≤ 2^64-1, data-room SGT) -/


/-- The data-room check `sgt(dataEnd, arrayHead + 0x1f)` is taken: with `argBytes.size ≥ 64` the
    appended data extends past the array head + length word. -/
theorem ballotDecoderValid2 (argBytes : ByteArray)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (h255 : argBytes.size < 2 ^ 255 - 128) :
    UInt256.sgt (⟨128⟩ + ballotArgLen argBytes) ((⟨128⟩ + UInt256.ofNat 32) + ⟨31⟩) ≠ ⟨0⟩ := by
  have hde : (⟨128⟩ + ballotArgLen argBytes : UInt256).toNat = 128 + argBytes.size := by
    rw [uadd_toNat, show ((⟨128⟩ : UInt256)).toNat = 128 from by decide,
      ballotArgLen_toNat argBytes hsz, Nat.mod_eq_of_lt (by
        have : (2:ℕ) ^ 255 < UInt256.size := by decide
        omega)]
  have hlit : ((⟨128⟩ + UInt256.ofNat 32) + ⟨31⟩ : UInt256) = UInt256.ofNat 191 := by
    apply u256_inj
    rw [uadd_toNat, arrayHead_eq, ulit_toNat' _ (by decide : (160:ℕ) < UInt256.size),
      show ((⟨31⟩ : UInt256)).toNat = 31 from by decide,
      ulit_toNat' _ (by decide : (191:ℕ) < UInt256.size)]
    decide
  rw [hlit, sgt_lit_one (by decide) (by rw [hde]; omega) (by rw [hde]; omega)]
  decide

open ballotCreationBlocks in
/-- **Decoder validations** (pc `0xd2 → 0x120`): drives the four `bytes32[]` ABI bounds checks
    (length-available `SLT`, offset `≤ 2^64-1`, data-room `SGT`, length `≤ 2^64-1`), reading the
    offset (`0x20`) and length (`n`) words out of the copied calldata.  All four guard `JUMPI`s are
    taken (no revert), leaving the array head, length, and book-keeping words on the stack with memory
    and active-words unchanged.  Requires the deployment shape and `n < 2^64`, `size < 2^255-128`. -/
theorem ballotDecoderValidations
    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {k C : ℕ} (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (hszH : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (h255 : argBytes.size < 2 ^ 255 - 128) (hn : n < 2 ^ 64)
    (rd210 : RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨210⟩
      [⟨128⟩, ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
      (ballotDecoderMem argBytes) (ballotDecoderAW argBytes) ByteArray.empty σ k C) :
    ∃ k' C', RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨288⟩
      [UInt256.ofNat n, ⟨128⟩ + UInt256.ofNat 32, ⟨0⟩, ⟨128⟩,
        ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
      (ballotDecoderMem argBytes) (ballotDecoderAW argBytes) ByteArray.empty σ k' C' := by
  have hpos : 0 < argBytes.size := by omega
  have h255' : argBytes.size < 2 ^ 255 := by
    have : (2:ℕ) ^ 255 - 128 < 2 ^ 255 := by norm_num
    omega
  have hoff : memLoad ⟨128⟩ (ballotDecoderMem argBytes) = UInt256.ofNat 32 :=
    mloadWordValue_of_readWithPadding
      (by rw [ballotDecoderMem_size argBytes hszH hpos]; show 128 < 128 + argBytes.size; omega)
      (ballotDecoderOffsetRead argBytes (ABI.natBytes n ++ elemBytes) hstruct hszH hpos)
  have hlen : memLoad (⟨128⟩ + UInt256.ofNat 32) (ballotDecoderMem argBytes) = UInt256.ofNat n :=
    mloadWordValue_of_readWithPadding
      (by rw [ballotDecoderMem_size argBytes hszH hpos, arrayHead_toNat]; omega)
      (by rw [arrayHead_toNat]; exact ballotDecoderLengthRead argBytes n elemBytes hstruct hszH hpos)
  have haw1 : M (ballotDecoderAW argBytes) ⟨128⟩ ⟨32⟩ = ballotDecoderAW argBytes := by
    rw [M, show (⟨128⟩ : UInt256).toNat = 128 from by decide, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
      ballotDecoderAW_mloadStable argBytes hszH h64 128 (by omega), u256_ofNat_toNat]
  have haw2 : M (ballotDecoderAW argBytes) (⟨128⟩ + UInt256.ofNat 32) ⟨32⟩
      = ballotDecoderAW argBytes := by
    rw [M, arrayHead_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
      ballotDecoderAW_mloadStable argBytes hszH h64 160 (by omega), u256_ofNat_toNat]
  rw [ballotInitcode_append] at rd210 ⊢
  have r1 := ballotCreation_block_226_taken (by rd_stack)
    (by rw [hoff]; exact decoderValidOff)
    (ballotCreation_block_210_taken (by rd_stack) (ballotDecoderValid1 argBytes hszH h64 h255') rd210)
  simp only [rd_block, hoff, haw1] at r1
  have r2 := ballotCreation_block_263_taken (by rd_stack)
    (by rw [hlen]; exact decoderValidLen n hn)
    (ballotCreation_block_247_taken (by rd_stack) (ballotDecoderValid2 argBytes hszH h64 h255) r1)
  simp only [rd_block, hlen, haw2] at r2
  exact ⟨_, _, r2⟩

/-! ### Allocation segment support (pc `0x120 → 0x172`)

The new `bytes32[]` array is allocated at the free pointer: `mem[0x40] ← newFP = fp + 0x20·(n+1)`,
`mem[fp] ← n`, then a copy loop fills the elements.  These lemmas characterize the symbolic words the
allocation arithmetic produces (`fp`, `newFP`, the rounded size, the two bounds checks, the post-write
active-words), all over the deployment shape `argBytes = natBytes 0x20 ‖ natBytes n ‖ elemBytes` with
`elemBytes.length = 0x20·n` and the (realistic) master bound `0x40·n + 0xe0 < 2^64` (so the allocation
fits a 64-bit pointer; this also subsumes `n < 2^64` and `argBytes.size < 2^255-128`). -/


/-- The free pointer `fp = 0x80 + argLen = 0xc0 + 0x20·n`. -/
theorem ballotFp_toNat (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) :
    (⟨128⟩ + ballotArgLen argBytes).toNat = 192 + 32 * n := by
  have hszval : argBytes.size = 64 + 32 * n :=
    abiArrayWords_size n elemBytes argBytes hstruct helems
  have hbnd : 2368 + argBytes.size < UInt256.size := by
    rw [← ballotInitcode_size, ← ByteArray.size_append]; exact hsz
  rw [uadd_toNat, show ((⟨128⟩ : UInt256)).toNat = 128 from by decide,
    ballotArgLen_toNat argBytes hsz, Nat.mod_eq_of_lt (by omega)]; omega

/-- Active words after the `mem[fp] ← n` array-length write: it grows the count by exactly one word,
    from `6 + n` to `7 + n`. -/
theorem ballotAllocAW (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size) :
    MachineState.M (ballotDecoderAW argBytes).toNat (⟨128⟩ + ballotArgLen argBytes).toNat 32 = 7 + n := by
  have hszval : argBytes.size = 64 + 32 * n :=
    abiArrayWords_size n elemBytes argBytes hstruct helems
  have haw : (ballotDecoderAW argBytes).toNat = 6 + n := by
    rw [ballotDecoderAW_toNat argBytes hsz h64, hszval]; omega
  unfold MachineState.M
  simp only [haw, ballotFp_toNat n elemBytes argBytes hstruct helems hsz]
  omega


/-- The new free pointer `newFP = fp + (0x20·n + 0x20) = 0xe0 + 0x40·n`. -/
theorem ballotNewFP_toNat (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (_h64 : 64 ≤ argBytes.size)
    (hn64 : 64 * n + 224 < 2 ^ 64) :
    ((⟨128⟩ + ballotArgLen argBytes) +
      (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨32⟩)).toNat = 224 + 64 * n := by
  have hfp : (⟨128⟩ + ballotArgLen argBytes).toNat = 192 + 32 * n :=
    ballotFp_toNat n elemBytes argBytes hstruct helems hsz
  have hszbig : (2:ℕ) ^ 64 < UInt256.size := by decide
  have hD : (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩).toNat = 32 * n :=
    ushl5_ofNat_toNat n (by have hb : (2:ℕ) ^ 64 ≤ 2 ^ 251 := by norm_num
                            omega)
  have hDplus : (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨32⟩).toNat = 32 * n + 32 := by
    rw [uadd_toNat, hD, show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega)]
  rw [uadd_toNat, hfp, hDplus, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The allocation overflow guard `iszero(newFP > 2^64-1 ∨ newFP < fp)` is taken (no revert): the new
    pointer neither overflows 64 bits nor wraps below `fp`.  `newFP` carries the raw `&~0x1f` rounding
    (cleaned via `alloc_round` inside the proof). -/
theorem ballotAllocOverflow (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (hn64 : 64 * n + 224 < 2 ^ 64) :
    UInt256.isZero (UInt256.lor
      (UInt256.lt ((⟨128⟩ + ballotArgLen argBytes) +
          UInt256.land (UInt256.lnot ⟨31⟩) (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨63⟩))
        (⟨128⟩ + ballotArgLen argBytes))
      (UInt256.gt ((⟨128⟩ + ballotArgLen argBytes) +
          UInt256.land (UInt256.lnot ⟨31⟩) (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨63⟩))
        (UInt256.sub (UInt256.shiftLeft ⟨1⟩ ⟨0x40⟩) ⟨1⟩))) ≠ ⟨0⟩ := by
  have hD32 : (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩).toNat = 32 * n :=
    ushl5_ofNat_toNat n (by have hb : (2:ℕ) ^ 64 ≤ 2 ^ 251 := by norm_num
                            omega)
  rw [alloc_round (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩) n hD32
      (by rw [hD32]; have hb : (2:ℕ) ^ 64 < 2 ^ 256 := by norm_num
          omega)]
  have hnewfp := ballotNewFP_toNat n elemBytes argBytes hstruct helems hsz h64 hn64
  have hfp := ballotFp_toNat n elemBytes argBytes hstruct helems hsz
  rw [ult_zero (by rw [hfp, hnewfp]; omega),
      ugt_zero (by rw [hnewfp, u64mask_toNat]; omega)]
  decide

/-- The data-fits guard `iszero(srcEnd > dataEnd)` is taken: the source elements end exactly at the
    appended data end (`srcEnd.toNat = dataEnd.toNat = 0xc0 + 0x20·n`). -/
theorem ballotAllocDataFits (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (_h64 : 64 ≤ argBytes.size)
    (hn64 : 64 * n + 224 < 2 ^ 64) :
    UInt256.isZero (UInt256.gt
      (⟨32⟩ + ((⟨128⟩ + UInt256.ofNat 32) + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩))
      (⟨128⟩ + ballotArgLen argBytes)) ≠ ⟨0⟩ := by
  have hfp := ballotFp_toNat n elemBytes argBytes hstruct helems hsz
  have hszb : (2:ℕ) ^ 64 < UInt256.size := by decide
  have hD : (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩).toNat = 32 * n :=
    ushl5_ofNat_toNat n (by have hb : (2:ℕ) ^ 64 ≤ 2 ^ 251 := by norm_num
                            omega)
  have e1 : ((⟨128⟩ + UInt256.ofNat 32) + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩).toNat
      = 160 + 32 * n := by
    rw [uadd_toNat, arrayHead_eq, ulit_toNat' _ (by decide : (160:ℕ) < UInt256.size), hD,
      Nat.mod_eq_of_lt (by omega)]
  have hsrcEnd : (⟨32⟩ + ((⟨128⟩ + UInt256.ofNat 32) + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩)).toNat
      = 192 + 32 * n := by
    rw [uadd_toNat, e1, show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ugt_zero (by rw [hsrcEnd, hfp])]
  decide

/-! ### Allocation trace (pc `0x120 → 0x172`)

`ballotDecoderAlloc` drives the full allocation: read the free pointer, compute the rounded size,
clear the two overflow guards, write `mem[0x40] ← newFP` and `mem[fp] ← n`, and arrive at the copy-loop
header with the array set up.  The free pointer is carried as an **abstract variable** `fp` (with
`hfp : fp = 0x80 + argLen`): materializing its concrete value forces `(ballotInitcode ++ argBytes).size`
to whnf the ~2.3 KB initcode array, which blows the elaborator — keeping `fp` opaque sidesteps that and
also threads cleanly into the loop/body (which use `fp` symbolically). -/

/-- Copy-loop-header memory: the allocation base — `newFP` stored at `mem[0x40]` and the array length
    `n` stored at `mem[fp]` (the copy loop then fills the elements above `fp`). -/
def ballotAllocMem (argBytes : ByteArray) (n : ℕ) (fp : UInt256) : ByteArray :=
  (UInt256.ofNat n).toByteArray.write 0
    ((fp + UInt256.land (UInt256.lnot ⟨31⟩) (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨63⟩)).toByteArray.write
      0 (ballotDecoderMem argBytes) 64 32)
    fp.toNat 32

open ballotCreationBlocks in
/-- **Allocation** (pc `0x120 → 0x172`): from the decoder-validations exit, drives the array allocation
    to the copy-loop header.  All four arithmetic guards (the two overflow `OR` checks and the data-fits
    `GT`) are taken; memory becomes `ballotAllocMem` and active-words grow to `7 + n`.  The free pointer
    is the abstract `fp = 0x80 + argLen`. -/
theorem ballotDecoderAlloc
    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {k C : ℕ} (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hszH : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (hn64 : 64 * n + 224 < 2 ^ 64)
    (fp : UInt256) (hfp : fp = ⟨128⟩ + ballotArgLen argBytes)
    (rd288 : RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨288⟩
      [UInt256.ofNat n, ⟨128⟩ + UInt256.ofNat 32, ⟨0⟩, ⟨128⟩,
        ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
      (ballotDecoderMem argBytes) (ballotDecoderAW argBytes) ByteArray.empty σ k C) :
    ∃ k' C', RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨370⟩
      [fp + ⟨32⟩, fp, UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩,
        ⟨32⟩ + (⟨128⟩ + UInt256.ofNat 32 + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩),
        ⟨128⟩ + UInt256.ofNat 32 + ⟨32⟩, ⟨0⟩, ⟨128⟩, ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
      (ballotAllocMem argBytes n fp) (UInt256.ofNat (7 + n)) ByteArray.empty σ k' C' := by
  have hpos : 0 < argBytes.size := by omega
  have hfpRead : memLoad (UInt256.ofNat 64) (ballotDecoderMem argBytes) = fp :=
    mloadWordValue_of_readWithPadding
      (by rw [ballotDecoderMem_size argBytes hszH hpos]; show 64 < 128 + argBytes.size; omega)
      (show (ballotDecoderMem argBytes).readWithPadding (UInt256.ofNat 64).toNat 32
          = UInt256.toByteArray fp by
        rw [hfp, show (UInt256.ofNat 64).toNat = 64 from rfl]
        exact ballotDecoderFreeptrRead argBytes hszH hpos)
  have haw1 : M (ballotDecoderAW argBytes) (UInt256.ofNat 64) ⟨32⟩ = ballotDecoderAW argBytes := by
    rw [M, show (UInt256.ofNat 64).toNat = 64 from rfl, show (⟨32⟩ : UInt256).toNat = 32 from rfl,
      ballotDecoderAW_mloadStable argBytes hszH h64 64 (by omega), u256_ofNat_toNat]
  have haw2 : M (ballotDecoderAW argBytes) fp ⟨32⟩ = UInt256.ofNat (7 + n) := by
    rw [M, show (⟨32⟩ : UInt256).toNat = 32 from rfl, hfp,
      ballotAllocAW n elemBytes argBytes hstruct helems hszH h64]
  rw [ballotInitcode_append] at rd288 ⊢
  have r1 := ballotCreation_block_288_taken (by rd_stack)
    (by rw [hfpRead, hfp]; exact ballotAllocOverflow n elemBytes argBytes hstruct helems hszH h64 hn64)
    rd288
  simp only [rd_block, hfpRead, haw1] at r1
  have r2 := ballotCreation_block_334_taken (by rd_stack)
    (ballotAllocDataFits n elemBytes argBytes hstruct helems hszH h64 hn64) r1
  simp only [rd_block, haw1, haw2] at r2
  have r3 := ballotCreation_block_363 (by rd_stack) r2
  simp only [rd_block] at r3
  have l32 : UInt256.ofNat 32 = ⟨32⟩ := by decide
  have l31 : UInt256.ofNat 31 = ⟨31⟩ := by decide
  have l5 : UInt256.ofNat 5 = ⟨5⟩ := by decide
  have l63 : UInt256.ofNat 63 = ⟨63⟩ := by decide
  have l64 : (UInt256.ofNat 64).toNat = 64 := by decide
  refine ⟨_, _, r3.ballotCast ?_ ?_ rfl rfl⟩
  · simp only [l32]
  · unfold ballotAllocMem; simp only [l31, l5, l63, l64]

/-! ### Copy loop (pc `0x172 → 0x18e`) — memory foundation

The copy loop reads each `bytes32[]` element out of the (intact) calldata-args region `[0xc0, 0xc0+0x20·n)`
and writes it into the freshly allocated array above `fp`.  The first step is that the allocation left
the source region untouched. -/

/-- The copy loop's source region survives allocation: reading element `j < n` from `ballotAllocMem`
    agrees with `ballotDecoderMem` (the `mem[0x40]` and `mem[fp]` writes lie strictly below/above it). -/
theorem ballotAllocMem_src_read (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (fp : UInt256) (hfp : fp = ⟨128⟩ + ballotArgLen argBytes)
    (j : ℕ) (hj : j < n) :
    (ballotAllocMem argBytes n fp).readWithPadding (192 + 32 * j) 32
      = (ballotDecoderMem argBytes).readWithPadding (192 + 32 * j) 32 := by
  have hpos : 0 < argBytes.size := by omega
  have hszval : argBytes.size = 64 + 32 * n :=
    abiArrayWords_size n elemBytes argBytes hstruct helems
  have hdmsz : (ballotDecoderMem argBytes).size = 128 + argBytes.size :=
    ballotDecoderMem_size argBytes hsz hpos
  have hfpval : fp.toNat = 192 + 32 * n := by
    rw [hfp]; exact ballotFp_toNat n elemBytes argBytes hstruct helems hsz
  have hW1 : ((UInt256.toByteArray
      (fp + UInt256.land (UInt256.lnot ⟨31⟩) (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨63⟩))).write 0
      (ballotDecoderMem argBytes) 64 32).size = 128 + argBytes.size := by
    rw [write32_eq _ _ 64 (by rw [toByteArray_size]) (by rw [hdmsz]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, hdmsz, toByteArray_size]
    omega
  unfold ballotAllocMem
  rw [write32_read_below _ _ fp.toNat (192 + 32 * j) (by rw [toByteArray_size])
        (by rw [hW1, hfpval, hszval]; omega) (by rw [hfpval]; omega),
      write32_read_above _ _ 64 (192 + 32 * j) (by rw [toByteArray_size])
        (by rw [hdmsz]; omega) (by omega) (by rw [hdmsz, hszval]; omega)]


/-! ### Copy loop (pc `0x172 → 0x18e`) — the full element-copy via `RD.whileLoopCarry`

Carries `(dst, src, garbage, mem, i)`; the invariant tracks the source region (intact) and the
destination words written so far.  One body iteration (`MLOAD` source word, `MSTORE` to the array,
advance both pointers, `aw` grows one word) is proved once; `RD.whileLoopCarry` lifts it over the
symbolic length `n`.  Result at `0x18e`: the array `[fp+0x20 + 0x20·j ↦ source[j] | j < n]`. -/

private structure CopyState where
  dst : UInt256
  src : UInt256
  g : UInt256
  mem : ByteArray
  i : ℕ

theorem ballotAllocMem_size (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hsz : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (fp : UInt256) (hfp : fp = ⟨128⟩ + ballotArgLen argBytes) :
    (ballotAllocMem argBytes n fp).size = 224 + 32 * n := by
  have hpos : 0 < argBytes.size := by omega
  have hszval : argBytes.size = 64 + 32 * n :=
    abiArrayWords_size n elemBytes argBytes hstruct helems
  have hdmsz : (ballotDecoderMem argBytes).size = 128 + argBytes.size :=
    ballotDecoderMem_size argBytes hsz hpos
  have hfpval : fp.toNat = 192 + 32 * n := by
    rw [hfp]; exact ballotFp_toNat n elemBytes argBytes hstruct helems hsz
  have hW1 : ((UInt256.toByteArray
      (fp + UInt256.land (UInt256.lnot ⟨31⟩) (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩ + ⟨63⟩))).write 0
      (ballotDecoderMem argBytes) 64 32).size = 128 + argBytes.size := by
    rw [write32_eq _ _ 64 (by rw [toByteArray_size]) (by rw [hdmsz]; omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, hdmsz, toByteArray_size]
    omega
  unfold ballotAllocMem
  rw [write32_eq _ _ fp.toNat (by rw [toByteArray_size]) (by rw [hW1, hfpval, hszval]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, hW1, toByteArray_size, hfpval, hszval]
  omega

set_option maxRecDepth 10000
open ballotCreationBlocks in
theorem ballotDecoderCopyLoop
    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {k C : ℕ} (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hszH : (ballotInitcode ++ argBytes).size < UInt256.size) (h64 : 64 ≤ argBytes.size)
    (hn64 : 64 * n + 224 < 2 ^ 64)
    (fp : UInt256) (hfp : fp = ⟨128⟩ + ballotArgLen argBytes)
    (h : RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨370⟩
      [fp + ⟨32⟩, fp, UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩,
        ⟨32⟩ + (⟨128⟩ + UInt256.ofNat 32 + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩),
        ⟨128⟩ + UInt256.ofNat 32 + ⟨32⟩, ⟨0⟩, ⟨128⟩, ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
      (ballotAllocMem argBytes n fp) (UInt256.ofNat (7 + n)) ByteArray.empty σ k C) :
    ∃ (mem' : ByteArray) (dst' src' gg : UInt256) (k' C' : ℕ),
      mem'.size = 224 + 32 * n + 32 * n ∧
      (∀ j, j < n → mem'.readWithPadding (224 + 32 * n + 32 * j) 32
        = UInt256.toByteArray (uInt256OfByteArray
            ((ballotAllocMem argBytes n fp).readWithPadding (192 + 32 * j) 32))) ∧
      RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨398⟩
        [dst', fp, gg,
          ⟨32⟩ + (⟨128⟩ + UInt256.ofNat 32 + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩),
          src', ⟨0⟩, ⟨128⟩, ⟨128⟩ + ballotArgLen argBytes, ⟨46⟩]
        mem' (UInt256.ofNat (7 + n + n)) ByteArray.empty σ k' C' := by
  set srcEnd : UInt256 :=
    ⟨32⟩ + (⟨128⟩ + UInt256.ofNat 32 + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩) with hsrcEnd
  set de : UInt256 := ⟨128⟩ + ballotArgLen argBytes with hde
  let srcWords : ℕ → UInt256 := fun j =>
    uInt256OfByteArray ((ballotAllocMem argBytes n fp).readWithPadding (192 + 32 * j) 32)
  let Inv : ℕ → CopyState → Prop := fun v a =>
    a.i + v = n ∧ a.src.toNat = 192 + 32 * a.i ∧ a.dst.toNat = 224 + 32 * n + 32 * a.i ∧
      a.mem.size = 224 + 32 * n + 32 * a.i ∧
      (∀ j, j < n → a.mem.readWithPadding (192 + 32 * j) 32 = UInt256.toByteArray (srcWords j)) ∧
      (∀ j, j < a.i → a.mem.readWithPadding (224 + 32 * n + 32 * j) 32 = UInt256.toByteArray (srcWords j))
  let stk : CopyState → List UInt256 := fun a =>
    [a.dst, fp, a.g, srcEnd, a.src, ⟨0⟩, ⟨128⟩, de, ⟨46⟩]
  let stateMem : CopyState → ByteArray := fun a => a.mem
  let stateAw : CopyState → UInt256 := fun a => UInt256.ofNat (7 + n + a.i)
  let exitStk : CopyState → List UInt256 := fun a =>
    [a.dst, fp, a.g, srcEnd, a.src, ⟨0⟩, ⟨128⟩, de, ⟨46⟩]
  have hsrcEndNat : srcEnd.toNat = 192 + 32 * n := by
    have hszb : (2:ℕ) ^ 64 < UInt256.size := by decide
    have hD : (UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩).toNat = 32 * n :=
      ushl5_ofNat_toNat n (by have hb : (2:ℕ) ^ 64 ≤ 2 ^ 251 := by norm_num
                              omega)
    have e1 : ((⟨128⟩ + UInt256.ofNat 32) + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩).toNat
        = 160 + 32 * n := by
      rw [uadd_toNat, arrayHead_eq, ulit_toNat' _ (by decide : (160:ℕ) < UInt256.size), hD,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsrcEnd, uadd_toNat, e1, show ((⟨32⟩ : UInt256)).toNat = 32 from by decide,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hexit : ∀ a, Inv 0 a → ∀ kk CC,
      RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨370⟩
        (stk a) (stateMem a) (stateAw a) ByteArray.empty σ kk CC →
      ∃ k' C', RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨398⟩
        (exitStk a) (stateMem a) (stateAw a) ByteArray.empty σ k' C' := by
    intro a hInv kk CC hh
    obtain ⟨hvar, hsrc, _, _, _, _⟩ := hInv
    dsimp only [stk, stateMem, stateAw] at hh
    have hltz : UInt256.lt a.src srcEnd = ⟨0⟩ := by
      apply ult_zero; rw [hsrcEndNat, hsrc]; omega
    rw [ballotInitcode_append] at hh ⊢
    exact ⟨_, _, ballotCreation_block_370_taken (by rd_stack) (by rw [hltz]; decide) hh⟩
  have hbody : ∀ v a, Inv (v + 1) a → ∀ kk CC,
      RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨370⟩
        (stk a) (stateMem a) (stateAw a) ByteArray.empty σ kk CC →
      ∃ a' k' C', Inv v a' ∧
        RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨370⟩
          (stk a') (stateMem a') (stateAw a') ByteArray.empty σ k' C' := by
    intro v a hInv kk CC hh
    obtain ⟨hvar, hsrc, hdst, hsize, hsrcRead, hdstRead⟩ := hInv
    dsimp only [stk, stateMem, stateAw] at hh
    have hszb : (2:ℕ) ^ 64 < UInt256.size := by decide
    have hin : a.i < n := by omega
    have hawN : (UInt256.ofNat (7 + n + a.i)).toNat = 7 + n + a.i := ulit_toNat' _ (by omega)
    have hread : a.mem.readWithPadding a.src.toNat 32 = UInt256.toByteArray (srcWords a.i) := by
      rw [hsrc]; exact hsrcRead a.i hin
    have hlt1 : UInt256.lt a.src srcEnd = ⟨1⟩ := by
      apply ult_one; rw [hsrcEndNat, hsrc]; omega
    have hsrcLt : a.src.toNat < a.mem.size := by rw [hsrc, hsize]; omega
    have hsrcAw : ¬ a.src ≥ UInt256.ofNat (7 + n + a.i) * ⟨32⟩ := by
      intro hge
      have hge' : (UInt256.ofNat (7 + n + a.i) * ⟨32⟩).toNat ≤ a.src.toNat := hge
      rw [show UInt256.ofNat (7 + n + a.i) * ⟨32⟩
            = UInt256.mul (UInt256.ofNat (7 + n + a.i)) ⟨32⟩ from rfl,
        u256_mul_toNat, hawN, show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, hsrc,
        Nat.mod_eq_of_lt (by omega)] at hge'
      omega
    have hdmend : a.dst.toNat = a.mem.size := by rw [hdst, hsize]
    rw [ballotInitcode_append] at hh
    have hm : memLoad a.src a.mem = srcWords a.i := mloadWordValue_of_readWithPadding hsrcLt hread
    have haw1 : M (UInt256.ofNat (7 + n + a.i)) a.src ⟨32⟩ = UInt256.ofNat (7 + n + a.i) := by
      rw [M, hawN, hsrc, show (⟨32⟩ : UInt256).toNat = 32 from rfl, m_copy_stable]
    have haw2 : M (UInt256.ofNat (7 + n + a.i)) a.dst ⟨32⟩ = UInt256.ofNat (7 + n + a.i + 1) := by
      rw [M, hawN, hdst, show (⟨32⟩ : UInt256).toNat = 32 from rfl, m_copy_grow]; congr 1; omega
    have res := ballotCreation_block_379 (by rd_stack)
      (ballotCreation_block_370_fallthrough (by rd_stack) (by rw [hlt1]; decide) hh)
    simp only [rd_block, hm, haw1, haw2] at res
    have l32 : UInt256.ofNat 32 = ⟨32⟩ := by decide
    simp only [l32] at res
    set a' : CopyState := ⟨⟨32⟩ + a.dst, ⟨32⟩ + a.src, srcWords a.i,
      (UInt256.toByteArray (srcWords a.i)).write 0 a.mem a.dst.toNat 32, a.i + 1⟩ with ha'
    have hInvA' : Inv v a' := by
      refine ⟨by show a.i + 1 + v = n; omega, ?_, ?_, ?_, ?_, ?_⟩
      · show (⟨32⟩ + a.src).toNat = 192 + 32 * (a.i + 1)
        rw [uadd_toNat, show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, hsrc,
          Nat.mod_eq_of_lt (by omega)]; omega
      · show (⟨32⟩ + a.dst).toNat = 224 + 32 * n + 32 * (a.i + 1)
        rw [uadd_toNat, show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, hdst,
          Nat.mod_eq_of_lt (by omega)]; omega
      · show ((UInt256.toByteArray (srcWords a.i)).write 0 a.mem a.dst.toNat 32).size
          = 224 + 32 * n + 32 * (a.i + 1)
        rw [hdmend, write_at_end_eq _ _ 32 (by norm_num) (by rw [toByteArray_size]),
          ByteArray.size_append, ByteArray.size_extract, hsize, toByteArray_size]; omega
      · show ∀ j, j < n → ((UInt256.toByteArray (srcWords a.i)).write 0 a.mem a.dst.toNat 32).readWithPadding
            (192 + 32 * j) 32 = UInt256.toByteArray (srcWords j)
        intro j hj
        rw [write32_read_below _ _ a.dst.toNat (192 + 32 * j) (by rw [toByteArray_size])
            (by rw [hdmend]) (by rw [hdst]; omega)]
        exact hsrcRead j hj
      · show ∀ j, j < a.i + 1 → ((UInt256.toByteArray (srcWords a.i)).write 0 a.mem a.dst.toNat 32).readWithPadding
            (224 + 32 * n + 32 * j) 32 = UInt256.toByteArray (srcWords j)
        intro j hj
        rcases Nat.lt_or_ge j a.i with hlt | hge
        · rw [write32_read_below _ _ a.dst.toNat (224 + 32 * n + 32 * j) (by rw [toByteArray_size])
              (by rw [hdmend]) (by rw [hdst]; omega)]
          exact hdstRead j hlt
        · have hje : j = a.i := by omega
          subst hje
          rw [show 224 + 32 * n + 32 * a.i = a.dst.toNat from hdst.symm,
            write32_read_back _ _ a.dst.toNat (by rw [toByteArray_size]) (by rw [hdmend])]
          apply ByteArray.ext
          rw [ByteArray.data_extract]
          have hs : (srcWords a.i).toByteArray.data.size = 32 := toByteArray_size (srcWords a.i)
          rw [Array.extract_eq_self_of_le (by rw [hs])]
    obtain ⟨k', C', res'⟩ :
        ∃ k' C', RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨370⟩
          (stk a') (stateMem a') (stateAw a') ByteArray.empty σ k' C' :=
      ⟨_, _, by dsimp only [stk, stateMem, stateAw, a']; rw [ballotInitcode_append]; exact res⟩
    exact ⟨a', k', C', hInvA', res'⟩
  obtain ⟨a', k', C', hInvF, hrdF⟩ :=
    RD.whileLoopCarry (code := ballotInitcode ++ argBytes) (ee := I) (g := g)
      (s0 := initState σ g A I) (rdata := ByteArray.empty) (acc := σ)
      (α := CopyState) ⟨370⟩ ⟨398⟩ Inv stk stateMem stateAw exitStk hexit hbody
      n ⟨fp + ⟨32⟩, ⟨128⟩ + UInt256.ofNat 32 + ⟨32⟩, UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩,
        ballotAllocMem argBytes n fp, 0⟩
      (by
        have hszb : (2:ℕ) ^ 64 < UInt256.size := by decide
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · show (0:ℕ) + n = n; omega
        · show (⟨128⟩ + UInt256.ofNat 32 + ⟨32⟩).toNat = 192 + 32 * 0
          rw [uadd_toNat, arrayHead_eq, ulit_toNat' _ (by decide : (160:ℕ) < UInt256.size),
            show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, Nat.mod_eq_of_lt (by decide)]
        · show (fp + ⟨32⟩).toNat = 224 + 32 * n + 32 * 0
          rw [uadd_toNat, hfp, ballotFp_toNat n elemBytes argBytes hstruct helems hszH,
            show ((⟨32⟩ : UInt256)).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega)]; omega
        · show (ballotAllocMem argBytes n fp).size = 224 + 32 * n + 32 * 0
          rw [ballotAllocMem_size n elemBytes argBytes hstruct helems hszH h64 fp hfp]; omega
        · intro j hj
          exact read32_roundtrip (ballotAllocMem argBytes n fp) (192 + 32 * j)
            (by rw [ballotAllocMem_size n elemBytes argBytes hstruct helems hszH h64 fp hfp]; omega)
        · intro j hj; exact absurd hj (by show ¬ j < (0:ℕ); omega))
      k C
      (by dsimp only [stk, stateMem, stateAw]; simpa using h)
  obtain ⟨hi, _, _, hsize', _, hdstR'⟩ := hInvF
  have hin : a'.i = n := by omega
  refine ⟨a'.mem, a'.dst, a'.src, a'.g, k', C', by rw [hsize', hin], ?_, ?_⟩
  · intro j hj; exact hdstR' j (by rw [hin]; exact hj)
  · dsimp only [exitStk, stateMem, stateAw] at hrdF; rw [hin] at hrdF; exact hrdF

open ballotCreationBlocks in
/-- Cleanup (pc `0x18e → 0x2e`): pop/swap the loop scratch off the stack and JUMP to the body entry. -/
theorem ballotDecoderCleanup
    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {k C : ℕ} (argBytes : ByteArray) (fp dst' src' gg srcEnd de : UInt256)
    (memv : ByteArray) (awv : UInt256)
    (h : RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨398⟩
      [dst', fp, gg, srcEnd, src', ⟨0⟩, ⟨128⟩, de, ⟨46⟩]
      memv awv ByteArray.empty σ k C) :
    ∃ k' C', RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨46⟩
      [fp] memv awv ByteArray.empty σ k' C' := by
  rw [ballotInitcode_append] at h ⊢
  exact ⟨_, _, ballotCreation_block_398 (by rd_stack) (by decide +kernel) h⟩

/-- Compose the constructor prologue and ABI decoder: after validating and materializing the
    `bytes32[]` constructor argument, execution returns to the constructor body entry at pc `0x2e`
    with the decoded memory array pointer on the stack.  The remaining proof obligations after this
    point are the constructor's storage writes and final runtime `RETURN`. -/
theorem ballotReachConstructorBody

    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    (n : ℕ) (elemBytes : List UInt8) (argBytes : ByteArray)
    (hstruct : argBytes = (ABI.natBytes 32 ++ (ABI.natBytes n ++ elemBytes)).toByteArray)
    (helems : elemBytes.length = 32 * n)
    (hszH : (ballotInitcode ++ argBytes).size < UInt256.size)
    (h64 : 64 ≤ argBytes.size) (h255 : argBytes.size < 2 ^ 255 - 128)
    (hn : n < 2 ^ 64) (hn64 : 64 * n + 224 < 2 ^ 64)
    (hcode : I.code = ballotInitcode ++ argBytes) (hwv : I.weiValue = ⟨0⟩) :
    ∃ (fp : UInt256) (mem : ByteArray) (aw : UInt256) (k C : ℕ),
      fp = ⟨128⟩ + ballotArgLen argBytes ∧
      mem.size = 224 + 32 * n + 32 * n ∧
      RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨46⟩
        [fp] mem aw ByteArray.empty σ k C := by
  obtain ⟨k210, C210, rd210⟩ := ballotReachDecoder
    (σ := σ) (A := A) (I := I)
    (g := g) argBytes hcode hwv
  obtain ⟨k288, C288, rd288⟩ := ballotDecoderValidations
    (σ := σ) (A := A) (I := I)
    (g := g) n elemBytes argBytes hstruct hszH h64 h255 hn rd210
  let fp : UInt256 := ⟨128⟩ + ballotArgLen argBytes
  obtain ⟨k370, C370, rd370⟩ := ballotDecoderAlloc
    (σ := σ) (A := A) (I := I)
    (g := g) n elemBytes argBytes hstruct helems hszH h64 hn64 fp rfl rd288
  obtain ⟨mem', dst', src', gg, k398, C398, hmemSize, _hcopy, rd398⟩ :=
    ballotDecoderCopyLoop
      (σ := σ) (A := A) (I := I)
      (g := g) n elemBytes argBytes hstruct helems hszH h64 hn64 fp rfl rd370
  obtain ⟨k46, C46, rd46⟩ := ballotDecoderCleanup
    (σ := σ) (A := A) (I := I)
    (g := g) argBytes fp dst' src' gg
    (⟨32⟩ + (⟨128⟩ + UInt256.ofNat 32 + UInt256.shiftLeft (UInt256.ofNat n) ⟨5⟩))
    (⟨128⟩ + ballotArgLen argBytes) mem' (UInt256.ofNat (7 + n + n)) rd398
  exact ⟨fp, mem', UInt256.ofNat (7 + n + n), k46, C46, rfl, hmemSize, rd46⟩

/-! ## Constructor body — initial storage setup (pc `0x2e → 0x50`)

Before the proposal loop, solc writes `chairperson = msg.sender`, materializes the
`voters[msg.sender]` mapping slot in scratch memory, and writes the chairperson's voter weight to
one.  The proposal loop starts at pc `0x50` with stack `[i = 0, proposalNamesPtr]`.
-/

abbrev ballotSourceWord (I : ExecutionEnv) : UInt256 := UInt256.ofNat I.source.val

def ballotStorageWord (σ : AccountMap) (I : ExecutionEnv) (slot : UInt256) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun ac => ac.storage.getD slot ⟨0⟩)

def ballotCtorChairWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor
    (UInt256.land (ballotStorageWord σ I ⟨0⟩) (UInt256.lnot solcAddrMask))
    (ballotSourceWord I)

def ballotCtorScratchMem (I : ExecutionEnv) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray ⟨1⟩).write 0
    ((UInt256.toByteArray (ballotSourceWord I)).write 0 mem 0 32) 32 32

def ballotCtorVoterSlot (I : ExecutionEnv) (mem : ByteArray) : UInt256 :=
  UInt256.ofNat (fromByteArrayBigEndian
    (KEC ((ballotCtorScratchMem I mem).readWithPadding 0 64)))

def ballotCtorPreludeMap (σ : AccountMap) (I : ExecutionEnv)
    (mem : ByteArray) : AccountMap :=
  sstoreAccountMap I.codeOwner
    (sstoreAccountMap I.codeOwner σ ⟨0⟩ (ballotCtorChairWord σ I))
    (ballotCtorVoterSlot I mem) ⟨1⟩

open ballotCreationBlocks in
/-- The constructor body prefix writes `chairperson` and `voters[chairperson].weight`, then reaches
    the proposal loop header at pc `0x50`. -/
theorem ballotConstructorPrelude
    {σ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    {k C : ℕ} (n : ℕ) (argBytes : ByteArray) (fp : UInt256) (mem : ByteArray)
    (_hmemSize : mem.size = 224 + 32 * n + 32 * n)
    (hn64 : 64 * n + 224 < 2 ^ 64)
    (hperm : I.perm = true)
    (h : RD fork (ballotInitcode ++ argBytes) I g (initState σ g A I) ⟨46⟩
      [fp] mem (UInt256.ofNat (7 + n + n)) ByteArray.empty σ k C) :
    ∃ k' C', RD fork (ballotInitcode ++ argBytes) I g
      (initState σ g A I) ⟨80⟩ [⟨0⟩, fp]
      (ballotCtorScratchMem I mem) (UInt256.ofNat (7 + n + n)) ByteArray.empty
      (ballotCtorPreludeMap σ I mem) k' C' := by
  have hawLt : 7 + n + n < UInt256.size := by
    unfold UInt256.size
    omega
  have hawN : (UInt256.ofNat (7 + n + n)).toNat = 7 + n + n := by
    rw [UInt256.toNat_ofNat_of_lt hawLt]
  have hM0 : MachineState.M (7 + n + n) 0 32 = 7 + n + n := by
    unfold MachineState.M; simp only []; omega
  have hM32 : MachineState.M (7 + n + n) 32 32 = 7 + n + n := by
    unfold MachineState.M; simp only []; omega
  have hM64 : MachineState.M (7 + n + n) 0 64 = 7 + n + n := by
    unfold MachineState.M; simp only []; omega
  have haw : M (M (M (UInt256.ofNat (7 + n + n)) ⟨0⟩ ⟨32⟩) (UInt256.ofNat 32) ⟨32⟩) ⟨0⟩
      (UInt256.ofNat 64) = UInt256.ofNat (7 + n + n) := by
    simp only [M, show (⟨0⟩ : UInt256).toNat = 0 from rfl, show (⟨32⟩ : UInt256).toNat = 32 from rfl,
      show (UInt256.ofNat 32).toNat = 32 from rfl, show (UInt256.ofNat 64).toNat = 64 from rfl,
      hawN, hM0, hM32, hM64]
  have hmem : (UInt256.ofNat 1).toByteArray.write 0
      ((UInt256.ofNat I.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)
      (UInt256.ofNat 32).toNat 32 = ballotCtorScratchMem I mem := rfl
  have hslot : keccakWord ⟨0⟩ (UInt256.ofNat 64) (ballotCtorScratchMem I mem) =
      ballotCtorVoterSlot I mem := rfl
  have hchair :
      UInt256.lor (UInt256.ofNat I.source.val)
          (UInt256.land
            (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160))
              (UInt256.ofNat 1)))
            (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
              (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) =
        ballotCtorChairWord σ I := by
    rw [ballot_addrMask]
    unfold ballotCtorChairWord
    rw [u256_land_comm, u256_lor_comm]; rfl
  rw [ballotInitcode_append] at h ⊢
  obtain ⟨_, _, r⟩ := ballotCreation_block_46 (by rd_stack) hperm h
  simp only [rd_block, hmem, hslot, haw, hchair] at r
  exact ⟨_, _, r⟩

end Ballot
