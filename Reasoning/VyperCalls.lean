import Reasoning.ExternalCall
import Reasoning.Solc
import Reasoning.VyperDispatch

/-!
# Typed external calls in Vyper bytecode

Vyper's `extcall`/`staticcall` to an interface function is a `CALL` (value 0) or `STATICCALL`
whose input is the ABI encoding the spec's `externalABI.encode?` produces.  The bridges below
pair the opcode's `RD` step (`RD.typedCall`/`RD.typedStaticcall`, or the depth-limit step) with
Stele's `typedCallViaEVM` from a frame of the cursor, in one statement for both depth cases.  The
decode lemmas evaluate `decodeReturnValue?` (modern mode) on a `uint256`/`bool` return word.
-/

open Stele ABI EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Reasoning.Theory Reasoning.Reach Reasoning.VyperDispatch

namespace Reasoning.VyperCalls

set_option maxRecDepth 2000000

/-! ## The output buffer -/

/-- A call that returned nothing writes nothing: the memory is only grown. -/
theorem callOutputMem_empty (mem : ByteArray) (i isz o osz : U256) :
    callOutputMem mem .empty i isz o osz = grow mem [(i, isz), (o, osz)] := by
  unfold callOutputMem memoryWrite
  simp

/-- A call with no output buffer leaves the grown memory unchanged. -/
theorem write_out_zero (mem out : ByteArray) (i isz o : U256) :
    callOutputMem mem out i isz o 0 = grow mem [(i, isz), (o, 0)] := by
  unfold callOutputMem memoryWrite
  simp

/-- The first return word, as MLOAD reads it from the return buffer. -/
abbrev retWord (out : ByteArray) : U256 := calldataWord out 0

/-- The 32 bytes of the first return word are the first 32 bytes of the output. -/
theorem wordBytes_retWord (out : ByteArray) (h32 : 32 ≤ out.size) :
    wordBytes (retWord out) = out.extract 0 32 := by
  rw [retWord, calldataWord, EthLib.Execution.Evm.Logic.wordBytes_loadWord h32, memoryReadBytes, ite_eq_right (by decide)]

/-- Writing a return of at least a word into a 32-byte buffer is writing its first word. -/
theorem write_out_eq_word (mem out : ByteArray) (i isz o : U256) (h32 : 32 ≤ out.size) :
    callOutputMem mem out i isz o 32 =
      memoryWrite (grow mem [(i, isz), (o, 32)]) o.toNat (wordBytes (retWord out)) := by
  unfold callOutputMem
  rw [wordBytes_retWord out h32, show min (32 : U256).toNat out.size = 32 by
    rw [show (32 : U256).toNat = 32 from rfl]; omega]

section Bridges

variable {fork : Fork} {code : ByteArray} {msg : Message fork} {g : Nat} {e0 : Evm fork Nat}
  {pc : Nat} {mem rdata : ByteArray} {st : TransactionState} {C : Nat}

/-- A `CALL` with value 0, bridged to Stele's typed call, at any depth: unless the run is
    unconstrained, Stele's `typedCallViaEVM` from a frame of the cursor has the outcome the cursor
    goes on with (at the depth limit, the call not made: `false`, no output). -/
theorem typedCallBridge {cfg : Config} {name : Ident} {args : List Value}
    {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : EthLib.Execution.Evm.Logic.Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: 0 :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .call)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : EthLib.Execution.Evm.Logic.Routes fork st calleeCode route)
    (hcd : cfg.externalABI.encode? name args =
      some (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)) :
    ∃ (z : Bool) (out : ByteArray) (st' : TransactionState) (C' : Nat),
      C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if z then 1 else 0) :: t)
        (callOutputMem mem out i isz o osz) out st' C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ (e evm' : Evm fork Nat), e.message = msg ∧ dropReads e.state = dropReads st ∧
          typedCallViaEVM fork cfg e (toAddressMasked a) name 0 args (z, evm', out)) := by
  by_cases hd : msg.depth + 1 ≤ STACK_DEPTH_LIMIT
  · obtain ⟨C', child, hC, rd, hor⟩ := RD.typedCall hfork h hdec hcode hroute hd hcd
    refine ⟨_, _, _, C', hC, rd, hor.imp_right ?_⟩
    rintro ⟨e, hm, hs, hcall⟩
    exact ⟨e, _, hm, hs, hcall⟩
  · obtain ⟨C', hC, rd⟩ := RD.callDepthLimit hfork h hdec hcode hroute (by omega)
    exact ⟨false, .empty, st, C', hC, by rw [callOutputMem_empty]; exact rd,
      Or.inr ⟨_, _, rfl, rfl, callNotMade_depthLimit (evm := { e0 with message := msg, state := st })
        hcd (show STACK_DEPTH_LIMIT < msg.depth + 1 by omega)⟩⟩

/-- A `STATICCALL`, bridged to Stele's typed view call (`perm := false`), at any depth. -/
theorem typedStaticCallBridge {cfg : Config} {name : Ident} {args : List Value}
    {ga a i isz o osz : U256} {t : List U256} {calleeCode : ByteArray}
    {route : EthLib.Execution.Evm.Logic.Route} (hfork : .berlin ≤ fork)
    (h : RD fork code msg g e0 pc (ga :: a :: i :: isz :: o :: osz :: t) mem rdata st C)
    (hdec : opAt fork code pc = some .staticcall)
    (hcode : st.getCode (st.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    (hroute : EthLib.Execution.Evm.Logic.Routes fork st calleeCode route)
    (hcd : cfg.externalABI.encode? name args =
      some (memoryReadBytes (grow mem [(i, isz), (o, osz)]) i.toNat isz.toNat)) :
    ∃ (z : Bool) (out : ByteArray) (st' : TransactionState) (C' : Nat),
      C ≤ C' ∧
      RD fork code msg g e0 (pc + 1) ((if z then 1 else 0) :: t)
        (callOutputMem mem out i isz o osz) out st' C' ∧
      (unconstrained (run fork msg.gas e0) ∨
        ∃ (e evm' : Evm fork Nat), e.message = msg ∧ dropReads e.state = dropReads st ∧
          typedCallViaEVM fork cfg e (toAddressMasked a) name 0 args (z, evm', out) false) := by
  by_cases hd : msg.depth + 1 ≤ STACK_DEPTH_LIMIT
  · obtain ⟨C', child, hC, rd, hor⟩ := RD.typedStaticcall hfork h hdec hcode hroute hd hcd
    refine ⟨_, _, _, C', hC, rd, hor.imp_right ?_⟩
    rintro ⟨e, hm, hs, hcall⟩
    exact ⟨e, _, hm, hs, hcall⟩
  · obtain ⟨C', hC, rd⟩ := RD.callKindDepthLimit (kind := .staticcall) hfork h hdec
      EthLib.Execution.Evm.Logic.instruction_staticcall
      (EthLib.Execution.Evm.Logic.messageInstruction_staticcall (Nat.le_trans (by decide) hfork))
      hcode hroute (by omega)
    exact ⟨false, .empty, st, C', hC, by rw [callOutputMem_empty]; exact rd,
      Or.inr ⟨_, _, rfl, rfl, callNotMade_depthLimit (evm := { e0 with message := msg, state := st })
        hcd (show STACK_DEPTH_LIMIT < msg.depth + 1 by omega)⟩⟩

end Bridges

/-! ## Return decoding (modern mode) -/

theorem bytesToWord_take32_retWord (out : ByteArray) (h32 : 32 ≤ out.size) :
    ABI.bytesToWord ((out.toList.drop 0).take 32) = retWord out := by
  have hm := EthLib.Execution.Evm.Logic.memoryReadBytes_eq_bufferRead out
    (offset := 0) (length := 32) (by omega)
  rw [memoryReadBytes, ite_eq_right (by decide)] at hm
  rw [List.drop_zero, bytesToWord_take32_eq_extract0_32, hm, retWord, calldataWord, loadWord]
  simp [byteArray_toList_eq]

theorem decodeReturn_uint256_ok (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255) :
    ABI.decodeReturnValue? abiUInt256 out = some (uint256Value (retWord out)) := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : (out.toList.take 32).length = 32 := by
    rw [List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out h32
  rw [List.drop_zero] at hword
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), ite_eq_right (by rw [htlen]; omega),
    decodeScalarWords_uint256_ok htake, hword]

theorem decodeReturn_uint256_short (out : ByteArray) (h : out.size < 32) :
    ABI.decodeReturnValue? abiUInt256 out = none := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), ite_eq_right (by rw [htlen]; omega),
    decodeScalarWords_uint256_none_short (by rw [htlen]; omega)]

theorem decodeReturn_bool_zero (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hw : retWord out = 0) :
    ABI.decodeReturnValue? abiBool out = some (.bool false) := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : ((out.toList.drop 0).take 32).length = 32 := by
    rw [List.drop_zero, List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out h32
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), ite_eq_right (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_ok_zero (start := 0) htake (by rw [hword]; exact hw)]
  rfl

theorem decodeReturn_bool_one (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hw : retWord out = 1) :
    ABI.decodeReturnValue? abiBool out = some (.bool true) := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : ((out.toList.drop 0).take 32).length = 32 := by
    rw [List.drop_zero, List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out h32
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), ite_eq_right (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_ok_one (start := 0) htake (by rw [hword]; exact hw)]
  rfl

theorem decodeReturn_bool_noncanon (out : ByteArray) (h32 : 32 ≤ out.size)
    (hbig : out.size < 2 ^ 255) (hnz : retWord out ≠ 0) (hno : retWord out ≠ 1) :
    ABI.decodeReturnValue? abiBool out = none := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : ((out.toList.drop 0).take 32).length = 32 := by
    rw [List.drop_zero, List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out h32
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), ite_eq_right (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_none_noncanon (start := 0) htake (by rw [hword]; exact hnz)
    (by rw [hword]; exact hno)]
  rfl

theorem decodeReturn_bool_short (out : ByteArray) (h : out.size < 32) :
    ABI.decodeReturnValue? abiBool out = none := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), ite_eq_right (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_none_short (start := 0)
    (by rw [List.drop_zero, List.length_take, htlen]; omega)]
  rfl

/-! ## Vyper's multiplication check: `iszero(or(eq(div(mul(x, y), y), x), iszero(y)))` -/

theorem mulCheck_ok (x y : U256) (hfit : x.toNat * y.toNat < 2 ^ 256) :
    isZero (bitwiseOr (equal (div (x * y) y) x) (isZero y)) = 0 := by
  by_cases hy : y = 0
  · subst hy
    rw [show isZero (0 : U256) = 1 from by decide]
    exact isZero_eq_zero_of_ne (u256_lor_ne_zero_right (by decide))
  · rw [u256_mul_div_right_eq_of_noOverflow x y hy hfit, uInt256_eq_self]
    exact isZero_eq_zero_of_ne (u256_lor_one_ne_zero _)

theorem mulCheck_overflow (x y : U256) (hover : 2 ^ 256 ≤ x.toNat * y.toNat) :
    isZero (bitwiseOr (equal (div (x * y) y) x) (isZero y)) ≠ 0 := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hover
  have hne := u256_mul_div_right_overflow_ne x y hover
  rw [uInt256_eq_zero_of_ne (fun h => hne (uInt256_eq_one_eq h)), isZero_eq_zero_of_ne hy,
    u256_lor_zero]
  decide

/-! ## Vyper's `returndatasize` check: `gt(b + 32, b + min(returndatasize, 32))` -/

/-- `min(n, 32)` as Vyper computes it: `xor(mul(lt(32, n), xor(n, 32)), n)`. -/
theorem vyperMin32 (n : Nat) (hn : n < 2 ^ 256) :
    bitwiseXor (lessThan 32 (BitVec.ofNat 256 n) * bitwiseXor (BitVec.ofNat 256 n) 32)
      (BitVec.ofNat 256 n) = BitVec.ofNat 256 (min n 32) := by
  by_cases h : 32 < n
  · rw [ult_one (by rw [show (32 : U256).toNat = 32 from rfl, ulit_toNat' n hn]; exact h),
      u256_one_mul, u256_xor_xor_cancel, Nat.min_eq_right (by omega)]
    rfl
  · rw [ult_zero (by rw [show (32 : U256).toNat = 32 from rfl, ulit_toNat' n hn]; omega),
      u256_mul_zero_left, u256_zero_xor, Nat.min_eq_left (by omega)]

theorem rdsCheck_short (b c n : Nat) (hc : c = b + 32) (hb : b + 32 < 2 ^ 256) (hn : n < 32) :
    greaterThan (BitVec.ofNat 256 c) (BitVec.ofNat 256 b +
      bitwiseXor (lessThan 32 (BitVec.ofNat 256 n) * bitwiseXor (BitVec.ofNat 256 n) 32)
        (BitVec.ofNat 256 n)) ≠ 0 := by
  subst hc
  rw [vyperMin32 n (by omega), Nat.min_eq_left (by omega),
    ugt_one (by
      rw [BitVec.toNat_add, ulit_toNat' b (by omega), ulit_toNat' n (by omega),
        Nat.mod_eq_of_lt (by omega), ulit_toNat' (b + 32) hb]
      omega)]
  decide

theorem rdsCheck_ok (b c n : Nat) (hc : c = b + 32) (hb : b + 32 < 2 ^ 256) (hn : 32 ≤ n)
    (hn' : n < 2 ^ 256) :
    greaterThan (BitVec.ofNat 256 c) (BitVec.ofNat 256 b +
      bitwiseXor (lessThan 32 (BitVec.ofNat 256 n) * bitwiseXor (BitVec.ofNat 256 n) 32)
        (BitVec.ofNat 256 n)) = 0 := by
  subst hc
  rw [vyperMin32 n hn', Nat.min_eq_right hn]
  exact ugt_zero (by
    rw [BitVec.toNat_add, ulit_toNat' b (by omega), ulit_toNat' 32 (by decide),
      Nat.mod_eq_of_lt (by omega), ulit_toNat' (b + 32) hb])

end Reasoning.VyperCalls
