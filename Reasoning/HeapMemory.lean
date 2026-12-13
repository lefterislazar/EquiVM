import Reasoning.Solc
import Reasoning.MemCascade

/-!
# Heap memory invariants

Free-memory cursors, allocated-prefix preservation, and memory growth for symbolic Solidity
memory operations, over EthLib's memory.

EthLib's memory is a `ByteArray` that every instruction grows in whole words before it touches it
(`grow mem ranges`), so its size is always a multiple of 32 and *is* the active size: there is no
separate active-word counter, and the price of growth is charged by the `RD` steppers
(`growCost`).  Memory shapes are built with `writeWord` (MSTORE) and `writeBytes` (a copy into
memory: CALLDATACOPY, CODECOPY, RETURNDATACOPY), and described by the ranges they hold
(`Logic.Holds mem start bytes`).

* `MemoryPrefix before after limit`: every range of `before` in `[96, limit)` that `before` holds,
  `after` holds too, and memory did not shrink.
* `HeapMemory mem ptr`: memory is whole words, holds the free pointer `ptr` at `0x40`, and `ptr`
  is past solc's reserved area (`0x80`).
-/

open ABI EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic Reasoning.Reach

namespace Reasoning.Theory

set_option autoImplicit false

/-! ## Rounding and growth -/

/-- `ceil32` in closed form, for `omega`. -/
theorem ceil32_eq_div (v : Nat) : ceil32 v = (v + 31) / 32 * 32 := by
  unfold ceil32 WORD_BYTES; split <;> omega

/-- Ranges inside memory grow nothing. -/
theorem grow_of_forall_le {mem : ByteArray} {ranges : List (U256 × U256)}
    (h : ∀ p ∈ ranges, p.1.toNat + p.2.toNat ≤ mem.size) : grow mem ranges = mem := by
  have he := extendMemory_eq_zero mem.size ranges fun p hp =>
    .inr (ceil32_le (ceil32_mod _) (Nat.le_trans (h p hp) (le_ceil32 _)))
  simp [grow, he, memoryExtend_zero]

theorem le_size_grow_self (mem : ByteArray) (ranges : List (U256 × U256)) :
    mem.size ≤ (grow mem ranges).size := by
  unfold grow; rw [size_memoryExtend]; omega

/-- After growing for several ranges, each range that is not empty is inside memory. -/
theorem le_size_grow_mem {mem : ByteArray} (hmod : mem.size % 32 = 0)
    {ranges : List (U256 × U256)} {r : U256 × U256} (hr : r ∈ ranges) (hz : r.2 ≠ 0) :
    r.1.toNat + r.2.toNat ≤ (grow mem ranges).size := by
  have := le_add_expandBy_of_mod hmod ranges r hr hz
  unfold grow; rw [size_memoryExtend]; exact this

/-! ## Words read out of byte arrays -/

/-- MLOAD of the 32 bytes read from `o` is the word at `o`. -/
theorem loadWord_memoryReadBytes {b : ByteArray} {o : Nat} (h : o + 32 ≤ b.size) :
    loadWord (memoryReadBytes b o 32) 0 32 = loadWord b o 32 := by
  rw [memoryReadBytes_eq_bufferRead b h]
  unfold loadWord
  rw [bufferRead_of_le (by rw [bufferRead_length]), List.drop_zero,
    List.take_of_length_le (by rw [bufferRead_length])]

/-- The bytes of the word at `o` are the 32 bytes from `o`. -/
theorem wordBytes_loadWord_at {b : ByteArray} {o : Nat} (h : o + 32 ≤ b.size) :
    wordBytes (loadWord b o 32) = memoryReadBytes b o 32 := by
  rw [← loadWord_memoryReadBytes h, wordBytes_loadWord (by rw [size_memoryReadBytes h]),
    memoryReadBytes_of_size (size_memoryReadBytes h)]

/-- A read inside a read is a read of the original bytes. -/
theorem memoryReadBytes_memoryReadBytes {b : ByteArray} {o k a n : Nat} (hk : o + k ≤ b.size)
    (hn : a + n ≤ k) : memoryReadBytes (memoryReadBytes b o k) a n = memoryReadBytes b (o + a) n := by
  rw [memoryReadBytes_eq_bufferRead b hk, memoryReadBytes_bufferRead b hn,
    ← memoryReadBytes_eq_bufferRead b (by omega)]

/-- A range that holds bytes holds the word at each place inside them. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.wordAt {mem bytes : ByteArray} {s : Nat}
    (h : Holds mem s bytes) {off : Nat} (hoff : off + 32 ≤ bytes.size) :
    Holds mem (s + off) (wordBytes (loadWord bytes off 32)) := by
  rw [wordBytes_loadWord_at hoff]; exact h.read hoff

/-! ## Copies into memory -/

/-- The memory after a copy of `bytes` to `a` that grows memory for `n` bytes, as CALLDATACOPY,
    CODECOPY and RETURNDATACOPY of size `n` make it: the growth, then the write. -/
def writeBytes (mem : ByteArray) (a n : U256) (bytes : ByteArray) : ByteArray :=
  memoryWrite (grow mem [(a, n)]) a.toNat bytes

theorem size_writeBytes_eq_grow {mem bytes : ByteArray} (hmod : mem.size % 32 = 0) {a n : U256}
    (hsize : bytes.size ≤ n.toNat) :
    (writeBytes mem a n bytes).size = (grow mem [(a, n)]).size := by
  unfold writeBytes
  refine size_memoryWrite_of_fit fun hz => ?_
  have hn : n ≠ 0 := fun h => by rw [h] at hsize; exact hz (Nat.le_zero.mp hsize)
  have := le_size_grow (a := a) hmod hn
  omega

theorem size_writeBytes {mem bytes : ByteArray} (hmod : mem.size % 32 = 0) {a n : U256}
    (hn : n ≠ 0) (hsize : bytes.size ≤ n.toNat) :
    (writeBytes mem a n bytes).size = max mem.size (ceil32 (a.toNat + n.toNat)) := by
  rw [size_writeBytes_eq_grow hmod hsize, size_grow hmod hn]

theorem size_writeBytes_mod {mem bytes : ByteArray} (hmod : mem.size % 32 = 0) {a n : U256}
    (hsize : bytes.size ≤ n.toNat) : (writeBytes mem a n bytes).size % 32 = 0 := by
  rw [size_writeBytes_eq_grow hmod hsize]; exact size_grow_mod hmod _

theorem le_size_writeBytes {mem bytes : ByteArray} (hmod : mem.size % 32 = 0) {a n : U256}
    (hsize : bytes.size ≤ n.toNat) : mem.size ≤ (writeBytes mem a n bytes).size := by
  rw [size_writeBytes_eq_grow hmod hsize]; exact le_size_grow_self _ _

/-- A copy that is not empty holds the copied bytes. -/
theorem holds_writeBytes {mem bytes : ByteArray} (hmod : mem.size % 32 = 0) {a n : U256}
    (hn : n ≠ 0) (hsize : bytes.size = n.toNat) : Holds (writeBytes mem a n bytes) a.toNat bytes :=
  holds_memoryWrite (by rw [hsize]; exact le_size_grow hmod hn)

/-- A copy keeps a range it does not overlap. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.writeBytes {mem b : ByteArray} {s : Nat}
    (h : Holds mem s b) (hmod : mem.size % 32 = 0) {a n : U256} {bytes : ByteArray}
    (hsize : bytes.size ≤ n.toNat) (hd : s + b.size ≤ a.toNat ∨ a.toNat + bytes.size ≤ s) :
    Holds (Reasoning.Theory.writeBytes mem a n bytes) s b := by
  by_cases hz : bytes.size = 0
  · have he : Reasoning.Theory.writeBytes mem a n bytes = grow mem [(a, n)] := by
      simp [Reasoning.Theory.writeBytes, memoryWrite, hz]
    rw [he]; exact h.grow _
  · have hn : n ≠ 0 := fun h0 => by rw [h0] at hsize; exact hz (Nat.le_zero.mp hsize)
    have := le_size_grow (a := a) hmod hn
    exact (h.grow _).memoryWrite_of_disjoint (by omega) hd

/-- MSTOREs keep a range that none of them overlaps. -/
theorem _root_.EthLib.Execution.Evm.Logic.Holds.writeCascade {mem b : ByteArray} {s : Nat}
    (h : Holds mem s b) (hmod : mem.size % 32 = 0) {writes : List (U256 × U256)}
    (hd : ∀ p ∈ writes, s + b.size ≤ p.1.toNat ∨ p.1.toNat + 32 ≤ s) :
    Holds (Reasoning.Theory.writeCascade mem writes) s b := by
  induction writes generalizing mem with
  | nil => exact h
  | cons p rest ih =>
    rcases p with ⟨off, word⟩
    rw [writeCascade_cons]
    exact ih (h.writeWord hmod word (hd _ List.mem_cons_self)) (size_writeWord_mod hmod off word)
      fun q hq => hd q (List.mem_cons_of_mem _ hq)

/-! ## Allocated-prefix preservation -/

/-- Every range in `[96, limit)` that `before` holds, `after` holds too; memory did not shrink. -/
structure MemoryPrefix (before after : ByteArray) (limit : Nat) : Prop where
  size : before.size ≤ after.size
  holds : ∀ {start : Nat} {bytes : ByteArray}, 96 ≤ start → start + bytes.size ≤ limit →
    Holds before start bytes → Holds after start bytes

theorem MemoryPrefix.refl (mem : ByteArray) (limit : Nat) : MemoryPrefix mem mem limit :=
  ⟨le_refl _, fun _ _ h => h⟩

theorem MemoryPrefix.trans {a b c : ByteArray} {limit : Nat}
    (hab : MemoryPrefix a b limit) (hbc : MemoryPrefix b c limit) :
    MemoryPrefix a c limit :=
  ⟨le_trans hab.size hbc.size, fun hlo hhi h => hbc.holds hlo hhi (hab.holds hlo hhi h)⟩

theorem MemoryPrefix.mono {a b : ByteArray} {lo hi : Nat}
    (h : MemoryPrefix a b hi) (hle : lo ≤ hi) : MemoryPrefix a b lo :=
  ⟨h.size, fun hlo hhi hh => h.holds hlo (le_trans hhi hle) hh⟩

/-- MSTORE past the limit, or into the scratch words below 96, keeps the prefix. -/
theorem memoryPrefix_writeWord {mem : ByteArray} (hmod : mem.size % 32 = 0) (off : U256)
    (limit : Nat) (word : U256) (hdisj : limit ≤ off.toNat ∨ off.toNat + 32 ≤ 96) :
    MemoryPrefix mem (writeWord mem off word) limit :=
  ⟨le_size_writeWord hmod off word, fun hlo hhi h =>
    h.writeWord hmod word (hdisj.elim (fun hb => .inl (by omega)) (fun ha => .inr (by omega)))⟩

/-- A copy past the limit, or into the scratch words below 96, keeps the prefix. -/
theorem memoryPrefix_writeBytes {mem : ByteArray} (hmod : mem.size % 32 = 0) (a n : U256)
    (bytes : ByteArray) (limit : Nat) (hsize : bytes.size ≤ n.toNat)
    (hdisj : limit ≤ a.toNat ∨ a.toNat + bytes.size ≤ 96) :
    MemoryPrefix mem (writeBytes mem a n bytes) limit :=
  ⟨le_size_writeBytes hmod hsize, fun hlo hhi h =>
    h.writeBytes hmod hsize (hdisj.elim (fun hb => .inl (by omega)) (fun ha => .inr (by omega)))⟩

/-- A cascade of MSTOREs, each past the limit or into the scratch words, keeps the prefix. -/
theorem memoryPrefix_writeCascade {mem : ByteArray} (hmod : mem.size % 32 = 0)
    (writes : List (U256 × U256)) (limit : Nat)
    (hdisj : ∀ w ∈ writes, limit ≤ w.1.toNat ∨ w.1.toNat + 32 ≤ 96) :
    MemoryPrefix mem (writeCascade mem writes) limit := by
  induction writes generalizing mem with
  | nil => exact .refl _ _
  | cons w ws ih =>
    rcases w with ⟨off, word⟩
    rw [writeCascade_cons]
    exact (memoryPrefix_writeWord hmod off limit word (hdisj _ List.mem_cons_self)).trans
      (ih (size_writeWord_mod hmod off word) fun w hw => hdisj w (List.mem_cons_of_mem _ hw))

/-! ## The heap invariant -/

/-- solc's heap: memory is whole words, holds the free pointer `ptr` at `0x40`, and `ptr` is past
    the reserved area below `0x80`. -/
structure HeapMemory (mem : ByteArray) (ptr : U256) : Prop where
  mod : mem.size % 32 = 0
  free : Holds mem 64 (wordBytes ptr)
  lower : 128 ≤ ptr.toNat

theorem HeapMemory.size {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) :
    96 ≤ mem.size := by
  have := h.free.1; rw [size_wordBytes] at this; omega

/-- `MLOAD 0x40` grows nothing. -/
theorem HeapMemory.grow64 {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) :
    grow mem [(64, 32)] = mem :=
  Holds.grow_word (a := 64) h.free

/-- `MLOAD 0x40` pushes the free pointer. -/
theorem HeapMemory.load64 {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) :
    loadWord (memoryReadBytes (grow mem [(64, 32)]) (64 : U256).toNat 32) 0 32 = ptr :=
  Holds.mload (a := 64) h.free

/-- MSTORE at or past the free pointer keeps the heap. -/
theorem HeapMemory.writeAbove {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr)
    (off word : U256) (hlo : ptr.toNat ≤ off.toNat) :
    HeapMemory (writeWord mem off word) ptr :=
  ⟨size_writeWord_mod h.mod off word,
    h.free.writeWord h.mod word (.inl (by rw [size_wordBytes]; have := h.lower; omega)), h.lower⟩

/-- MSTORE of a new free pointer at `0x40`. -/
theorem HeapMemory.setFree {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) (next : U256)
    (hlo : 128 ≤ next.toNat) : HeapMemory (writeWord mem 64 next) next :=
  ⟨size_writeWord_mod h.mod _ _, holds_writeWord h.mod 64 next, hlo⟩

theorem freshHeapMemory : HeapMemory solcFreePtrMem 128 :=
  ⟨solcFreePtrMem_mod, solcFreePtrMem_holds64, by decide⟩

/-! ## Allocation of a `bytes` object -/

def bytesAllocSize (size : Nat) : U256 :=
  bitwiseAnd (bitwiseNot 31) (BitVec.ofNat 256 size + 63)

def bytesAllocPtr (ptr : U256) (size : Nat) : U256 := ptr + bytesAllocSize size

theorem bytesAllocSize_toNat {size : Nat} (hb : size + 63 < 2 ^ 256) :
    (bytesAllocSize size).toNat = (size + 63) / 32 * 32 := by
  have h1 : (BitVec.ofNat 256 size + 63 : U256).toNat = size + 63 := by
    rw [BitVec.toNat_add, ulit_toNat' size (by omega), show (63 : U256).toNat = 63 from rfl]
    exact Nat.mod_eq_of_lt hb
  unfold bytesAllocSize
  rw [uland_toNat, lnot31_toNat, h1, Nat.and_comm, nat_land_mask _ hb]
  omega

theorem bytesAllocPtr_toNat {ptr : U256} {size : Nat} (hb : ptr.toNat + size + 63 < 2 ^ 256) :
    (bytesAllocPtr ptr size).toNat = ptr.toNat + (size + 63) / 32 * 32 := by
  have hs := bytesAllocSize_toNat (size := size) (by omega)
  unfold bytesAllocPtr
  rw [BitVec.toNat_add, hs]
  exact Nat.mod_eq_of_lt (by omega)

/-- solc allocates a `bytes` of `out`: the new free pointer at `0x40`, the length at `ptr`, the
    bytes from `ptr + 32` (copied in, as RETURNDATACOPY does). -/
def bytesAllocMem (mem out : ByteArray) (ptr : U256) : ByteArray :=
  writeBytes (writeWord (writeWord mem 64 (bytesAllocPtr ptr out.size)) ptr
      (BitVec.ofNat 256 out.size))
    (ptr + 32) (BitVec.ofNat 256 out.size) out

theorem bytesAlloc_heap {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) (out : ByteArray)
    (hb : ptr.toNat + out.size + 63 < 2 ^ 256) :
    HeapMemory (bytesAllocMem mem out ptr) (bytesAllocPtr ptr out.size) := by
  have hm1 := size_writeWord_mod h.mod 64 (bytesAllocPtr ptr out.size)
  have hm2 := size_writeWord_mod hm1 ptr (BitVec.ofNat 256 out.size)
  have hn : out.size ≤ (BitVec.ofNat 256 out.size).toNat := by rw [ulit_toNat' _ (by omega)]
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  have hp := bytesAllocPtr_toNat hb
  have hlo := h.lower
  refine ⟨size_writeBytes_mod hm2 hn, ?_, by omega⟩
  exact (((holds_writeWord h.mod 64 _).writeWord hm1 _
    (.inl (by rw [size_wordBytes]; simp; omega))).writeBytes hm2 hn
    (.inl (by rw [size_wordBytes, h32]; simp; omega)))

theorem bytesAlloc_prefix {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) (out : ByteArray)
    (hb : ptr.toNat + out.size + 32 < 2 ^ 256) :
    MemoryPrefix mem (bytesAllocMem mem out ptr) ptr.toNat := by
  have hm1 := size_writeWord_mod h.mod 64 (bytesAllocPtr ptr out.size)
  have hm2 := size_writeWord_mod hm1 ptr (BitVec.ofNat 256 out.size)
  have hn : out.size ≤ (BitVec.ofNat 256 out.size).toNat := by rw [ulit_toNat' _ (by omega)]
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  exact (memoryPrefix_writeWord h.mod 64 ptr.toNat _ (.inr (by decide))).trans
    ((memoryPrefix_writeWord hm1 ptr ptr.toNat _ (.inl le_rfl)).trans
      (memoryPrefix_writeBytes hm2 (ptr + 32) _ out ptr.toNat hn (.inl (by omega))))

/-! ## Reserving return data -/

def returnReserveSize (size : Nat) : U256 :=
  bitwiseAnd (bitwiseNot 31) (BitVec.ofNat 256 size + 31)

def returnReservePtr (ptr : U256) (size : Nat) : U256 := ptr + returnReserveSize size

def returnReserveMem (mem : ByteArray) (ptr : U256) (size : Nat) : ByteArray :=
  writeWord mem 64 (returnReservePtr ptr size)

theorem returnReserveSize_toNat {size : Nat} (hb : size + 31 < 2 ^ 256) :
    (returnReserveSize size).toNat = (size + 31) / 32 * 32 := by
  have h1 : (BitVec.ofNat 256 size + 31 : U256).toNat = size + 31 := by
    rw [BitVec.toNat_add, ulit_toNat' size (by omega), show (31 : U256).toNat = 31 from rfl]
    exact Nat.mod_eq_of_lt hb
  unfold returnReserveSize
  rw [uland_toNat, lnot31_toNat, h1, Nat.and_comm, nat_land_mask _ hb]
  omega

theorem returnReservePtr_toNat {ptr : U256} {size : Nat} (hb : ptr.toNat + size + 31 < 2 ^ 256) :
    (returnReservePtr ptr size).toNat = ptr.toNat + (size + 31) / 32 * 32 := by
  have hs := returnReserveSize_toNat (size := size) (by omega)
  unfold returnReservePtr
  rw [BitVec.toNat_add, hs]
  exact Nat.mod_eq_of_lt (by omega)

theorem returnReserveMem_size {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) (size : Nat) :
    (returnReserveMem mem ptr size).size = mem.size := by
  rw [returnReserveMem, size_writeWord h.mod, show ceil32 ((64 : U256).toNat + 32) = 96 from rfl]
  have := h.size
  omega

theorem returnReserve_heap {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) (size : Nat)
    (hb : ptr.toNat + size + 31 < 2 ^ 256) :
    HeapMemory (returnReserveMem mem ptr size) (returnReservePtr ptr size) :=
  h.setFree _ (by rw [returnReservePtr_toNat hb]; have := h.lower; omega)

theorem returnReserve_prefix {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr) (size : Nat) :
    MemoryPrefix mem (returnReserveMem mem ptr size) ptr.toNat :=
  memoryPrefix_writeWord h.mod 64 ptr.toNat _ (.inr (by decide))

/-- Reserving keeps what memory holds at the old free pointer. -/
theorem returnReserve_holds {mem bytes : ByteArray} {ptr : U256} (h : HeapMemory mem ptr)
    (size : Nat) (hb : Holds mem ptr.toNat bytes) :
    Holds (returnReserveMem mem ptr size) ptr.toNat bytes :=
  hb.writeWord h.mod _ (.inr (by have := h.lower; simp; omega))

/-- MLOAD at the old free pointer after reserving. -/
theorem returnReserve_load {mem : ByteArray} {ptr word : U256} (h : HeapMemory mem ptr)
    (size : Nat) (hw : Holds mem ptr.toNat (wordBytes word)) :
    loadWord (memoryReadBytes (grow (returnReserveMem mem ptr size) [(ptr, 32)]) ptr.toNat 32) 0 32
      = word :=
  (returnReserve_holds h size hw).mload

theorem bytesAllocSize_eq_returnReserveSize {size : Nat} (hb : size + 63 < 2 ^ 256) :
    bytesAllocSize size = returnReserveSize (size + 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bytesAllocSize_toNat hb, returnReserveSize_toNat (by omega)]

/-! ## A call's output word -/

/-- The memory after a call with input `[i, i + isz)` and output `[o, o + osz)` that returned
    `out`: the growth for both ranges, then the first `osz` bytes of `out` at `o`.  This is the
    memory `RD.callKind` gives. -/
def callOutputMem (mem out : ByteArray) (i isz o osz : U256) : ByteArray :=
  memoryWrite (grow mem [(i, isz), (o, osz)]) o.toNat (out.extract 0 (min osz.toNat out.size))

section CallOutput

variable {mem out : ByteArray} {i isz o : U256}

theorem le_size_grow_callOutput32 (hmod : mem.size % 32 = 0) :
    o.toNat + 32 ≤ (grow mem [(i, isz), (o, 32)]).size :=
  le_size_grow_mem (r := (o, 32)) hmod (by simp) (show (32 : U256) ≠ 0 by decide)

theorem callOutput32_fit (hmod : mem.size % 32 = 0) :
    o.toNat + (out.extract 0 (min (32 : U256).toNat out.size)).size ≤
      (grow mem [(i, isz), (o, 32)]).size := by
  have := le_size_grow_callOutput32 (i := i) (isz := isz) (o := o) hmod
  simp only [ByteArray.size_extract]
  have h32 : (32 : U256).toNat = 32 := rfl
  omega

theorem callOutput32_mod (hmod : mem.size % 32 = 0) :
    (callOutputMem mem out i isz o 32).size % 32 = 0 := by
  unfold callOutputMem
  rw [size_memoryWrite (callOutput32_fit hmod)]
  exact size_grow_mod hmod _

/-- Input and output inside memory: the size does not change. -/
theorem callOutput32_size (hmod : mem.size % 32 = 0) (hi : i.toNat + isz.toNat ≤ mem.size)
    (ho : o.toNat + 32 ≤ mem.size) : (callOutputMem mem out i isz o 32).size = mem.size := by
  unfold callOutputMem
  rw [size_memoryWrite (callOutput32_fit hmod), grow_of_forall_le]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hi
  · exact ho

/-- The call keeps a range below its output. -/
theorem callOutput32_holds_below (hmod : mem.size % 32 = 0) {s : Nat} {bytes : ByteArray}
    (hb : Holds mem s bytes) (hd : s + bytes.size ≤ o.toNat) :
    Holds (callOutputMem mem out i isz o 32) s bytes :=
  (hb.grow _).memoryWrite_of_disjoint (callOutput32_fit hmod) (.inl hd)

theorem callOutput32_prefix (hmod : mem.size % 32 = 0) :
    MemoryPrefix mem (callOutputMem mem out i isz o 32) o.toNat := by
  refine ⟨?_, fun _ hhi hb => callOutput32_holds_below hmod hb hhi⟩
  unfold callOutputMem
  rw [size_memoryWrite (callOutput32_fit hmod)]
  exact le_size_grow_self _ _

theorem callOutput32_heap {ptr : U256} (h : HeapMemory mem ptr) (hlo : ptr.toNat ≤ o.toNat) :
    HeapMemory (callOutputMem mem out i isz o 32) ptr :=
  ⟨callOutput32_mod h.mod,
    callOutput32_holds_below h.mod h.free (by rw [size_wordBytes]; have := h.lower; omega),
    h.lower⟩

/-- A call that returned at least a word leaves the first word of its output at `o`. -/
theorem callOutput32_holds_word (hmod : mem.size % 32 = 0) (hs : 32 ≤ out.size) :
    Holds (callOutputMem mem out i isz o 32) o.toNat (wordBytes (calldataWord out 0)) := by
  have hmin : min (32 : U256).toNat out.size = 0 + 32 := by
    have : (32 : U256).toNat = 32 := rfl
    omega
  have hv : out.extract 0 (min (32 : U256).toNat out.size) = wordBytes (calldataWord out 0) := by
    rw [hmin, calldataWord, wordBytes_loadWord hs, memoryReadBytes, ite_eq_right (by decide)]
  unfold callOutputMem
  rw [← hv]
  exact holds_memoryWrite (callOutput32_fit hmod)

end CallOutput

/-! ## Two words at the free pointer -/

/-- MSTORE of `word0` at `ptr`. -/
def pairDynamicMem0 (mem : ByteArray) (ptr word0 : U256) : ByteArray := writeWord mem ptr word0

/-- MSTORE of `word0` at `ptr`, then of `word1` at `ptr + 32`. -/
def pairDynamicMem (mem : ByteArray) (ptr word0 word1 : U256) : ByteArray :=
  writeWord (pairDynamicMem0 mem ptr word0) (ptr + 32) word1

section PairDynamic

variable {mem : ByteArray} (hmod : mem.size % 32 = 0)
include hmod

omit hmod in
theorem pairDynamicMem_eq_cascade (ptr word0 word1 : U256) :
    pairDynamicMem mem ptr word0 word1 = writeCascade mem [(ptr, word0), (ptr + 32, word1)] := rfl

theorem pairDynamicMem0_mod (ptr word0 : U256) : (pairDynamicMem0 mem ptr word0).size % 32 = 0 :=
  size_writeWord_mod hmod _ _

theorem pairDynamicMem_mod (ptr word0 word1 : U256) :
    (pairDynamicMem mem ptr word0 word1).size % 32 = 0 :=
  size_writeWord_mod (pairDynamicMem0_mod hmod ptr word0) _ _

theorem pairDynamicMem_sizes (ptr word0 word1 : U256) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    (pairDynamicMem0 mem ptr word0).size = max mem.size (ceil32 (ptr.toNat + 32)) ∧
    (pairDynamicMem mem ptr word0 word1).size = max mem.size (ceil32 (ptr.toNat + 64)) := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 hfit
  have hs0 : (pairDynamicMem0 mem ptr word0).size = max mem.size (ceil32 (ptr.toNat + 32)) :=
    size_writeWord hmod ptr word0
  refine ⟨hs0, ?_⟩
  rw [pairDynamicMem, size_writeWord (pairDynamicMem0_mod hmod ptr word0), hs0, h32]
  simp only [ceil32_eq_div]
  omega

/-- The two words keep the bytes below `ptr`. -/
theorem pairDynamicMem_read_below (ptr word0 word1 : U256) {s k : Nat} (hin : s + k ≤ mem.size)
    (hlo : s + k ≤ ptr.toNat) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    memoryReadBytes (pairDynamicMem mem ptr word0 word1) s k = memoryReadBytes mem s k := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 hfit
  rw [pairDynamicMem_eq_cascade]
  refine writeCascade_read_preserved hmod _ hin ?_
  simp only [WindowDisjointFromWrites]
  exact ⟨.inl hlo, .inl (by rw [h32]; omega), trivial⟩

theorem pairDynamicMem_holds_below (ptr word0 word1 : U256) {s : Nat} {bytes : ByteArray}
    (hb : Holds mem s bytes) (hlo : s + bytes.size ≤ ptr.toNat) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    Holds (pairDynamicMem mem ptr word0 word1) s bytes := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 hfit
  exact (hb.writeWord hmod word0 (.inl hlo)).writeWord (pairDynamicMem0_mod hmod ptr word0) word1
    (.inl (by rw [h32]; omega))

/-- The two words, from `ptr`: what a `LOG` or `RETURN` of 64 bytes at `ptr` reads. -/
theorem pairDynamicMem_holds_ptr (ptr word0 word1 : U256) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    Holds (pairDynamicMem mem ptr word0 word1) ptr.toNat (wordBytes word0 ++ wordBytes word1) := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 hfit
  have hm0 := pairDynamicMem0_mod hmod ptr word0
  refine ((holds_writeWord hmod ptr word0).writeWord hm0 word1
    (.inl (by rw [size_wordBytes, h32]))).append ?_
  rw [size_wordBytes, ← h32]
  exact holds_writeWord hm0 (ptr + 32) word1

theorem pairDynamicMem_read_ptr (ptr word0 word1 : U256) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    memoryReadBytes (pairDynamicMem mem ptr word0 word1) ptr.toNat 64 =
      wordBytes word0 ++ wordBytes word1 := by
  have := (pairDynamicMem_holds_ptr hmod ptr word0 word1 hfit).2
  simpa [ByteArray.size_append, size_wordBytes] using this

theorem pairDynamicMem_prefix (ptr word0 word1 : U256) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    MemoryPrefix mem (pairDynamicMem mem ptr word0 word1) ptr.toNat := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 hfit
  exact (memoryPrefix_writeWord hmod ptr _ word0 (.inl le_rfl)).trans
    (memoryPrefix_writeWord (pairDynamicMem0_mod hmod ptr word0) (ptr + 32) _ word1
      (.inl (by rw [h32]; omega)))

/-- The free pointer word at `0x40` survives the two words written at `ptr ≥ 96`. -/
theorem pairDynamicMem_holds64 (ptr word0 word1 : U256) {free : U256}
    (hfp : Holds mem 64 (wordBytes free)) (hlo : 96 ≤ ptr.toNat) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    Holds (pairDynamicMem mem ptr word0 word1) 64 (wordBytes free) :=
  pairDynamicMem_holds_below hmod ptr word0 word1 hfp (by rw [size_wordBytes]; omega) hfit

/-- `MLOAD 0x40` after the two words grows nothing and pushes the free pointer. -/
theorem pairDynamicMem_mload64 (ptr word0 word1 : U256) {free : U256}
    (hfp : Holds mem 64 (wordBytes free)) (hlo : 96 ≤ ptr.toNat) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    grow (pairDynamicMem mem ptr word0 word1) [(64, 32)] = pairDynamicMem mem ptr word0 word1 ∧
    loadWord (memoryReadBytes (grow (pairDynamicMem mem ptr word0 word1) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = free :=
  have h := pairDynamicMem_holds64 hmod ptr word0 word1 hfp hlo hfit
  ⟨Holds.grow_word (a := 64) h, Holds.mload (a := 64) h⟩

end PairDynamic

/-- The two words at the free pointer keep the heap (an event's data, or a return pair). -/
theorem pairDynamicMem_heap {mem : ByteArray} {ptr : U256} (h : HeapMemory mem ptr)
    (word0 word1 : U256) (hfit : ptr.toNat + 32 < 2 ^ 256) :
    HeapMemory (pairDynamicMem mem ptr word0 word1) ptr := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 hfit
  exact (h.writeAbove ptr word0 le_rfl).writeAbove (ptr + 32) word1 (by rw [h32]; omega)

/-! ## Four words at the free pointer -/

def quadDynamicMem (mem : ByteArray) (ptr word0 word1 word2 word3 : U256) : ByteArray :=
  pairDynamicMem (pairDynamicMem mem ptr word0 word1) (ptr + 64) word2 word3

section QuadDynamic

variable {mem : ByteArray} (hmod : mem.size % 32 = 0)
include hmod

theorem quadDynamicMem_mod (ptr word0 word1 word2 word3 : U256) :
    (quadDynamicMem mem ptr word0 word1 word2 word3).size % 32 = 0 :=
  pairDynamicMem_mod (pairDynamicMem_mod hmod ptr word0 word1) _ _ _

theorem quadDynamicMem_size (ptr word0 word1 word2 word3 : U256)
    (hfit : ptr.toNat + 96 < 2 ^ 256) :
    (quadDynamicMem mem ptr word0 word1 word2 word3).size = max mem.size (ceil32 (ptr.toNat + 128)) := by
  have h64 : (ptr + 64).toNat = ptr.toNat + 64 := uadd_word_ofNat_toNat ptr 64 (by omega)
  have hs := (pairDynamicMem_sizes hmod ptr word0 word1 (by omega)).2
  rw [quadDynamicMem, (pairDynamicMem_sizes (pairDynamicMem_mod hmod ptr word0 word1) (ptr + 64)
    word2 word3 (by rw [h64]; omega)).2, h64, hs]
  simp only [ceil32_eq_div]
  omega

theorem quadDynamicMem_read_below (ptr word0 word1 word2 word3 : U256) {s k : Nat}
    (hin : s + k ≤ mem.size) (hlo : s + k ≤ ptr.toNat) (hfit : ptr.toNat + 96 < 2 ^ 256) :
    memoryReadBytes (quadDynamicMem mem ptr word0 word1 word2 word3) s k =
      memoryReadBytes mem s k := by
  have h64 : (ptr + 64).toNat = ptr.toNat + 64 := uadd_word_ofNat_toNat ptr 64 (by omega)
  have hs := (pairDynamicMem_sizes hmod ptr word0 word1 (by omega)).2
  unfold quadDynamicMem
  rw [pairDynamicMem_read_below (pairDynamicMem_mod hmod ptr word0 word1) (ptr + 64) word2 word3
    (by rw [hs]; omega) (by rw [h64]; omega) (by rw [h64]; omega)]
  exact pairDynamicMem_read_below hmod ptr word0 word1 hin hlo (by omega)

theorem quadDynamicMem_holds_below (ptr word0 word1 word2 word3 : U256) {s : Nat}
    {bytes : ByteArray} (hb : Holds mem s bytes) (hlo : s + bytes.size ≤ ptr.toNat)
    (hfit : ptr.toNat + 96 < 2 ^ 256) :
    Holds (quadDynamicMem mem ptr word0 word1 word2 word3) s bytes := by
  have h64 : (ptr + 64).toNat = ptr.toNat + 64 := uadd_word_ofNat_toNat ptr 64 (by omega)
  exact pairDynamicMem_holds_below (pairDynamicMem_mod hmod ptr word0 word1) (ptr + 64) word2 word3
    (pairDynamicMem_holds_below hmod ptr word0 word1 hb hlo (by omega)) (by rw [h64]; omega)
    (by rw [h64]; omega)

/-- The four words, from `ptr`. -/
theorem quadDynamicMem_holds_ptr (ptr word0 word1 word2 word3 : U256)
    (hfit : ptr.toNat + 96 < 2 ^ 256) :
    Holds (quadDynamicMem mem ptr word0 word1 word2 word3) ptr.toNat
      ((wordBytes word0 ++ wordBytes word1) ++ (wordBytes word2 ++ wordBytes word3)) := by
  have h64 : (ptr + 64).toNat = ptr.toNat + 64 := uadd_word_ofNat_toNat ptr 64 (by omega)
  have hm := pairDynamicMem_mod hmod ptr word0 word1
  refine (pairDynamicMem_holds_below hm (ptr + 64) word2 word3
    (pairDynamicMem_holds_ptr hmod ptr word0 word1 (by omega))
    (by rw [ByteArray.size_append, size_wordBytes, size_wordBytes, h64])
    (by rw [h64]; omega)).append ?_
  rw [ByteArray.size_append, size_wordBytes, size_wordBytes, ← h64]
  exact pairDynamicMem_holds_ptr hm (ptr + 64) word2 word3 (by rw [h64]; omega)

theorem quadDynamicMem_mload64 (ptr word0 word1 word2 word3 : U256) {free : U256}
    (hfp : Holds mem 64 (wordBytes free)) (hlo : 96 ≤ ptr.toNat) (hfit : ptr.toNat + 96 < 2 ^ 256) :
    grow (quadDynamicMem mem ptr word0 word1 word2 word3) [(64, 32)] =
      quadDynamicMem mem ptr word0 word1 word2 word3 ∧
    loadWord (memoryReadBytes (grow (quadDynamicMem mem ptr word0 word1 word2 word3) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = free :=
  have h := quadDynamicMem_holds_below hmod ptr word0 word1 word2 word3 hfp
    (by rw [size_wordBytes]; omega) hfit
  ⟨Holds.grow_word (a := 64) h, Holds.mload (a := 64) h⟩

end QuadDynamic

/-! ## A call's return data copied to the heap

solc copies return data of size `out.size` into a fresh `bytes`: the new free pointer (the
rounded-up size, plus the length word) at `0x40`, the length at `ptr`, then RETURNDATACOPY of the
whole return data to `ptr + 32`. -/

def solcReturnDataPtrMem (mem : ByteArray) (ptr : U256) (out : ByteArray) : ByteArray :=
  writeWord mem 64 (ptr + bitwiseAnd (BitVec.ofNat 256 out.size + 63) (bitwiseNot 31))

def solcReturnDataSizeMem (mem : ByteArray) (ptr : U256) (out : ByteArray) : ByteArray :=
  writeWord (solcReturnDataPtrMem mem ptr out) ptr (BitVec.ofNat 256 out.size)

def solcReturnDataMem (mem : ByteArray) (ptr : U256) (out : ByteArray) : ByteArray :=
  writeBytes (solcReturnDataSizeMem mem ptr out) (ptr + 32) (BitVec.ofNat 256 out.size) out

theorem solcReturnDataRounded_toNat (size : Nat) (hfit : size + 63 < 2 ^ 256) :
    (bitwiseAnd (BitVec.ofNat 256 size + 63) (bitwiseNot 31)).toNat = (size + 63) / 32 * 32 := by
  rw [u256_land_comm]; exact bytesAllocSize_toNat hfit

theorem solcReturnData_hsize (out : ByteArray) (hfit : out.size < 2 ^ 256) :
    out.size ≤ (BitVec.ofNat 256 out.size).toNat := by
  rw [ulit_toNat' _ hfit]

/-- A number that fits in a word and is not zero gives a word that is not zero. -/
theorem ofNat_ne_zero_of {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 256) : BitVec.ofNat 256 n ≠ 0 := by
  intro he
  have := congrArg BitVec.toNat he
  rw [ulit_toNat' _ h] at this
  exact h0 this

section ReturnData

variable {mem : ByteArray} (hmod : mem.size % 32 = 0) (ptr : U256) (out : ByteArray)
include hmod

theorem solcReturnDataPtrMem_mod : (solcReturnDataPtrMem mem ptr out).size % 32 = 0 :=
  size_writeWord_mod hmod _ _

theorem solcReturnDataSizeMem_mod : (solcReturnDataSizeMem mem ptr out).size % 32 = 0 :=
  size_writeWord_mod (solcReturnDataPtrMem_mod hmod ptr out) _ _

theorem solcReturnDataMem_mod (hfit : out.size < 2 ^ 256) :
    (solcReturnDataMem mem ptr out).size % 32 = 0 :=
  size_writeBytes_mod (solcReturnDataSizeMem_mod hmod ptr out)
    (solcReturnData_hsize out hfit)

theorem solcReturnDataPtrMem_size (hin : 96 ≤ mem.size) :
    (solcReturnDataPtrMem mem ptr out).size = mem.size := by
  rw [solcReturnDataPtrMem, size_writeWord hmod, show ceil32 ((64 : U256).toNat + 32) = 96 from rfl]
  omega

theorem solcReturnDataSizeMem_size (hin : 96 ≤ mem.size) (hptr : ptr.toNat + 32 ≤ mem.size) :
    (solcReturnDataSizeMem mem ptr out).size = mem.size := by
  rw [solcReturnDataSizeMem, size_writeWord (solcReturnDataPtrMem_mod hmod ptr out),
    solcReturnDataPtrMem_size hmod ptr out hin, ceil32_eq_div]
  omega

theorem solcReturnDataMem_size (hin : 96 ≤ mem.size) (hptr : ptr.toNat + 32 ≤ mem.size)
    (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) :
    (solcReturnDataMem mem ptr out).size = max mem.size (ceil32 (ptr.toNat + 32 + out.size)) := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  have hn : (BitVec.ofNat 256 out.size).toNat = out.size := ulit_toNat' _ (by omega)
  have hs := solcReturnDataSizeMem_size hmod ptr out hin hptr
  have hm := solcReturnDataSizeMem_mod hmod ptr out
  rw [solcReturnDataMem, size_writeBytes_eq_grow hm (by rw [hn])]
  by_cases hz : out.size = 0
  · have h0 : (BitVec.ofNat 256 out.size) = 0 := by rw [hz]; rfl
    rw [h0, grow_zero, hs, hz, ceil32_eq_div]
    omega
  · rw [size_grow hm (ofNat_ne_zero_of hz (by omega)), h32, hn, hs]

/-- The length word at `ptr`. -/
theorem solcReturnDataMem_holds_size (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) :
    Holds (solcReturnDataMem mem ptr out) ptr.toNat (wordBytes (BitVec.ofNat 256 out.size)) := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  exact (holds_writeWord (solcReturnDataPtrMem_mod hmod ptr out) ptr _).writeBytes
    (solcReturnDataSizeMem_mod hmod ptr out) (solcReturnData_hsize out (by omega))
    (.inl (by rw [size_wordBytes, h32]))

/-- The return data, from `ptr + 32`. -/
theorem solcReturnDataMem_holds_out (hptr : ptr.toNat + 32 ≤ mem.size)
    (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) :
    Holds (solcReturnDataMem mem ptr out) (ptr.toNat + 32) out := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  have hn : (BitVec.ofNat 256 out.size).toNat = out.size := ulit_toNat' _ (by omega)
  have hm := solcReturnDataSizeMem_mod hmod ptr out
  by_cases hz : out.size = 0
  · have h1 : mem.size ≤ (solcReturnDataPtrMem mem ptr out).size := le_size_writeWord hmod _ _
    have h2 : (solcReturnDataPtrMem mem ptr out).size ≤ (solcReturnDataSizeMem mem ptr out).size :=
      le_size_writeWord (solcReturnDataPtrMem_mod hmod ptr out) _ _
    have h3 : (solcReturnDataSizeMem mem ptr out).size ≤ (solcReturnDataMem mem ptr out).size :=
      le_size_writeBytes hm (by rw [hn])
    exact Holds.of_byteAtOrZero (by rw [hz]; omega) fun i hi => by omega
  · have := holds_writeBytes hm (a := ptr + 32) (ofNat_ne_zero_of hz (by omega))
      (by rw [hn])
    rwa [h32] at this

/-- MLOAD of the length word grows nothing and pushes the length. -/
theorem solcReturnDataMem_mload_size (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) :
    grow (solcReturnDataMem mem ptr out) [(ptr, 32)] = solcReturnDataMem mem ptr out ∧
    loadWord (memoryReadBytes (grow (solcReturnDataMem mem ptr out) [(ptr, 32)]) ptr.toNat 32) 0 32
      = BitVec.ofNat 256 out.size :=
  have h := solcReturnDataMem_holds_size hmod ptr out hfit
  ⟨h.grow_word, h.mload⟩

/-- MLOAD of the first word of the return data grows nothing and pushes that word. -/
theorem solcReturnDataMem_mload_word (hptr : ptr.toNat + 32 ≤ mem.size)
    (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) (hout : 32 ≤ out.size) :
    grow (solcReturnDataMem mem ptr out) [(ptr + 32, 32)] = solcReturnDataMem mem ptr out ∧
    loadWord (memoryReadBytes (grow (solcReturnDataMem mem ptr out) [(ptr + 32, 32)])
      (ptr + 32).toNat 32) 0 32 = calldataWord out 0 := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  have h := (solcReturnDataMem_holds_out hmod ptr out hptr hfit).wordAt (off := 0) (by omega)
  rw [Nat.add_zero, ← h32] at h
  exact ⟨h.grow_word, h.mload⟩

/-- The copy keeps what the free-pointer memory holds below `ptr`. -/
theorem solcReturnDataMem_holds_below (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) {s : Nat}
    {bytes : ByteArray} (hb : Holds (solcReturnDataPtrMem mem ptr out) s bytes)
    (hlo : s + bytes.size ≤ ptr.toNat) : Holds (solcReturnDataMem mem ptr out) s bytes := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  exact (hb.writeWord (solcReturnDataPtrMem_mod hmod ptr out) _ (.inl hlo)).writeBytes
    (solcReturnDataSizeMem_mod hmod ptr out) (solcReturnData_hsize out (by omega))
    (.inl (by rw [h32]; omega))

/-- The new free pointer at `0x40`. -/
theorem solcReturnDataMem_holds64 (hfit : ptr.toNat + out.size + 32 < 2 ^ 256)
    (hlo : 96 ≤ ptr.toNat) :
    Holds (solcReturnDataMem mem ptr out) 64
      (wordBytes (ptr + bitwiseAnd (BitVec.ofNat 256 out.size + 63) (bitwiseNot 31))) :=
  solcReturnDataMem_holds_below hmod ptr out hfit (holds_writeWord hmod 64 _)
    (by rw [size_wordBytes]; omega)

/-- The copy keeps the prefix below `ptr`, the free-pointer word aside. -/
theorem solcReturnData_prefix (hfit : ptr.toNat + out.size + 32 < 2 ^ 256) :
    MemoryPrefix mem (solcReturnDataMem mem ptr out) ptr.toNat := by
  have h32 : (ptr + 32).toNat = ptr.toNat + 32 := uadd_word_ofNat_toNat ptr 32 (by omega)
  exact (memoryPrefix_writeWord hmod 64 ptr.toNat _ (.inr (by decide))).trans
    ((memoryPrefix_writeWord (solcReturnDataPtrMem_mod hmod ptr out) ptr ptr.toNat _
      (.inl le_rfl)).trans
      (memoryPrefix_writeBytes (solcReturnDataSizeMem_mod hmod ptr out) (ptr + 32) _ out ptr.toNat
        (solcReturnData_hsize out (by omega)) (.inl (by omega))))

/-- solc's zero word at `0x60` survives the copy. -/
theorem solcReturnDataMem_holds96 (hfit : ptr.toNat + out.size + 32 < 2 ^ 256)
    (hlo : 128 ≤ ptr.toNat) {v : U256} (h96 : Holds mem 96 (wordBytes v)) :
    Holds (solcReturnDataMem mem ptr out) 96 (wordBytes v) :=
  (solcReturnData_prefix hmod ptr out hfit).holds (le_refl _) (by rw [size_wordBytes]; omega) h96

end ReturnData

/-! ## `Error(string)` revert memory at the free pointer

`revert("...")` from the free pointer `ptr`: the selector of `Error(string)` at `ptr`, the offset
`0x20` at `ptr + 4`, the length at `ptr + 36` and the string's word at `ptr + 68`. -/

def solcErrorDynamicMem0 (mem : ByteArray) (ptr : U256) : ByteArray :=
  writeWord mem ptr solcErrorStringSelector

def solcErrorDynamicMem1 (mem : ByteArray) (ptr : U256) : ByteArray :=
  writeWord (solcErrorDynamicMem0 mem ptr) (ptr + 4) 32

def solcErrorDynamicMem2 (mem : ByteArray) (ptr len : U256) : ByteArray :=
  writeWord (solcErrorDynamicMem1 mem ptr) (ptr + 36) len

def solcErrorDynamicMem3 (mem : ByteArray) (ptr len word : U256) : ByteArray :=
  writeWord (solcErrorDynamicMem2 mem ptr len) (ptr + 68) word

section ErrorDynamic

variable {mem : ByteArray} (hmod : mem.size % 32 = 0)
include hmod

theorem solcErrorDynamicMem_mods (ptr len word : U256) :
    (solcErrorDynamicMem0 mem ptr).size % 32 = 0 ∧ (solcErrorDynamicMem1 mem ptr).size % 32 = 0 ∧
    (solcErrorDynamicMem2 mem ptr len).size % 32 = 0 ∧
    (solcErrorDynamicMem3 mem ptr len word).size % 32 = 0 :=
  have h0 := size_writeWord_mod hmod ptr solcErrorStringSelector
  have h1 := size_writeWord_mod h0 (ptr + 4) 32
  have h2 := size_writeWord_mod h1 (ptr + 36) len
  ⟨h0, h1, h2, size_writeWord_mod h2 (ptr + 68) word⟩

theorem solcErrorDynamicMem_sizes (ptr len word : U256) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    (solcErrorDynamicMem0 mem ptr).size = max mem.size (ceil32 (ptr.toNat + 32)) ∧
    (solcErrorDynamicMem1 mem ptr).size = max mem.size (ceil32 (ptr.toNat + 36)) ∧
    (solcErrorDynamicMem2 mem ptr len).size = max mem.size (ceil32 (ptr.toNat + 68)) ∧
    (solcErrorDynamicMem3 mem ptr len word).size = max mem.size (ceil32 (ptr.toNat + 100)) := by
  have h4 : (ptr + 4).toNat = ptr.toNat + 4 := uadd_word_ofNat_toNat ptr 4 (by omega)
  have h36 : (ptr + 36).toNat = ptr.toNat + 36 := uadd_word_ofNat_toNat ptr 36 (by omega)
  have h68 : (ptr + 68).toNat = ptr.toNat + 68 := uadd_word_ofNat_toNat ptr 68 hfit
  obtain ⟨m0, m1, m2, -⟩ := solcErrorDynamicMem_mods hmod ptr len word
  have hs0 : (solcErrorDynamicMem0 mem ptr).size = max mem.size (ceil32 (ptr.toNat + 32)) :=
    size_writeWord hmod _ _
  have hs1 : (solcErrorDynamicMem1 mem ptr).size = max mem.size (ceil32 (ptr.toNat + 36)) := by
    rw [solcErrorDynamicMem1, size_writeWord m0, hs0, h4]
    simp only [ceil32_eq_div]; omega
  have hs2 : (solcErrorDynamicMem2 mem ptr len).size = max mem.size (ceil32 (ptr.toNat + 68)) := by
    rw [solcErrorDynamicMem2, size_writeWord m1, hs1, h36]
    simp only [ceil32_eq_div]; omega
  refine ⟨hs0, hs1, hs2, ?_⟩
  rw [solcErrorDynamicMem3, size_writeWord m2, hs2, h68]
  simp only [ceil32_eq_div]; omega

/-- The revert memory keeps a range below `ptr`. -/
theorem solcErrorDynamicMem3_holds_below (ptr len word : U256) {s : Nat} {bytes : ByteArray}
    (hb : Holds mem s bytes) (hlo : s + bytes.size ≤ ptr.toNat) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    Holds (solcErrorDynamicMem3 mem ptr len word) s bytes := by
  have h4 : (ptr + 4).toNat = ptr.toNat + 4 := uadd_word_ofNat_toNat ptr 4 (by omega)
  have h36 : (ptr + 36).toNat = ptr.toNat + 36 := uadd_word_ofNat_toNat ptr 36 (by omega)
  have h68 : (ptr + 68).toNat = ptr.toNat + 68 := uadd_word_ofNat_toNat ptr 68 hfit
  obtain ⟨m0, m1, m2, -⟩ := solcErrorDynamicMem_mods hmod ptr len word
  exact (((hb.writeWord hmod _ (.inl hlo)).writeWord m0 _ (.inl (by rw [h4]; omega))).writeWord m1 _
    (.inl (by rw [h36]; omega))).writeWord m2 _ (.inl (by rw [h68]; omega))

theorem solcErrorDynamicMem3_holds64 (ptr len word : U256) {free : U256}
    (hfp : Holds mem 64 (wordBytes free)) (hlo : 96 ≤ ptr.toNat) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    Holds (solcErrorDynamicMem3 mem ptr len word) 64 (wordBytes free) :=
  solcErrorDynamicMem3_holds_below hmod ptr len word hfp (by rw [size_wordBytes]; omega) hfit

/-- `MLOAD 0x40` after the revert memory grows nothing and pushes the free pointer. -/
theorem solcErrorDynamicMem3_mload64 (ptr len word : U256) {free : U256}
    (hfp : Holds mem 64 (wordBytes free)) (hlo : 96 ≤ ptr.toNat) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    grow (solcErrorDynamicMem3 mem ptr len word) [(64, 32)] = solcErrorDynamicMem3 mem ptr len word ∧
    loadWord (memoryReadBytes (grow (solcErrorDynamicMem3 mem ptr len word) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = free :=
  have h := solcErrorDynamicMem3_holds64 hmod ptr len word hfp hlo hfit
  ⟨Holds.grow_word (a := 64) h, Holds.mload (a := 64) h⟩

/-- The revert memory covers the 100 bytes from `ptr`. -/
theorem solcErrorDynamicMem3_cover (ptr len word : U256) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    ptr.toNat + 100 ≤ (solcErrorDynamicMem3 mem ptr len word).size := by
  rw [(solcErrorDynamicMem_sizes hmod ptr len word hfit).2.2.2, ceil32_eq_div]
  omega

theorem solcErrorDynamicMem3_holds_offset (ptr len word : U256) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    Holds (solcErrorDynamicMem3 mem ptr len word) (ptr.toNat + 4) (wordBytes 32) := by
  have h4 : (ptr + 4).toNat = ptr.toNat + 4 := uadd_word_ofNat_toNat ptr 4 (by omega)
  have h36 : (ptr + 36).toNat = ptr.toNat + 36 := uadd_word_ofNat_toNat ptr 36 (by omega)
  have h68 : (ptr + 68).toNat = ptr.toNat + 68 := uadd_word_ofNat_toNat ptr 68 hfit
  obtain ⟨m0, m1, m2, -⟩ := solcErrorDynamicMem_mods hmod ptr len word
  have h := ((holds_writeWord m0 (ptr + 4) 32).writeWord m1 (a := ptr + 36) len
    (.inl (by rw [size_wordBytes, h4, h36]))).writeWord m2 (a := ptr + 68) word
    (.inl (by rw [size_wordBytes, h4, h68]; omega))
  rwa [h4] at h

theorem solcErrorDynamicMem3_holds_length (ptr len word : U256) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    Holds (solcErrorDynamicMem3 mem ptr len word) (ptr.toNat + 36) (wordBytes len) := by
  have h36 : (ptr + 36).toNat = ptr.toNat + 36 := uadd_word_ofNat_toNat ptr 36 (by omega)
  have h68 : (ptr + 68).toNat = ptr.toNat + 68 := uadd_word_ofNat_toNat ptr 68 hfit
  obtain ⟨-, m1, m2, -⟩ := solcErrorDynamicMem_mods hmod ptr len word
  have h := (holds_writeWord m1 (ptr + 36) len).writeWord m2 (a := ptr + 68) word
    (.inl (by rw [size_wordBytes, h36, h68]))
  rwa [h36] at h

theorem solcErrorDynamicMem3_holds_word (ptr len word : U256) (hfit : ptr.toNat + 68 < 2 ^ 256) :
    Holds (solcErrorDynamicMem3 mem ptr len word) (ptr.toNat + 68) (wordBytes word) := by
  have h68 : (ptr + 68).toNat = ptr.toNat + 68 := uadd_word_ofNat_toNat ptr 68 hfit
  obtain ⟨-, -, m2, -⟩ := solcErrorDynamicMem_mods hmod ptr len word
  have h := holds_writeWord m2 (ptr + 68) word
  rwa [h68] at h

end ErrorDynamic

/-! ## A revert payload copied out of return data

A failed call's `Error(string)` payload: RETURNDATACOPY of the return data after its 4-byte
selector to `ptr`. -/

def errorOffset (out : ByteArray) : U256 := calldataWord out 4

def errorLength (out : ByteArray) : U256 := calldataWord out (4 + (errorOffset out).toNat)

def errorPayloadMem (mem out : ByteArray) (ptr : U256) : ByteArray :=
  writeBytes mem ptr (BitVec.ofNat 256 (out.size - 4)) (memoryReadBytes out 4 (out.size - 4))

section ErrorPayload

variable {mem out : ByteArray} {ptr : U256}

theorem errorPayload_bytes_size (hl : 68 ≤ out.size) :
    (memoryReadBytes out 4 (out.size - 4)).size = out.size - 4 :=
  size_memoryReadBytes (by omega)

theorem errorPayload_n (hb : out.size < 2 ^ 256) :
    (BitVec.ofNat 256 (out.size - 4)).toNat = out.size - 4 :=
  ulit_toNat' _ (by omega)

theorem errorPayload_size (hmod : mem.size % 32 = 0) (hl : 68 ≤ out.size)
    (hb : ptr.toNat + out.size < 2 ^ 256) :
    (errorPayloadMem mem out ptr).size = max mem.size (ceil32 (ptr.toNat + out.size - 4)) := by
  have hn := errorPayload_n (out := out) (by omega)
  rw [errorPayloadMem, size_writeBytes hmod (ofNat_ne_zero_of (by omega) (by omega))
    (by rw [errorPayload_bytes_size hl, hn]), hn, Nat.add_sub_assoc (by omega)]

theorem errorPayloadHeap (hm : HeapMemory mem ptr) (hl : 68 ≤ out.size)
    (hb : ptr.toNat + out.size < 2 ^ 256) :
    HeapMemory (errorPayloadMem mem out ptr) ptr := by
  have hn := errorPayload_n (out := out) (by omega)
  have hs : (memoryReadBytes out 4 (out.size - 4)).size ≤ (BitVec.ofNat 256 (out.size - 4)).toNat :=
    by rw [errorPayload_bytes_size hl, hn]
  exact ⟨size_writeBytes_mod hm.mod hs,
    hm.free.writeBytes hm.mod hs (.inl (by rw [size_wordBytes]; have := hm.lower; omega)),
    hm.lower⟩

/-- The payload, from `ptr`. -/
theorem errorPayload_holds (hmod : mem.size % 32 = 0) (hl : 68 ≤ out.size)
    (hb : ptr.toNat + out.size < 2 ^ 256) :
    Holds (errorPayloadMem mem out ptr) ptr.toNat (memoryReadBytes out 4 (out.size - 4)) := by
  have hn := errorPayload_n (out := out) (by omega)
  exact holds_writeBytes hmod (ofNat_ne_zero_of (by omega) (by omega))
    (by rw [errorPayload_bytes_size hl, hn])

/-- The payload word at `ptr + off` is the return data's word at `4 + off`. -/
theorem errorPayload_holds_word (hmod : mem.size % 32 = 0) (hl : 68 ≤ out.size)
    (hb : ptr.toNat + out.size < 2 ^ 256) (off : U256) (hoff : off.toNat + 36 ≤ out.size) :
    Holds (errorPayloadMem mem out ptr) (ptr + off).toNat
      (wordBytes (calldataWord out (4 + off.toNat))) := by
  have hp : (ptr + off).toNat = ptr.toNat + off.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have h := (errorPayload_holds hmod hl hb).read (offset := off.toNat) (length := 32)
    (by rw [errorPayload_bytes_size hl]; omega)
  rw [memoryReadBytes_memoryReadBytes (by omega) (by omega), ← wordBytes_loadWord_at (by omega)]
    at h
  rw [hp]; exact h

theorem errorPayload_load (hmod : mem.size % 32 = 0) (hl : 68 ≤ out.size)
    (hb : ptr.toNat + out.size < 2 ^ 256) (off : U256) (hoff : off.toNat + 36 ≤ out.size) :
    loadWord (memoryReadBytes (grow (errorPayloadMem mem out ptr) [(ptr + off, 32)])
      (ptr + off).toNat 32) 0 32 = calldataWord out (4 + off.toNat) :=
  (errorPayload_holds_word hmod hl hb off hoff).mload

/-- MLOAD of a payload word grows nothing. -/
theorem errorPayload_grow (hmod : mem.size % 32 = 0) (hl : 68 ≤ out.size)
    (hb : ptr.toNat + out.size < 2 ^ 256) (off : U256) (hoff : off.toNat + 36 ≤ out.size) :
    grow (errorPayloadMem mem out ptr) [(ptr + off, 32)] = errorPayloadMem mem out ptr :=
  (errorPayload_holds_word hmod hl hb off hoff).grow_word

end ErrorPayload

/-! ## Returning a list of words

The ABI encoder's return memory for words `ws`: each word MSTOREd at `0x80 + 32 i`, over the
free-pointer memory. -/

/-- The bytes of a list of words, in order. -/
def wordListBytes : List U256 → ByteArray
  | [] => ByteArray.empty
  | w :: ws => wordBytes w ++ wordListBytes ws

theorem wordListBytes_size (ws : List U256) : (wordListBytes ws).size = 32 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordListBytes, ByteArray.size_append, size_wordBytes, ih, List.length_cons]
    omega

theorem wordListBytes_append (xs ys : List U256) :
    wordListBytes (xs ++ ys) = wordListBytes xs ++ wordListBytes ys := by
  induction xs with
  | nil => simp [wordListBytes]
  | cons w ws ih => simp only [List.cons_append, wordListBytes, ih, ByteArray.append_assoc]

/-- MSTOREs of `ws` at `off`, `off + 32`, … -/
def returnWrites (off : Nat) : List U256 → List (U256 × U256)
  | [] => []
  | w :: ws => (BitVec.ofNat 256 off, w) :: returnWrites (off + 32) ws

theorem returnWrites_append (off : Nat) (ws : List U256) (w : U256) :
    returnWrites off (ws ++ [w]) =
      returnWrites off ws ++ [(BitVec.ofNat 256 (off + 32 * ws.length), w)] := by
  induction ws generalizing off with
  | nil => simp [returnWrites]
  | cons v ws ih =>
    simp only [List.cons_append, returnWrites, ih, List.length_cons]
    rw [show off + 32 * (ws.length + 1) = off + 32 + 32 * ws.length by omega]

theorem le_returnWrites {off : Nat} {ws : List U256} (hfit : off + 32 * ws.length ≤ 2 ^ 256) :
    ∀ p ∈ returnWrites off ws, off ≤ p.1.toNat := by
  induction ws generalizing off with
  | nil => simp [returnWrites]
  | cons w ws ih =>
    intro p hp
    simp only [returnWrites, List.mem_cons] at hp
    simp only [List.length_cons] at hfit
    rcases hp with rfl | hp
    · rw [ulit_toNat' _ (by omega)]
    · have := ih (off := off + 32) (by omega) p hp
      omega

def returnMem (ws : List U256) : ByteArray := writeCascade solcFreePtrMem (returnWrites 128 ws)

theorem returnMem_single (w : U256) : solcReturnMem w = returnMem [w] := rfl

theorem returnMem_write (ws : List U256) (w : U256) :
    writeWord (returnMem ws) (BitVec.ofNat 256 (128 + 32 * ws.length)) w = returnMem (ws ++ [w]) := by
  rw [returnMem, returnMem, returnWrites_append, writeCascade_append]
  rfl

theorem returnMem_mod (ws : List U256) : (returnMem ws).size % 32 = 0 :=
  writeCascade_size_mod solcFreePtrMem_mod _

/-- MSTOREs of words not all empty, from a word boundary: the memory holds the words. -/
theorem holds_writeCascade_returnWrites {mem : ByteArray} (hmod : mem.size % 32 = 0)
    {off : Nat} (w : U256) (ws : List U256) (hfit : off + 32 * (ws.length + 1) ≤ 2 ^ 256) :
    Holds (writeCascade mem (returnWrites off (w :: ws))) off (wordListBytes (w :: ws)) := by
  induction ws generalizing mem off w with
  | nil =>
    have h := holds_writeWord hmod (BitVec.ofNat 256 off) w
    rw [ulit_toNat' _ (by omega)] at h
    simpa [returnWrites, wordListBytes, writeCascade] using h
  | cons v ws ih =>
    have hm := size_writeWord_mod hmod (BitVec.ofNat 256 off) w
    simp only [List.length_cons] at hfit
    rw [returnWrites, writeCascade_cons, wordListBytes]
    have hw := holds_writeWord hmod (BitVec.ofNat 256 off) w
    rw [ulit_toNat' _ (by omega)] at hw
    refine (hw.writeCascade hm fun p hp => .inl ?_).append ?_
    · rw [size_wordBytes]
      exact le_returnWrites (off := off + 32) (ws := v :: ws)
        (by simp only [List.length_cons]; omega) p hp
    · rw [size_wordBytes]
      exact ih hm v (by omega)

/-- The returned words, from `0x80`. -/
theorem returnMem_holds128 (ws : List U256) (hpos : ws ≠ [])
    (hfit : 128 + 32 * ws.length ≤ 2 ^ 256) : Holds (returnMem ws) 128 (wordListBytes ws) := by
  obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil hpos
  exact holds_writeCascade_returnWrites solcFreePtrMem_mod w ws (by simpa using hfit)

theorem returnMem_holds64 (ws : List U256) (hfit : 128 + 32 * ws.length ≤ 2 ^ 256) :
    Holds (returnMem ws) 64 (wordBytes 128) :=
  solcFreePtrMem_holds64.writeCascade solcFreePtrMem_mod fun p hp => .inl (by
    rw [size_wordBytes]; have := le_returnWrites hfit p hp; omega)

theorem returnMem_size (ws : List U256) (hpos : ws ≠ [])
    (hfit : 128 + 32 * ws.length ≤ 2 ^ 256) : (returnMem ws).size = 128 + 32 * ws.length := by
  have hle := (returnMem_holds128 ws hpos hfit).1
  rw [wordListBytes_size] at hle
  refine Nat.le_antisymm ?_ hle
  rw [returnMem, writeCascade_size solcFreePtrMem_mod, solcFreePtrMem_size]
  -- The writes end at `128 + 32 * ws.length`, past the 96 bytes of the free-pointer memory.
  suffices h : ∀ (off size : Nat) (ws : List U256), off % 32 = 0 → size ≤ off →
      off + 32 * ws.length ≤ 2 ^ 256 → writeCascadeSize size (returnWrites off ws) ≤
        max size (off + 32 * ws.length) by
    have := h 128 96 ws rfl (by omega) hfit
    omega
  intro off size ws
  induction ws generalizing off size with
  | nil => intros; simp [returnWrites]
  | cons w ws ih =>
    intro hoff hsize hfit
    simp only [List.length_cons] at hfit ⊢
    rw [returnWrites, writeCascadeSize_cons, ulit_toNat' _ (by omega), ceil32_eq_div]
    have := ih (off + 32) (max size ((off + 32 + 31) / 32 * 32)) (by omega) (by omega) (by omega)
    omega

/-! ## A long `Error(string)` revert -/

/-- The revert memory of a string of two words: `solcErrorStringMem3`, then the second word at
    `0xe4`. -/
def errorStringMem4 (len first second : U256) (mem : ByteArray) : ByteArray :=
  writeWord (solcErrorStringMem3 len first mem) 228 second

section ErrorString4

variable {mem : ByteArray} (hmod : mem.size % 32 = 0)
include hmod

theorem errorStringMem4_mod (len first second : U256) :
    (errorStringMem4 len first second mem).size % 32 = 0 :=
  size_writeWord_mod (solcErrorStringMem3_mod hmod len first) _ _

theorem errorStringMem4_size (len first second : U256) (hle : mem.size ≤ 256) :
    (errorStringMem4 len first second mem).size = 288 := by
  rw [errorStringMem4, size_writeWord (solcErrorStringMem3_mod hmod len first),
    solcErrorStringMem3_size hmod len first hle]
  rfl

theorem errorStringMem4_holds64 (len first second : U256) (hfp : Holds mem 64 (wordBytes 128)) :
    Holds (errorStringMem4 len first second mem) 64 (wordBytes 128) :=
  (solcErrorStringMem3_holds64 hmod len first hfp).writeWord
    (solcErrorStringMem3_mod hmod len first) second (by simp)

theorem errorStringMem4_holds228 (len first second : U256) :
    Holds (errorStringMem4 len first second mem) 228 (wordBytes second) :=
  holds_writeWord (solcErrorStringMem3_mod hmod len first) 228 second

theorem errorStringMem4_mload64 (len first second : U256) (hfp : Holds mem 64 (wordBytes 128)) :
    loadWord (memoryReadBytes (grow (errorStringMem4 len first second mem) [(64, 32)])
      (64 : U256).toNat 32) 0 32 = 128 :=
  (errorStringMem4_holds64 hmod len first second hfp).mload

end ErrorString4

end Reasoning.Theory
