import Benchmarks.LeanXMSS.Bytes

/-!
# LeanXmssVerifier: the verifier as a Lean function

The functions of `SpecSyntax.lean` as functions on byte lists, in the shape in which both sides
compute them.  The Stele side proves each specification function returns its model function
(`SourceHash.lean`, `SourceChains.lean`, `SourceVerify.lean`); the EVM side proves the bytecode
computes the same values (`Trace*.lean`).  Nothing here is trusted: it is the common vocabulary
of the two halves.

* a hash value, a slice, an address: `Bytes` (`List UInt8`);
* `kec l` is `Ethereum.KEC` (the `KECCAK256` of the EVM and of Stele) on `l`;
* `be n v` is the `n`-byte big-endian encoding of `v` (`abi.encodePacked(uintN(v))`).
-/

open Ethereum

namespace Benchmarks.LeanXMSS.Model

abbrev Bytes := List UInt8

/-- The byte array with the bytes `l`, in the form Stele builds (`ByteArray.mk l.toArray`). -/
def bs (l : Bytes) : ByteArray := ⟨l.toArray⟩

@[simp] theorem mk_toArray_eq_bs (l : Bytes) : (ByteArray.mk l.toArray) = bs l := rfl

@[simp] theorem bs_toList (l : Bytes) : (bs l).toList = l := by
  simp [-mk_toArray_eq_bs, bs, Reasoning.Theory.byteArray_toList_eq]

@[simp] theorem bs_size (l : Bytes) : (bs l).size = l.length := by
  simp [-mk_toArray_eq_bs, bs, ByteArray.size]

@[simp] theorem bs_toList_self (b : ByteArray) : bs b.toList = b := by
  apply ByteArray.ext; simp [-mk_toArray_eq_bs, bs, Reasoning.Theory.byteArray_toList_eq]

theorem bs_inj {a b : Bytes} : bs a = bs b ↔ a = b := by
  constructor
  · intro h; simpa using congrArg ByteArray.toList h
  · intro h; rw [h]

@[simp] theorem KEC_toList_length (b : ByteArray) : (KEC b).toList.length = 32 := by
  rw [Reasoning.Theory.byteArray_toList_eq, Array.length_toList]
  exact Reasoning.Theory.keccak_size b

/-- Keccak-256 of `l`. -/
def kec (l : Bytes) : Bytes := (KEC (bs l)).toList

/-- `l[s : e]`. -/
def sl (l : Bytes) (s e : Nat) : Bytes := (l.drop s).take (e - s)

theorem bs_extract (l : Bytes) (s e : Nat) : (bs l).extract s e = bs (sl l s e) := by
  apply ByteArray.ext
  simp [-mk_toArray_eq_bs, bs, sl, ByteArray.data_extract, List.take_drop]

@[simp] theorem sl_zero (l : Bytes) (e : Nat) : sl l 0 e = l.take e := by simp [sl]

@[simp] theorem kec_length (l : Bytes) : (kec l).length = 32 := KEC_toList_length _

theorem bs_kec (l : Bytes) : bs (kec l) = KEC (bs l) := by
  apply ByteArray.ext; simp [-mk_toArray_eq_bs, bs, kec, Reasoning.Theory.byteArray_toList_eq]

/-- The `n`-byte big-endian encoding of `v` (mod `256 ^ n`). -/
def be (n v : Nat) : Bytes := (List.range n).map fun t => UInt8.ofNat (v / 256 ^ (n - 1 - t))

theorem be_length (n v : Nat) : (be n v).length = n := by simp [be]

/-- `abi.encodePacked(uintN(v))` is `be (N/8) v`. -/
theorem toBytesBE_drop_eq_be (n v : Nat) (hn : n ≤ 32) (hv : v < 2 ^ 256) :
    (EVM.Word.toBytesBE (UInt256.ofNat v)).drop (32 - n) = be n v := by
  rw [Reasoning.Theory.word_toBytesBE_eq_toByteArray_toList, toByteArray_toList]
  apply List.ext_getElem
  · simp [be]; omega
  · intro t h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range, be]
    rw [wbyte_ofNat _ _ hv, show 31 - (32 - n + t) = n - 1 - t by omega]
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_ofNat']

/-- `Th(A, x)`: the first 18 bytes of `Keccak(P ‖ A ‖ x)`. -/
def th (P a x : Bytes) : Bytes := (kec (P ++ a ++ x)).take 18

/-- `A(0, 0, typ, kp, w2, w3)`, FIPS 205's 22-byte compressed address. -/
def adrs (typ kp w2 w3 : Nat) : Bytes :=
  be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3

/-- The 28-byte domain frame `BE_8(0) ‖ BE_8(26) ‖ "leanXMSS:n18:h32:w4v72T147"`. -/
def frame : Bytes :=
  [0, 26, 108, 101, 97, 110, 88, 77, 83, 83, 58, 110, 49, 56, 58, 104, 51, 50, 58, 119, 52, 118,
    55, 50, 84, 49, 52, 55]

/-- The message digest `⌊Keccak(R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e))⌋_18`. -/
def digest (R P root M : Bytes) (e : Nat) : Bytes :=
  (kec (R ++ P ++ root ++ frame ++ M ++ be 4 e)).take 18

/-- Digit `i` of the digest `D`: bits `7 - 2 (i mod 4)`, `6 - 2 (i mod 4)` of byte `i / 4`. -/
def digit (D : Bytes) (i : Nat) : Nat := (D.getD (i / 4) 0).toNat / 2 ^ (6 - 2 * (i % 4)) % 4

/-- The sum of the 72 digits. -/
def digitSum (D : Bytes) : Nat := ((List.range 72).map (digit D)).sum

/-- Chain `i` of key `e`, walked from position `pos` with value `v` to position 3. -/
def chainFrom (P : Bytes) (e i : Nat) (pos : Nat) (v : Bytes) : Bytes :=
  if pos < 3 then chainFrom P e i (pos + 1) (th P (adrs 0 e i pos) v) else v
termination_by 3 - pos

/-- The ends of the first `n` chains, concatenated. -/
def ends (P : Bytes) (e : Nat) (D V : Bytes) : Nat → Bytes
  | 0 => []
  | n + 1 => ends P e D V n ++ chainFrom P e n (digit D n) (sl V (18 * n) (18 * n + 18))

/-- The leaf of the one-time key `e`. -/
def leaf (P : Bytes) (e : Nat) (D V : Bytes) : Bytes := th P (adrs 1 e 0 0) (ends P e D V 72)

/-- The node above `node` at level `lvl` on the path of key `e`, from its sibling `sib`. -/
def parent (P : Bytes) (e lvl : Nat) (node sib : Bytes) : Bytes :=
  th P (adrs 2 0 (lvl + 1) (e / 2 ^ (lvl + 1)))
    (if e / 2 ^ lvl % 2 = 1 then sib ++ node else node ++ sib)

/-- The node `n` levels above the leaf `node`. -/
def fold (P : Bytes) (e : Nat) (node path : Bytes) : Nat → Bytes
  | 0 => node
  | n + 1 => parent P e n (fold P e node path n) (sl path (18 * n) (18 * n + 18))

/-- `Σ_{i<n} l[i] · 256^i`: the little-endian value of the first `n` bytes. -/
def leSum (l : Bytes) : Nat → Nat
  | 0 => 0
  | n + 1 => leSum l n + (l.getD n 0).toNat * 2 ^ (8 * n)

/-! ## The verifier on the calldata `publicKey (36) ‖ message (36) ‖ signature (1894)` -/

section
variable (C : Bytes)

def pkRoot : Bytes := sl C 0 18
def param : Bytes := sl C 18 36
def leafIdx : Nat := leSum (sl C 72 76) 4 % 2 ^ 32
def dig : Bytes := digest (sl C 76 94) (param C) (pkRoot C) (sl C 36 72) (leafIdx C)
def theLeaf : Bytes := leaf (param C) (leafIdx C) (dig C) (sl C 94 1390)
def reached : Bytes := fold (param C) (leafIdx C) (theLeaf C) (sl C 1390 1966) 32

/-- Whether the calldata is a valid signature: the digest is a codeword and the path reaches
the root of the key. -/
def accepts : Bool := decide (digitSum (dig C) = 147) && decide (reached C = pkRoot C)

end

end Benchmarks.LeanXMSS.Model
