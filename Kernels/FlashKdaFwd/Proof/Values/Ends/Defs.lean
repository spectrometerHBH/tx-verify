-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashKdaFwd.Proof.Values.Contract
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
import Lemmas.V5.Core.Values

section

public section

/-!
# The state in shared memory: layout and contents at the ends of the tile loop

The tile loop works on the state of one thread block (one sequence `s`, one head `h`): a
128 × 128 array of real numbers, indexed by the *value channel* and the *key feature*. Before
and after the loop the state is in shared memory in two forms, and this file names where each
entry is and what its bytes are. Nothing here mentions an execution.

**Element index.** Both forms store entry (value channel `ch`, key feature `k`) at the *element
index* `elemOf ch k = 1024 (k / 8) + 8 ch + k % 8` (`chanOf`, `keyOf` are the inverse). This is
the order in which the sixteen tensor loads of the initial state fill their buffer: load `i`
brings the key features `8 i` to `8 i + 7` of all 128 channels, eight consecutive 4-byte
entries per channel.

* **The bfloat16 copy `state_acc`** (window bytes 0 to 32767; "window" = the block's shared
  memory from the address of `shared_mem`): element `e` is the two bytes at `2 e`
  (`Values.accInitByte` is its content after the conversion loop).
* **The FP32 state buffer** (window bytes 32768 to 98303): element `e` is the four bytes at
  the **swizzled** address of `32768 + 4 e`. The swizzle (`swzAddr`) is what the kernel's
  generic pointers compute (`shr.u64 x, p, 3`, `and.b64 y, x, 16`, `xor.b64 q, y, p`): bit 4 of
  the address is flipped when bit 7 is set, so in every second 128-byte row the two 16-byte
  halves of each 32-byte group are exchanged. It acts on the absolute shared address, and
  `Launch.sharedBase` is only known to be a multiple of 128, so the content of a buffer byte is
  stated with the base (`bufByte base S o`): the byte at buffer offset `o` belongs to the entry
  at the unswizzled offset `swzAddr (base + 32768 + o) - (base + 32768)`.

`initBuf` is the buffer after the sixteen loads of the initial state (the bytes of the FP32
payloads of `P.initial`), `finalBuf` the buffer after the 128 final stores of each compute
thread (those of the state after the last token). A *payload* is a value `Value.float fmt x`
of the model: a real number tagged with a format.

**The carries.** A compute thread (index `tid < 128` in its block; warp `tid / 32`, lane
`tid % 32`) holds 128 entries of the state in registers across the tile loop. Entry `j` of
`carryTable` (the order of the 128 loads before the loop and of the 128
stores after it) gives the register (`carryReg j`), the entry (`carryElem j tid`, from the key
block, value block, half and accumulator register of the table and the fragment maps `cRow`,
`cCol` of the multiply-accumulate) and the constant its load and store add to the thread's base
pointer (`carryConst j`); the base pointer is `shared_mem + 4 * laneOff tid`. `carry_addr`
says the two descriptions of the address agree.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.PCC PTX.WarpMatrix
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Math.Fragments (halfBase)

noncomputable section

/-! ## The swizzle of the generic shared pointers -/

/-- **The swizzled address**: bit 4 of `a` is flipped when bit 7 is set (on natural numbers;
`swzAddr_toNat` says it is the thread layer's `Rules.swz` on pointer offsets). -/
@[expose]
def swzAddr (a : ℕ) : ℕ := a ^^^ (a >>> 3 &&& 16)

/-- The thread layer's swizzled offset, as a number. -/
theorem swzAddr_toNat (off : BitVec 64) : (Rules.swz off).toNat = swzAddr off.toNat := by
  simp only [Rules.swz, swzAddr, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat]

/-- The form in which a pointer run gives the address: the swizzle of the offset `a`. -/
theorem swzAddr_ofNat {a : ℕ} (ha : a < 2 ^ 64) :
    (Rules.swz (BitVec.ofNat 64 a)).toNat = swzAddr a := by
  rw [swzAddr_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private theorem mask16 (a : ℕ) : a >>> 3 &&& 16 = if a / 128 % 2 = 1 then 16 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hd : (a / 2 ^ 3 &&& 16) / 2 ^ 5 = 0 := by
    rw [Nat.and_div_two_pow]
    simp
  have hm : (a / 2 ^ 3 &&& 16) % 2 ^ 5 = a / 2 ^ 3 % 2 ^ 5 &&& 16 := by
    rw [Nat.and_mod_two_pow]
  have hr : ∀ r < 32, r &&& 16 = if r / 16 % 2 = 1 then 16 else 0 := by
    intro r hr
    interval_cases r <;> rfl
  have h := hr (a / 2 ^ 3 % 2 ^ 5) (Nat.mod_lt _ (by decide))
  rw [← hm] at h
  have e : (a / 2 ^ 3 % 2 ^ 5) / 16 % 2 = a / 128 % 2 := by omega
  rw [e] at h
  split_ifs at h ⊢ <;> omega

private theorem xor16 (a : ℕ) : a ^^^ 16 = if a / 16 % 2 = 1 then a - 16 else a + 16 := by
  have hd : (a ^^^ 16) / 2 ^ 5 = a / 2 ^ 5 := by
    rw [Nat.xor_div_two_pow]
    simp
  have hm : (a ^^^ 16) % 2 ^ 5 = a % 2 ^ 5 ^^^ 16 := by
    rw [Nat.xor_mod_two_pow]
  have hr : ∀ r < 32, r ^^^ 16 = if r / 16 % 2 = 1 then r - 16 else r + 16 := by
    intro r hr
    interval_cases r <;> rfl
  have h := hr (a % 2 ^ 5) (Nat.mod_lt _ (by decide))
  rw [← hm] at h
  split_ifs at h ⊢ <;> omega

/-- **The swizzle in arithmetic**: in a 128-byte row with an odd row number the two 16-byte
halves of each 32-byte group are exchanged. -/
theorem swzAddr_eq (a : ℕ) :
    swzAddr a = if a / 128 % 2 = 1 then (if a / 16 % 2 = 1 then a - 16 else a + 16) else a := by
  unfold swzAddr
  rw [mask16]
  by_cases h7 : a / 128 % 2 = 1
  · simp only [h7, ↓reduceIte]
    exact xor16 a
  · simp only [h7, ↓reduceIte]
    exact Nat.xor_zero a

/-- The swizzle keeps an address in its 32-byte group. -/
theorem swzAddr_div (a : ℕ) : swzAddr a / 32 = a / 32 := by
  rw [swzAddr_eq]
  split_ifs <;> omega

/-- The swizzle keeps the position in a 16-byte half. -/
theorem swzAddr_mod (a : ℕ) : swzAddr a % 16 = a % 16 := by
  rw [swzAddr_eq]
  split_ifs <;> omega

/-- The swizzle is its own inverse. -/
theorem swzAddr_swzAddr (a : ℕ) : swzAddr (swzAddr a) = a := by
  rw [swzAddr_eq (swzAddr a), swzAddr_eq a]
  split_ifs <;> omega

/-- The swizzle commutes with a move inside a 16-byte half. -/
theorem swzAddr_add {a i : ℕ} (h : a % 16 + i < 16) : swzAddr (a + i) = swzAddr a + i := by
  rw [swzAddr_eq (a + i), swzAddr_eq a]
  split_ifs <;> omega

/-- The offset from the buffer of the swizzled address of the buffer offset `o`. -/
theorem swzAddr_sub {base o : ℕ} (hb : base % 32 = 0) :
    base + 32768 ≤ swzAddr (base + 32768 + o) ∧
      (swzAddr (base + 32768 + o) - (base + 32768)) / 32 = o / 32 := by
  have := swzAddr_div (base + 32768 + o)
  omega

/-! ## The element index -/

/-- The element index of the entry of value channel `ch` and key feature `k`. -/
@[expose]
def elemOf (ch k : ℕ) : ℕ := 1024 * (k / 8) + 8 * ch + k % 8

/-- The value channel of element `e` (in the form of `Values.accInitByte`). -/
@[expose]
def chanOf (e : ℕ) : ℕ := 8 * (e / 64 % 16) + e / 8 % 8

/-- The key feature of element `e`. -/
@[expose]
def keyOf (e : ℕ) : ℕ := 8 * (e / 1024) + e % 8

theorem chanOf_lt (e : ℕ) : chanOf e < 128 := by
  unfold chanOf
  omega

theorem keyOf_lt {e : ℕ} (h : e < 16384) : keyOf e < 128 := by
  unfold keyOf
  omega

theorem elemOf_lt {ch k : ℕ} (hch : ch < 128) (hk : k < 128) : elemOf ch k < 16384 := by
  unfold elemOf
  omega

theorem chanOf_elemOf {ch k : ℕ} (hch : ch < 128) : chanOf (elemOf ch k) = ch := by
  unfold chanOf elemOf
  omega

theorem keyOf_elemOf {ch k : ℕ} (hch : ch < 128) : keyOf (elemOf ch k) = k := by
  unfold keyOf elemOf
  omega

/-- A state of one thread block: a real number per value channel and key feature. -/
abbrev State := Fin 128 → Fin 128 → ℝ

/-- **The entry of a state at an element index** (zero outside the array). -/
@[expose]
def entry (S : State) (e : ℕ) : ℝ :=
  if h : chanOf e < 128 ∧ keyOf e < 128 then S ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

theorem entry_elemOf (S : State) (ch k : Fin 128) : entry S (elemOf ch k) = S ch k := by
  have hc := chanOf_elemOf (k := k.val) ch.isLt
  have hk := keyOf_elemOf (k := k.val) ch.isLt
  unfold entry
  have hcond : chanOf (elemOf ch k) < 128 ∧ keyOf (elemOf ch k) < 128 :=
    ⟨by rw [hc]; exact ch.isLt, by rw [hk]; exact k.isLt⟩
  simp only [hcond, and_self, ↓reduceDIte]
  congr 1 <;> exact Fin.ext (by assumption)

/-! ## The bytes of the two copies -/

/-- **The byte at offset `u` of an FP32 state in the unswizzled layout**: byte `u % 4` of the
binary32 payload of element `u / 4`. -/
@[expose]
def stateByte (S : State) (u : ℕ) : Option Byte :=
  if u < 65536 then some ((Value.float .f32 (entry S (u / 4))).byteAt (u % 4)) else none

/-- **The byte at offset `o` of the FP32 state buffer** (window offset `32768 + o`) of a block
whose shared memory starts at `base`, when the buffer holds the state `S` behind the swizzle. -/
@[expose]
def bufByte (base : ℕ) (S : State) (o : ℕ) : Option Byte :=
  stateByte S (swzAddr (base + 32768 + o) - (base + 32768))

/-- The initial state of the thread block `c` (sequence `c % N`, head `c / N`). -/
@[expose]
def initState (P : Params) (c : ℕ) : State := P.initial (c % P.sequences) (c / P.sequences)

/-- The state of the thread block `c` after the last token of its sequence. -/
@[expose]
def finalState (P : Params) (c : ℕ) : State :=
  fun v => P.state (c % P.sequences) (c / P.sequences) v (P.length (c % P.sequences))

/-- **The FP32 state buffer of block `c` after the sixteen loads of the initial state.** -/
@[expose]
def initBuf (P : Params) (L : Launch) (c : ℕ) : ℕ → Option Byte :=
  bufByte L.sharedBase (initState P c)

/-- **The FP32 state buffer of block `c` after the final stores of its compute threads.** -/
@[expose]
def finalBuf (P : Params) (L : Launch) (c : ℕ) : ℕ → Option Byte :=
  bufByte L.sharedBase (finalState P c)

/-- The four bytes of an element of the buffer: at the swizzled address of the element, the
buffer holds the bytes of its payload. -/
theorem bufByte_elem {base : ℕ} (S : State) (hb : base % 32 = 0) {e i : ℕ} (he : e < 16384)
    (hi : i < 4) :
    bufByte base S (swzAddr (base + 32768 + 4 * e) - (base + 32768) + i) =
      some ((Value.float .f32 (entry S e)).byteAt i) := by
  have h1 := (swzAddr_sub (o := 4 * e) hb).1
  have h2 := swzAddr_mod (base + 32768 + 4 * e)
  have h3 : base + 32768 + (swzAddr (base + 32768 + 4 * e) - (base + 32768) + i) =
      swzAddr (base + 32768 + 4 * e) + i := by omega
  unfold bufByte
  rw [h3, swzAddr_add (by omega), swzAddr_swzAddr]
  have h5 : base + 32768 + 4 * e + i - (base + 32768) = 4 * e + i := by omega
  have h8 : 4 * e + i < 65536 := by omega
  rw [h5, stateByte]
  simp only [h8, ↓reduceIte]
  have h6 : (4 * e + i) / 4 = e := by omega
  have h7 : (4 * e + i) % 4 = i := by omega
  rw [h6, h7]

/-- The content of `state_acc` after the conversion loop, by element. -/
theorem accInitByte_elem (P : Params) (s h : ℕ) {e i : ℕ} (he : e < 16384) (hi : i < 2) :
    accInitByte P s h (2 * e + i) =
      some ((Value.float .bf16 (entry (P.initial s h) e)).byteAt i) := by
  have h1 : (2 * e + i) / 2 = e := by omega
  have h2 : (2 * e + i) % 2 = i := by omega
  have hk := keyOf_lt he
  have hc := chanOf_lt e
  unfold accInitByte
  simp only [h1, h2]
  have hcond : 8 * (e / 64 % 16) + e / 8 % 8 < 128 ∧ 8 * (e / 1024) + e % 8 < 128 := ⟨hc, hk⟩
  have hcond' : chanOf e < 128 ∧ keyOf e < 128 := ⟨hc, hk⟩
  unfold entry
  simp only [hcond, hcond', and_self, ↓reduceDIte]
  rfl

/-! ## The carries -/

/-- The register, fragment coordinates, and byte offset of one carry in load and store order. -/
@[expose]
def carryEntry (j : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let r := j % 4
  let q := j / 4 % 2
  let b := j / 8 % 2
  let m := j / 16
  let reg := if j < 96 then 2213 - j else 2214 + (j - 96)
  (reg, m, b, q, r, 32768 + 8192 * m + 4096 * (r / 2) + 512 * b + 256 * q + 32 * (r % 2))

/-- The 128 FP32 carries in the order of the loads and stores. -/
@[expose]
def carryTable : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  (List.range 128).map carryEntry


/-- Entry `j` of the table of the carries. -/
@[expose]
def carryRow (j : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if j < 128 then carryEntry j else (0, 0, 0, 0, 0, 0)

/-- The register of the `j`-th carry. -/
@[expose]
def carryReg (j : ℕ) : ℕ := (carryRow j).1

/-- The constant the load and the store of the `j`-th carry add to the base pointer. -/
@[expose]
def carryConst (j : ℕ) : ℕ := (carryRow j).2.2.2.2.2

/-- The key feature of the `j`-th carry of the thread with index `tid` in its block. -/
@[expose]
def carryKey (j tid : ℕ) : ℕ := 16 * (carryRow j).2.1 + cRow (tid % 32) (carryRow j).2.2.2.2.1

/-- The value channel of the `j`-th carry of the thread with index `tid`. -/
@[expose]
def carryChan (j tid : ℕ) : ℕ :=
  halfBase (tid / 32) (carryRow j).2.2.1 (carryRow j).2.2.2.1 +
    cCol (tid % 32) (carryRow j).2.2.2.2.1

/-- The element index of the `j`-th carry of the thread with index `tid`. -/
@[expose]
def carryElem (j tid : ℕ) : ℕ := elemOf (carryChan j tid) (carryKey j tid)

/-- The offset of a compute thread's base pointer from `shared_mem`, in 4-byte entries:
`16 (lane % 4) + lane / 4 + 256 warp`. -/
@[expose]
def laneOff (tid : ℕ) : ℕ := 16 * (tid % 4) + tid % 32 / 4 + 256 * (tid / 32)

/-- Every row of the table is in range, and its constant is that of its entry. -/
theorem carryTable_ok : carryTable.all (fun p =>
    decide (p.2.1 < 8 ∧ p.2.2.1 < 2 ∧ p.2.2.2.1 < 2 ∧ p.2.2.2.2.1 < 4 ∧
      p.2.2.2.2.2 = 32768 + 4 * (2048 * p.2.1 + 1024 * (p.2.2.2.2.1 / 2) + 128 * p.2.2.1 +
        64 * p.2.2.2.1 + 8 * (p.2.2.2.2.1 % 2)) ∧ 2118 ≤ p.1 ∧ p.1 < 2246)) = true := by
  decide +kernel

theorem carryTable_length : carryTable.length = 128 := by decide +kernel

/-- The carry registers are distinct. -/
theorem carryReg_inj : ∀ i < 128, ∀ j < 128, carryReg i = carryReg j → i = j := by
  intro i hi j hj h
  unfold carryReg carryRow at h
  rw [ite_eq_left hi, ite_eq_left hj] at h
  simp only [carryEntry] at h
  split_ifs at h <;> omega

theorem carryRow_mem {j : ℕ} (hj : j < 128) : carryRow j ∈ carryTable := by
  rw [carryRow, ite_eq_left hj, carryTable]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem carryRow_ok {j : ℕ} (hj : j < 128) :
    (carryRow j).2.1 < 8 ∧ (carryRow j).2.2.1 < 2 ∧ (carryRow j).2.2.2.1 < 2 ∧
      (carryRow j).2.2.2.2.1 < 4 ∧
      carryConst j = 32768 + 4 * (2048 * (carryRow j).2.1 + 1024 * ((carryRow j).2.2.2.2.1 / 2) +
        128 * (carryRow j).2.2.1 + 64 * (carryRow j).2.2.2.1 + 8 * ((carryRow j).2.2.2.2.1 % 2)) ∧
      2118 ≤ carryReg j ∧ carryReg j < 2246 := by
  simpa [carryConst, carryReg] using List.all_eq_true.mp carryTable_ok _ (carryRow_mem hj)

theorem carryKey_lt {j tid : ℕ} (hj : j < 128) : carryKey j tid < 128 := by
  obtain ⟨h1, -, -, h4, -⟩ := carryRow_ok hj
  unfold carryKey cRow
  omega

theorem carryChan_lt {j tid : ℕ} (hj : j < 128) (ht : tid < 128) : carryChan j tid < 128 := by
  obtain ⟨-, h2, h3, h4, -⟩ := carryRow_ok hj
  have ht' : tid / 32 < 4 := Nat.div_lt_of_lt_mul ht
  unfold carryChan cCol halfBase
  omega

theorem carryElem_lt {j tid : ℕ} (hj : j < 128) (ht : tid < 128) : carryElem j tid < 16384 :=
  elemOf_lt (carryChan_lt hj ht) (carryKey_lt hj)

/-- **The address of a carry, two ways**: the base pointer of the thread plus the constant of
the instruction is the buffer offset of the carry's element. -/
theorem carry_addr {j : ℕ} (tid : ℕ) (hj : j < 128) :
    4 * laneOff tid + carryConst j = 32768 + 4 * carryElem j tid := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := carryRow_ok hj
  rw [h5]
  unfold carryElem elemOf carryKey carryChan laneOff cRow cCol halfBase
  omega

/-- **The site of the `j`-th carry load**, and for `j = 128` the site after the last of them
(the proxy fence at instruction 1401). -/
@[expose]
def carrySite (j : ℕ) : Site := if h : j < 128 then .load ⟨31 + j, by omega⟩ else .fenceProxy 1

/-- **The carry registers of a compute thread hold the state `S`**: each of the 128 registers
holds the binary32 payload of its entry. -/
@[expose]
def CarriesHold (S : State) (tid : ℕ) (val : ℕ → Value) : Prop :=
  ∀ j < 128, val (carryReg j) = .float .f32 (entry S (carryElem j tid))

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# What the values at the ends of the tile loop take from the other layers

`Proof/Values/Ends/` proves what the data are in the four stretches of the kernel around the
tile loop: the conversion loop, the carry loads, the final stores and the element stores of a
partial last tile. The value of a register is followed on the generated thread machine
(`Proof/Thread/`: a state `d` has a site `d.site`, control words `d.w` and data slots `d.x`;
`stateAt (code L) X g k` is the state of thread `g` before position `k` of its trace). This
file states, as one structure per stretch, exactly what that needs from the reference layer of
the stretch's phase (`Proof/Ref/<Phase>`): **where the thread is** and **the address of each
memory event in closed form**. It also states the hypotheses that come from elsewhere.

Words. `g % L.block` is the index `tid` of thread `g` in its thread block and `g / L.block` the
block; a *compute thread* has `tid < 128`. "Window offset `o`" is the byte `L.sharedBase + o`
of the block's shared memory. `bar0Before X (g, k)` is the number of `bar.sync 0` events of
thread `g` before position `k`: three in the conversion loop, five at the carry loads, six in
the tile loops, seven at the final stores. `swzAddr`, the element index, `carryConst`,
`laneOff`, `carrySite` are in `Defs.lean`.

## The four contracts

* `ConvRef` (Conversion phase, instructions 388 to 621, all threads): a conversion load reads
  the four bytes of an element `el` of the FP32 buffer, and the write that follows it is the
  2-byte write of the same element of `state_acc`; a write with three `bar.sync 0` before it is
  the event after a conversion load.
* `CarryRef` (CarryLoad phase, 622 to 1402, compute threads): the `j`-th carry load reads the
  four bytes at the swizzled address of the thread's base pointer plus the `j`-th constant; a
  thread at the `j`-th of these sites was at the first one `j` positions earlier.
* `FinalRef` (Epilogue phase, 3113 to 3835, compute threads): a write with seven `bar.sync 0`
  before it is at one of the 128 final store sites; the `j`-th of them writes four bytes at
  the address of the `j`-th carry; a thread at the `j`-th site was at the first one `j`
  positions earlier.
* `StoreRef` (Store phase, the store path 2945 to 3112 of the store leader): a write to global
  memory is the `(4 + i)`-th event after a state at the vector load 3020; at that state, the
  next twelve events are the four 4-byte reads of one 16-byte chunk of a live row of the
  output stage and the eight 2-byte stores of its eight outputs to `Params.outLoc`.

A fifth structure, `StoreCtl`, is the control half of the three families of stores of data
registers ("if the source converts to the store's width, the event is the write of its
bytes"), which the statements "the event is not undefined behaviour" need (`NoUb.lean`).

All four were tested on the simulator `Gen/simulate.py` (all 192 threads; sequences of 0, 5,
7, 16, 21, 37, 40 tokens; one to three heads; shared bases with bit 7 clear and set): the
addresses, the pairing of each load with its store, that the events of a group are consecutive,
and the numbers of `bar.sync 0`.

Every field speaks about a state the machine follows and an event that exists; none says that
an event is not undefined behaviour because of a data value, which is this layer's part (for
the stores, a field speaks about an event that *is* a write).

## The hypotheses from elsewhere

* `InitContent` (startup phase, with the tensor-load library): what the sixteen loads of the
  initial state write at each byte of the FP32 buffer, in the exact shape of the hypothesis
  `hic` of `UnionFacts.early_read`, with the content `initBuf`. `earlyRead` turns it and the
  protocol layer's contracts into `EarlyRead`: what a read of the buffer returns before the
  tile loop.
* `LeaderReads` (protocol layer and the value induction of the tile loop): what the store
  leader reads from the output buffers, with the protocol layer's content function
  `Protocol.outStage`. It is the premise of the field `elem` of `Protocol.OutContent`
  (`Proof/Protocol/ResultGlue.lean`) for every position; `StorePath.lean: out_elem` takes that
  premise itself, the statements of `NoUb.lean` take `LeaderReads`.
* `FinalCarries` (value induction of the tile loop): at the first final store, the carry
  registers of a compute thread hold the state after the last token.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before Bar loadLeader storeLeader UnionFacts
  LifeFacts LoadFacts StoreFacts StateFacts InitFacts BarFacts NoEvents Owners blockOf stageOf
  outByte outStage)

noncomputable section

/-! ## A. The conversion loop -/

/-- **From the reference layer of the Conversion phase.** The loop has ten `ld.b32` sites
(`load 21` to `load 30`); the `j`-th is followed by `cvt.rn.bf16.f32` and the `j`-th
`st.shared.b16` (`store 0` to `store 9`). -/
structure ConvRef (L : Launch) (X : Execution) : Prop where
  /-- **A conversion load and the store that follows it.** At the `j`-th load site the thread
  reads, with three `bar.sync 0` before it, the four bytes of the FP32 buffer at the swizzled
  address of an element `el`; and if its next event is a write, that write is the two bytes of
  element `el` of `state_acc`. -/
  load : ∀ g k d e, ∀ j : Fin 10, stateAt (code L) X g k = some (some d) →
    d.site = .load ⟨21 + j.val, by omega⟩ → X.get (g, k) = some e →
    ∃ el < 16384, ∃ a bs, e = ⟨d.site.pc, .rd a bs⟩ ∧ a.size = 4 ∧
      a.loc = ⟨.shared, g / L.block, swzAddr (L.sharedBase + 32768 + 4 * el)⟩ ∧
      bar0Before X (g, k) = 3 ∧
      ∀ pc' a' bs', X.get (g, k + 1) = some ⟨pc', .wr a' bs'⟩ →
        a'.size = 2 ∧ a'.loc = ⟨.shared, g / L.block, L.sharedBase + 2 * el⟩
  /-- **Where a conversion store is.** A write event with three `bar.sync 0` before it is the
  event after a state at a conversion load. -/
  store : ∀ g k pc a bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ → bar0Before X (g, k) = 3 →
    ∃ k0 d, ∃ j : Fin 10, k = k0 + 1 ∧ stateAt (code L) X g k0 = some (some d) ∧
      d.site = .load ⟨21 + j.val, by omega⟩

/-! ## B. The carry loads -/

/-- **From the reference layer of the CarryLoad phase.** The 128 loads are the sites
`carrySite 0` to `carrySite 127` (`load 31` to `load 158`); `carrySite 128` is the proxy fence
after them. -/
structure CarryRef (L : Launch) (X : Execution) : Prop where
  /-- **The `j`-th carry load**: a read, with at most five `bar.sync 0` before it, of the four
  bytes at the swizzled address of the thread's base pointer (`shared_mem + 4 * laneOff tid`)
  plus the constant of the instruction. -/
  load : ∀ g k d e, ∀ j : Fin 128, g % L.block < 128 → stateAt (code L) X g k = some (some d) →
    d.site = carrySite j.val → X.get (g, k) = some e →
    ∃ a bs, e = ⟨d.site.pc, .rd a bs⟩ ∧ a.size = 4 ∧
      a.loc = ⟨.shared, g / L.block,
        swzAddr (L.sharedBase + 4 * laneOff (g % L.block) + carryConst j.val)⟩ ∧
      bar0Before X (g, k) ≤ 5
  /-- **The carry loads are consecutive events.** A compute thread at the `j`-th of these
  sites (or, for `j = 128`, at the fence after them) before position `k` was at the first load
  before position `k - j`. -/
  first : ∀ g k d j, g % L.block < 128 → j ≤ 128 → k ≤ (X.tr g).length →
    stateAt (code L) X g k = some (some d) → d.site = carrySite j →
    j ≤ k ∧ ∃ d0, stateAt (code L) X g (k - j) = some (some d0) ∧ d0.site = carrySite 0

/-! ## C. The final stores -/

/-- The site of the `j`-th final store (`store 18` to `store 145`). -/
@[expose]
def finalSite (j : Fin 128) : Site := .store ⟨18 + j.val, by omega⟩

/-- **From the reference layer of the Epilogue phase.** -/
structure FinalRef (L : Launch) (X : Execution) : Prop where
  /-- **Where a final store is.** A write event with seven `bar.sync 0` before it is an event
  of a compute thread at one of the 128 final store sites. -/
  site : ∀ g k pc a bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ → bar0Before X (g, k) = 7 →
    g % L.block < 128 ∧
      ∃ d, ∃ j : Fin 128, stateAt (code L) X g k = some (some d) ∧ d.site = finalSite j
  /-- **The `j`-th final store**: when its event is a write, it writes the four bytes at the
  address of the `j`-th carry. -/
  store : ∀ g k d pc a bs, ∀ j : Fin 128, g % L.block < 128 →
    stateAt (code L) X g k = some (some d) → d.site = finalSite j →
    X.get (g, k) = some ⟨pc, .wr a bs⟩ →
    a.size = 4 ∧ a.loc = ⟨.shared, g / L.block,
      swzAddr (L.sharedBase + 4 * laneOff (g % L.block) + carryConst j.val)⟩
  /-- **The final stores are consecutive events.** A thread at the `j`-th final store before
  position `k` was at the first one before position `k - j`. -/
  first : ∀ g k d, ∀ j : Fin 128, k ≤ (X.tr g).length →
    stateAt (code L) X g k = some (some d) → d.site = finalSite j →
    j.val ≤ k ∧ ∃ d0, stateAt (code L) X g (k - j.val) = some (some d0) ∧ d0.site = finalSite 0

/-! ## D. The element stores of a partial tile -/

/-- The "full" mbarrier of the output stage of tile `t` in the thread block of `g`: the
compute threads arrive on it after their writes of the stage, the store leader polls it. -/
abbrev storeFullBar (L : Launch) (g t : ℕ) : Loc :=
  (Bar.storeFull ⟨t % 2, Nat.mod_lt _ (by decide)⟩).loc L (g / L.block)

/-- **From the reference layer of the Store phase**, for the path of a partial last tile: per
live row, sixteen times the vector load `ld.shared.v4.b32` at instruction 3020 (the site
`load 177`: four read events of four bytes) and eight `st.global.b16` (`store 10` to
`store 17`). -/
structure StoreRef (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- **Where an element store is.** A write to global memory by a thread is the
  `(4 + i)`-th event after a state at the vector load. -/
  elem : ∀ g k pc a bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ → a.loc.space = .global →
    ∃ k0 d0, ∃ i : Fin 8, k = k0 + 4 + i.val ∧ stateAt (code L) X g k0 = some (some d0) ∧
      d0.site = .load 177
  /-- **One chunk of a live row.** At the vector load, the thread is the store leader of its
  block and there are a tile `t`, a row `row` of it that is a token of the sequence, and a
  chunk `c` of eight value channels such that: the next four events, where they are reads, are
  the four 4-byte elements of the 16 bytes at offset `16 row + 256 c` of the output stage of
  the tile, each after `t / 2 + 1` successful polls of the stage's "full" mbarrier; and the
  eight events after them, where they are writes, are the 2-byte stores of the outputs of the
  channels `8 c` to `8 c + 7` of the token. -/
  chunk : ∀ g k d, stateAt (code L) X g k = some (some d) → d.site = .load 177 →
    g = storeLeader L (g / L.block) ∧
    ∃ t row c, row < 16 ∧ c < 16 ∧ 16 * t + row < P.length (seqOf P L g) ∧
      (∀ m < 4, ∀ pc a bs, X.get (g, k + m) = some ⟨pc, .rd a bs⟩ → a.size = 4 ∧
        a.loc = ⟨.shared, g / L.block,
          L.sharedBase + (86912 + 4096 * (t % 2) + (16 * row + 256 * c + 4 * m))⟩ ∧
        okPolls (storeFullBar L g t) ((X.tr g).take (k + m)) = t / 2 + 1) ∧
      ∀ i : Fin 8, ∀ pc a bs, X.get (g, k + 4 + i.val) = some ⟨pc, .wr a bs⟩ → a.size = 2 ∧
        ∃ v : Fin 128, v.val = 8 * c + i.val ∧
          a.loc = P.outLoc (seqOf P L g) (headOf P L g) (16 * t + row) v

/-! ## The control half of the stores -/

/-- The register that the `j`-th conversion store writes to memory. -/
@[expose]
def convReg (j : ℕ) : ℕ := if j < 10 then 96 + j else 0

/-- The register that the `i`-th element store of a partial tile writes to memory. -/
@[expose]
def elemReg (i : ℕ) : ℕ :=
  [112, 113, 110, 111, 108, 109, 106, 107].getD i 0

/-- **From the three phases with stores of data registers: the control half of the stores.**
A store event is a write of the stored form of its source register, or undefined behaviour;
the undefined behaviour comes from the address (no address, misaligned) or from the value (it
does not convert to the store's width). Each field says, for a followed state at a store site
with an event: *if the source converts, the event is the write of its bytes* (the phase proves
that the address is one and is aligned; `Lemmas/Flow/Step/ShapeClasses.lean: shape_stM`). For
the conversion stores and the element stores it also says where the state comes from (the
state form of `ConvRef.store` and `StoreRef.elem`: these locate write events only, and the
event here may be the undefined behaviour to exclude). With the value half of this layer (the
source holds a payload of the store's width), the event is a write: `NoUb.lean`. -/
structure StoreCtl (L : Launch) (X : Execution) : Prop where
  /-- A conversion store: its state follows a state at the conversion load of its pair; if
  the source converts to 16 bits, the event is the write of its bytes. -/
  conv : ∀ g k d e, ∀ j : Fin 10, stateAt (code L) X g k = some (some d) →
    d.site = .store ⟨j.val, by omega⟩ → X.get (g, k) = some e →
    (∃ k0 d0, k = k0 + 1 ∧ stateAt (code L) X g k0 = some (some d0) ∧
      d0.site = .load ⟨21 + j.val, by omega⟩) ∧
    ∀ v', storeValue 16 (d.x (convReg j.val)) = .ok v' → ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩
  /-- A final store: if the source converts to 32 bits, the event is the write of its bytes. -/
  final : ∀ g k d e, ∀ j : Fin 128, g % L.block < 128 →
    stateAt (code L) X g k = some (some d) → d.site = finalSite j → X.get (g, k) = some e →
    ∀ v', storeValue 32 (d.x (carryReg j.val)) = .ok v' → ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩
  /-- An element store of a partial tile: its state is `4 + i` positions after a state at the
  vector load; if the source converts to 16 bits, the event is the write of its bytes. -/
  elem : ∀ g k d e, ∀ i : Fin 8, stateAt (code L) X g k = some (some d) →
    d.site = .store ⟨10 + i.val, by omega⟩ → X.get (g, k) = some e →
    (∃ k0 d0, k = k0 + 4 + i.val ∧ stateAt (code L) X g k0 = some (some d0) ∧
      d0.site = .load 177) ∧
    ∀ v', storeValue 16 (d.x (elemReg i.val)) = .ok v' → ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩

/-! ## The hypotheses from the other layers -/

/-- **From the startup phase: the content of the sixteen loads of the initial state** of
block `c`, in the shape of the hypothesis `hic` of `UnionFacts.early_read`: every byte of the
FP32 buffer has a slot of one of the sixteen loads (the load with `q` earlier ones on the state
barrier) whose record, once the load has notified its barrier, holds the byte
`initBuf P L c o'`, which is defined. -/
@[expose]
def InitContent (P : Params) (L : Launch) (X : Execution) (c : ℕ) : Prop :=
  ∀ o', o' < 65536 → ∃ q < 16, ∃ x y z,
    ∀ i pci al sp, X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩ →
      sp.mbar = Bar.state.loc L c →
      ((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c)) = q →
      TensorCopy.writeLoc sp x y z = some ⟨.shared, c, L.sharedBase + (32768 + o')⟩ ∧
        ∀ rec, X.tensor (loadLeader L c, i) = some rec → rec.effects.notified = true →
          TensorCopy.writeByte rec x y z = initBuf P L c o' ∧ (initBuf P L c o').isSome

/-- **What a read of the FP32 buffer returns before the tile loop**: a read, with at most five
`bar.sync 0` before it, of bytes at the offset `o` of the buffer returns the content `initBuf`
of the buffer. This is the conclusion of `UnionFacts.early_read` for the content `initBuf`
(`earlyRead`). -/
@[expose]
def EarlyRead (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k pc a bs o, X.get (g, k) = some ⟨pc, .rd a bs⟩ → bar0Before X (g, k) ≤ 5 →
    a.loc = ⟨.shared, g / L.block, L.sharedBase + (32768 + o)⟩ → o + a.size ≤ 65536 →
    bs = (List.range a.size).map fun i => initBuf P L (g / L.block) (o + i)

/-- **`EarlyRead` from the protocol layer and the startup phase**: the read-back theorem
`UnionFacts.early_read`, with the contracts of the protocol layer and `InitContent` for every
block. -/
theorem earlyRead {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {T : ℕ → ℕ}
    {O : Owners} (U : UnionFacts L X T O) (hF : LifeFacts L X T) (hLd : LoadFacts L X)
    (hSt : StoreFacts L X) (hS : StateFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T)
    (hN : NoEvents kernel X) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hb : L.block = 192) (hg : SyncGuarded L kernel X) (hic : ∀ c, InitContent P L X c) :
    EarlyRead P L X :=
  fun _ _ _ _ _ o hrd hbar hloc hsz =>
    U.early_read hF hLd hSt hS hI hB hN hX hb hg hrd hbar o _ hloc hsz (hic _)

/-- **From the protocol layer and the value induction of the tile loop: what the store leader
reads from the output buffers.** A read event of the store leader of the block of sequence `s`
and head `h`, at the offset `off` of the output buffer of tile `b`, in rows that are tokens of
the sequence, after `b / 2 + 1` successful polls of the buffer's "full" mbarrier (it has polled
for tile `b` and has not released the buffer), returns the specified content
`Protocol.outStage` of the buffer: the bytes of the bfloat16 payloads of the outputs. This is
the premise of the field `elem` of `Protocol.OutContent` for every position; the assembly gets
it from the read-back `UnionFacts.leader_read` and `OutContent.stage`. -/
@[expose]
def LeaderReads (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {s h : ℕ}, s < P.sequences → h < P.heads →
    ∀ (j pcr : ℕ) (ar : Acc) (br : List (Option Byte)) (b off : ℕ),
      X.get (storeLeader L (blockOf P s h), j) = some ⟨pcr, .rd ar br⟩ →
      ar.loc = outByte L (blockOf P s h) (stageOf b).val off → off + ar.size ≤ 4096 →
      okPolls ((Bar.storeFull (stageOf b)).loc L (blockOf P s h))
        ((X.tr (storeLeader L (blockOf P s h))).take j) = b / 2 + 1 →
      (∀ n < ar.size, 16 * b + (off + n) % 256 / 16 < P.length s) →
        br = (List.range ar.size).map fun n => outStage P s h b (off + n)

/-- **From the value induction of the tile loop: the carries after the last tile.** At the
first final store, the 128 carry registers of a compute thread hold the binary32 payloads of
its entries of the state after the last token of the sequence (the initial state for an empty
sequence). -/
@[expose]
def FinalCarries (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g k d, g % L.block < 128 → stateAt (code L) X g k = some (some d) → d.site = finalSite 0 →
    CarriesHold (finalState P (g / L.block)) (g % L.block) d.x

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end

section

public section

/-!
# Tools for the values at the ends of the tile loop

What the four stretches share; nothing here names a site.

* **Bytes and values.** Four bytes of one binary32 payload load as that payload (`ldVal_f32`),
  four bytes of two bfloat16 payloads rebuild as their pair (`rebuild_pair`), and a payload of
  the store's width is stored as its own bytes (`storeValue_f32`, `storeValue_bf16`).
* **The bytes of a write event** (`store_bytes_direct` for `st.shared` / `st.global`,
  `store_bytes_generic` for a store through a generic pointer): at a followed state, a write
  event of a one-register store writes the bytes of the stored form of the value the machine
  holds for the source register. The proof reads the instruction's event template (the machine
  is sound, so the event was fired by it): the template is a write of those bytes or undefined
  behaviour, and the event is a write.
* **Along a trace** (`state_before`, `get_of_lt`, `next_some`): the states before a followed
  state are followed, the positions before an event have events, and a followed successor is
  the machine's `next`.
* **Read lists** (`range_map4`): the form in which the read-back theorems give four bytes.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Values.Ends
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution} {g : ℕ}

/-! ## Bytes and values -/

/-- A list of four entries given by index. -/
theorem range_map4 {α : Type} (f : ℕ → α) : (List.range 4).map f = [f 0, f 1, f 2, f 3] := rfl

/-- The four bytes of a binary32 payload, as a load returns them. -/
@[expose]
def f32Bytes (x : ℝ) : List (Option Byte) :=
  (List.range 4).map fun i => some ((Value.float .f32 x).byteAt i)

/-- **Four bytes of one binary32 payload load as the payload** (a 32-bit load without
extension). -/
theorem ldVal_f32 (x : ℝ) : ldVal .same 32 (f32Bytes x) = .ok (.float .f32 x) := by
  have h : f32Bytes x = (Value.float .f32 x).toBytes.map some := by
    simp [f32Bytes, Value.toBytes, Value.bytes, FloatFmt.bytes, List.range_succ]
  rw [ldVal, h, V5.Core.rebuild_scalar (by simp [Value.bytes, FloatFmt.bytes]) rfl]
  rfl

/-- **Four bytes of two bfloat16 payloads rebuild as their pair.** -/
theorem rebuild_pair (lo hi : ℝ) :
    rebuild 3 [some ((Value.float .bf16 lo).byteAt 0), some ((Value.float .bf16 lo).byteAt 1),
      some ((Value.float .bf16 hi).byteAt 0), some ((Value.float .bf16 hi).byteAt 1)] =
      .ok (WarpMatrix.bf16Pair lo hi) :=
  WarpMatrix.rebuild_bf16Pair lo hi

/-- A binary32 payload is stored by a 32-bit store as it is. -/
theorem storeValue_f32 (x : ℝ) : storeValue 32 (.float .f32 x) = .ok (.float .f32 x) :=
  storeValue_of_bytes rfl

/-- A bfloat16 payload is stored by a 16-bit store as it is. -/
theorem storeValue_bf16 (x : ℝ) : storeValue 16 (.float .bf16 x) = .ok (.float .bf16 x) :=
  storeValue_of_bytes rfl

/-- The bytes of a stored binary32 payload. -/
theorem toBytes_f32 (x : ℝ) : (Value.float .f32 x).toBytes =
    [(Value.float .f32 x).byteAt 0, (Value.float .f32 x).byteAt 1,
      (Value.float .f32 x).byteAt 2, (Value.float .f32 x).byteAt 3] := by
  simp [Value.toBytes, Value.bytes, FloatFmt.bytes, List.range_succ]

/-- The bytes of a stored bfloat16 payload. -/
theorem toBytes_bf16 (x : ℝ) : (Value.float .bf16 x).toBytes =
    [(Value.float .bf16 x).byteAt 0, (Value.float .bf16 x).byteAt 1] := by
  simp [Value.toBytes, Value.bytes, FloatFmt.bytes, List.range_succ]

/-! ## The bytes of a write event -/

/-- A write event fired by the template of a direct store of one register: its bytes are those
of the stored form of the register's value. -/
theorem wr_storeTmpl {pc pc' : ℕ} {t : TState} {sp : Space} {w base r : ℕ} {off : Int}
    {a : Acc} {bs : List Byte} {o : Option TState} {v : Value}
    (hf : Fires pc (storeTmpl L g t sp w base off [.reg r]) ⟨pc', .wr a bs⟩ o) (hs : t.sub = 0)
    (hv : t.regs r = some v) : ∃ v', storeValue w v = .ok v' ∧ bs = v'.toBytes := by
  cases hea : effAddr L g t sp base off with
  | error f =>
    simp only [storeTmpl, hea, bind, Except.bind, Fires] at hf
    cases hf.1
  | ok loc =>
    have hrv : readValue L g t w (.reg r) = .ok v := by
      simp [readValue, readReg, hv, pure, Except.pure]
    simp only [storeTmpl, hea, hs, elemAcc, bind, Except.bind] at hf
    split_ifs at hf
    · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
      cases hf.1
    · simp only [pure, Except.pure, List.getElem?_cons_zero, hrv] at hf
      split at hf
      · cases hf.1
      · rename_i v' hval
        cases hf.1
        exact ⟨v', hval, rfl⟩

/-- The same for a store through a generic pointer (the access template). -/
theorem wr_accessTmpl {pc pc' : ℕ} {t : TState} {ma : MemAccess} {r : ℕ} {a : Acc}
    {bs : List Byte} {o : Option TState} {v : Value}
    (hf : Fires pc (accessTmpl Assumptions.all L g t ma) ⟨pc', .wr a bs⟩ o)
    (hk : ma.kind = .store) (hsrcs : ma.srcs = [.reg r]) (hs : t.sub = 0)
    (hv : t.regs r = some v) :
    ∃ v', storeValue ma.elem.width v = .ok v' ∧ bs = v'.toBytes := by
  have hrv : readValue L g t ma.elem.width (.reg r) = .ok v := by
    simp [readValue, readReg, hv, pure, Except.pure]
  cases hacc : accessAcc L g t ma with
  | error f =>
    simp only [accessTmpl, hk, hacc, Fires] at hf
    cases hf.1
  | ok acc =>
    simp only [accessTmpl, hk, hacc, hsrcs, hs, List.getElem?_cons_zero, hrv, bind,
      Except.bind] at hf
    cases hsv : storeValue ma.elem.width v with
    | error f =>
      simp only [hsv, Fires] at hf
      cases hf.1
    | ok v' =>
      simp only [hsv, Fires] at hf
      cases hf.1
      exact ⟨v', rfl, rfl⟩

/-- **The bytes of a write event at a direct store site** (`st.shared`, `st.global`): the
stored form of the value the machine holds for the source register. `hT` is the instruction's
template (`memTmpl_direct_weakStore` on the decoded instruction). -/
theorem store_bytes_direct (F : Followed L mem0 X) {k pc : ℕ} {a : Acc} {bs : List Byte}
    {d : D} (he : X.get (g, k) = some ⟨pc, .wr a bs⟩)
    (hσ : stateAt (code L) X g k = some (some d)) {ins : Instr} {ma : MemAccess} {sp : Space}
    {w base r : ℕ} {off : Int} (hcode : kernel.code[d.site.pc]? = some ins)
    (hins : ins.op = .mem ma)
    (hT : ∀ t : TState, memTmpl Assumptions.all L g t ma = storeTmpl L g t sp w base off [.reg r])
    (hsub : d.site.sub = 0) (hlive : (Ref.live d.site.pc).contains r = true)
    (ho : isOpaque r = true) : ∃ v', storeValue w (d.x r) = .ok v' ∧ bs = v'.toBytes := by
  obtain ⟨t, ins', o, hat, -, hc', hf⟩ := fired_site F.sound F.consistent he hσ
  have hi : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  subst hi
  rw [hins] at hf
  have hE : eventTmpl Assumptions.all L g t (.mem ma) = memTmpl Assumptions.all L g t ma := rfl
  rw [hE, hT] at hf
  rw [← valueOf_opaque ho]
  exact wr_storeTmpl hf (hat.2.1.trans hsub)
    (holds_mem hat.2.2.2.2 (mem_factsFrom (by simpa using hlive)))

/-- **The bytes of a write event at a store through a generic pointer.** `hT` is the
instruction's template (`rfl` on the decoded instruction: it has no direct location rule). -/
theorem store_bytes_generic (F : Followed L mem0 X) {k pc : ℕ} {a : Acc} {bs : List Byte}
    {d : D} (he : X.get (g, k) = some ⟨pc, .wr a bs⟩)
    (hσ : stateAt (code L) X g k = some (some d)) {ins : Instr} {ma : MemAccess} {r : ℕ}
    (hcode : kernel.code[d.site.pc]? = some ins) (hins : ins.op = .mem ma)
    (hT : ∀ t : TState, memTmpl Assumptions.all L g t ma = accessTmpl Assumptions.all L g t ma)
    (hk : ma.kind = .store) (hsrcs : ma.srcs = [.reg r]) {w : ℕ} (hw : ma.elem.width = w)
    (hsub : d.site.sub = 0) (hlive : (Ref.live d.site.pc).contains r = true)
    (ho : isOpaque r = true) : ∃ v', storeValue w (d.x r) = .ok v' ∧ bs = v'.toBytes := by
  obtain ⟨t, ins', o, hat, -, hc', hf⟩ := fired_site F.sound F.consistent he hσ
  have hi : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  subst hi
  rw [hins] at hf
  have hE : eventTmpl Assumptions.all L g t (.mem ma) = memTmpl Assumptions.all L g t ma := rfl
  rw [hE, hT] at hf
  rw [← valueOf_opaque ho, ← hw]
  exact wr_accessTmpl hf hk hsrcs (hat.2.1.trans hsub)
    (holds_mem hat.2.2.2.2 (mem_factsFrom (by simpa using hlive)))

/-! ## Rewritten slots -/

/-- A read of slots of which one was rewritten. -/
theorem valueEx_one (x : ℕ → Value) (k : ℕ) (v : Value) (r : ℕ) :
    valueEx x [(k, v)] r = if r = k then v else x r := by
  by_cases h : r = k
  · simp [valueEx, List.lookup, h]
  · have hb : (r == k) = false := by simpa using h
    simp [valueEx, List.lookup, h, hb]

/-- A read at another register than the rewritten one. -/
theorem valueEx_ne {r k : ℕ} (h : r ≠ k) (x : ℕ → Value) (v : Value) :
    valueEx x [(k, v)] r = x r := by
  simp only [valueEx_one, h, ↓reduceIte]

/-- A read of slots of which one was rewritten, and then another one that is not read. -/
theorem valueEx_two {r k' : ℕ} (h : r ≠ k') (x : ℕ → Value) (k : ℕ) (v v' : Value) :
    valueEx (valueEx x [(k, v)]) [(k', v')] r = if r = k then v else x r := by
  rw [valueEx_ne h, valueEx_one]

/-! ## Along a trace -/

/-- A position before an event has an event. -/
theorem get_of_lt {k k' : ℕ} {e : Event} (he : X.get (g, k) = some e) (h : k' < k) :
    ∃ e', X.get (g, k') = some e' := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hk' : k' < (X.tr g).length := by omega
  exact ⟨(X.tr g)[k'], List.getElem?_eq_getElem hk'⟩

/-- A position below the length of the trace has an event. -/
theorem get_of_lt_length {k : ℕ} (h : k < (X.tr g).length) : ∃ e, X.get (g, k) = some e :=
  ⟨_, List.getElem?_eq_getElem h⟩

/-- The machine follows the thread before a followed state. -/
theorem state_before (F : Followed L mem0 X) (hg : g < L.threads) {k k' : ℕ} {d : D}
    (hσ : stateAt (code L) X g k = some (some d)) (h : k' ≤ k) :
    ∃ d', stateAt (code L) X g k' = some (some d') :=
  stateAt_live F.tracked hg hσ h

/-- The state after an event is the machine's successor of the state before it. -/
theorem stateAt_step {k : ℕ} {e : Event} {d : D} (he : X.get (g, k) = some e)
    (hσ : stateAt (code L) X g k = some (some d)) :
    stateAt (code L) X g (k + 1) = Thread.next L g d e := by
  rw [stateAt_succ (C := code L) he, hσ]
  rfl

/-- A followed successor is the machine's `next`. -/
theorem next_some {k : ℕ} {e : Event} {d d' : D} (he : X.get (g, k) = some e)
    (hσ : stateAt (code L) X g k = some (some d))
    (hσ' : stateAt (code L) X g (k + 1) = some (some d')) :
    Thread.next L g d e = some (some d') := by
  rw [← stateAt_step he hσ, hσ']

/-- A thread with an event is launched. -/
theorem lt_threads (F : Followed L mem0 X) {k : ℕ} {e : Event} (he : X.get (g, k) = some e) :
    g < L.threads :=
  lt_of_get F.consistent he

/-- The state before a write event (it is not undefined behaviour). -/
theorem state_of_wr (F : Followed L mem0 X) {k pc : ℕ} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) : ∃ d, stateAt (code L) X g k = some (some d) :=
  event_state F.sound F.consistent F.tracked he (by
    rintro pc' f h
    cases h)

/-- The number of `bar.sync 0` before a position does not decrease along the trace. -/
theorem bar0Before_mono {k k' : ℕ} (h : k ≤ k') :
    Protocol.bar0Before X (g, k) ≤ Protocol.bar0Before X (g, k') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  show ((X.tr g).take k).countP _ ≤ ((X.tr g).take (k + n)).countP _
  rw [List.take_add, List.countP_append]
  exact Nat.le_add_right _ _

end

end PTX.Kernels.FlashKdaFwd.Proof.Values.Ends

end
end
