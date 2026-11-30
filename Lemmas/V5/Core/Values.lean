-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Exec
public import Core.Async.Tensor.TensorThread
public import Core.Thread.Local

@[expose] public section

/-! # Self-contained V5 Value, Pointer, Store-Byte, and Tensor-Coordinate Helpers

Consolidates scalar constructors (`b32`, `b64`, `s32`, `f32`), `truncBits` normalization,
float/byte rebuilding, shared/global/local/param pointer & address offset lemmas,
vector-store byte extraction (`fires_stv32_bytes`), and tensor-copy coordinate extraction
(`fires_cpTensor_origin2`) directly on top of `Core/` with zero `Lemmas.Flow` imports. -/

namespace PTX.V5.Core
open PTX

noncomputable section

/-! ## 1. Scalar Constructors and Bit/Truncation Lemmas -/

def b32 (n : Nat) : Value := .bits 32 (BitVec.ofNat 64 n)
def b64 (n : Nat) : Value := .bits 64 (BitVec.ofNat 64 n)
def s32 (z : Int) : Value := .bits 32 (truncBits 32 (BitVec.ofInt 64 z))
def f32 (v : ℝ) : Value := .float .f32 v
abbrev fl (v : ℝ) : Value := f32 v

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem truncBits_idem (w : Nat) (b : BitVec 64) : truncBits w (truncBits w b) = truncBits w b := by
  unfold truncBits
  congr 1
  have h1 : b.toNat % 2 ^ w < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_mod]

theorem truncBits_ofNat {w n : Nat} (hn : n < 2 ^ w) (hw : w ≤ 64) :
    truncBits w (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  have h64 : n < 2 ^ 64 := lt_of_lt_of_le hn hpow
  unfold truncBits
  rw [toNat_ofNat_lt h64, Nat.mod_eq_of_lt hn]

theorem truncBits_64 (b : BitVec 64) : truncBits 64 b = b := by
  apply BitVec.eq_of_toNat_eq
  unfold truncBits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt b.isLt]

/-- A 32-bit value below `2 ^ 31` reads back as itself when interpreted as signed. -/
theorem toInt_ofNat_lt32 {v : Nat} (h : v < 2 ^ 31) : (BitVec.ofNat 32 v).toInt = v := by
  rw [BitVec.toInt_ofNat', Int.bmod_def]
  have h1 : ((v : Int) % (2 ^ 32 : Nat)) = v := by
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  push_cast at h1 ⊢
  rw [h1]
  split_ifs with h2
  · rfl
  · exfalso; omega

theorem readBits_b32 {L : Launch} {g : Nat} {t : TState} {r a : Nat}
    (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) :
    readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 a) := by
  simp only [readBits, readReg, h, b32, bind, Except.bind, pure, Except.pure,
    truncBits_ofNat ha (by decide)]

theorem readBits_b64 {L : Launch} {g : Nat} {t : TState} {r a : Nat}
    (h : t.regs r = some (b64 a)) (ha : a < 2 ^ 64) :
    readBits L g t 64 (.reg r) = .ok (BitVec.ofNat 64 a) := by
  simp only [readBits, readReg, h, b64, bind, Except.bind, pure, Except.pure,
    truncBits_ofNat ha (by decide)]

theorem readBits_imm {L : Launch} {g : Nat} {t : TState} {n : Nat} (hn : n < 2 ^ 32) :
    readBits L g t 32 (.imm n) = .ok (BitVec.ofNat 64 n) := by
  have h64 : n < 18446744073709551616 := by omega
  have h32 : n < 4294967296 := by simpa using hn
  simp only [readBits, truncBits, pure, Except.pure]
  congr 2
  rw [show (BitVec.ofInt 64 (n : Int)) = BitVec.ofNat 64 n from by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h64]]
  simp [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32]

theorem readBits_imm32 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm 32) = .ok (BitVec.ofNat 64 32) := rfl

/-! ## 2. Float & Byte-Rebuilding Lemmas -/

theorem fl_byte (y : ℝ) {k : Nat} (hk : k < 4) : (f32 y).toBytes[k]? = some (f32 y, k) := by
  rw [Value.toBytes, show (f32 y).bytes = 4 from rfl]
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some]
  rfl

theorem valFloat_fl (y : ℝ) : valFloat .f32 (f32 y) = .ok y := rfl

/-- The bit pattern `0f00000000` read as `f32` is `0`. -/
theorem valFloat_z0 : valFloat .f32 (b32 0) = .ok 0 := by
  have h : FloatFmt.f32.layout.decode 0 = some (.zero false) := by
    simp [FloatFmt.layout, Layout.decode, Layout.fieldVal]
  have hc : classify .f32 (b32 0) = .ok (.zero false) := by
    simpa [b32, FloatFmt.bytes] using classify_bits (fmt := .f32) (by norm_num) h
  rw [valFloat_of_classify (fmt := .f32) (v := b32 0) (x := .zero false)
    (by intro f y hh; cases hh) hc]
  simp [FVal.finite, pure, Except.pure]

/-- The bytes of one stored scalar read back give that scalar. -/
theorem rebuild_scalar {v : Value} (hv : 0 < v.bytes) (hs : v.byteAt 0 = (v, 0)) :
    rebuild 3 (v.toBytes.map some) = .ok v := by
  obtain ⟨n, hn⟩ : ∃ n, v.bytes = n + 1 := ⟨v.bytes - 1, by omega⟩
  have e : v.toBytes.map some =
      some (v, 0) :: (List.range n).map (fun k => some (v.byteAt (k + 1))) := by
    simp [Value.toBytes, hn, List.range_succ_eq_map, hs]
  rw [e]
  simp only [rebuild]
  rw [ite_eq_left ⟨by simp [hn], e.symm⟩]
  rfl

/-- The bytes of a 32-bit integer rebuild to it. -/
theorem rebuild_b32 (x : Nat) : rebuild 3 ((b32 x).toBytes.map some) = .ok (b32 x) :=
  rebuild_scalar (v := b32 x) (by simp [b32, Value.bytes]) rfl

theorem rebuildBits_bytes {bs : List (Option Byte)} {w : Value} (h : rebuildBits bs = some w) :
    w.bytes = bs.length := by
  unfold rebuildBits at h
  split at h
  · rename_i h1
    cases hx : littleEndianBits bs with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      rcases h1 with h1 | h1 | h1 | h1 <;> simp [Value.bytes, h1]
  · split at h
    · rename_i h1
      cases hx : littleEndianBits bs with
      | none => simp [hx] at h
      | some x =>
        simp only [hx, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp [Value.bytes, h1]
    · simp at h

private theorem halves_ok_bytes {f : Nat} {bs : List (Option Byte)} {v : Value}
    (h : rebuild.halves f bs = .ok v)
    (ih : ∀ (cs : List (Option Byte)) (w : Value), rebuild f cs = .ok w → w.bytes = cs.length) :
    v.bytes = bs.length := by
  unfold rebuild.halves at h
  split at h
  · simp at h
  · split at h
    · cases hb : rebuildBits bs with
      | none => simp [hb] at h
      | some w =>
        simp only [hb, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact rebuildBits_bytes hb
    · simp only [bind, Except.bind] at h
      split at h
      · simp at h
      · rename_i lo hlo
        split at h
        · simp at h
        · rename_i hi hhi
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have h1 : lo.bytes = (bs.take (bs.length / 2)).length := ih _ _ hlo
          have h2 : hi.bytes = (bs.drop (bs.length / 2)).length := ih _ _ hhi
          have h3 := List.length_take (l := bs) (i := bs.length / 2)
          have h4 := List.length_drop (l := bs) (i := bs.length / 2)
          simp only [Value.bytes]
          omega

theorem rebuild_bytes_eq_length : ∀ (f : Nat) (bs : List (Option Byte)) (v : Value),
    rebuild f bs = .ok v → v.bytes = bs.length
  | 0, bs, v, h => by simp [rebuild] at h
  | f + 1, bs, v, h => by
    have ih : ∀ (cs : List (Option Byte)) (w : Value), rebuild f cs = .ok w → w.bytes = cs.length :=
      fun cs w hw => rebuild_bytes_eq_length f cs w hw
    cases bs with
    | nil => simp only [rebuild] at h; exact halves_ok_bytes h ih
    | cons b rest =>
      cases b with
      | none => simp only [rebuild] at h; exact halves_ok_bytes h ih
      | some p =>
        obtain ⟨val, k⟩ := p
        cases k with
        | zero =>
          simp only [rebuild] at h
          split at h
          · rename_i hc
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact hc.1
          · exact halves_ok_bytes h ih
        | succ k => simp only [rebuild] at h; exact halves_ok_bytes h ih

theorem rebuild_bytes_of_length {bs : List (Option Byte)} {v : Value}
    (h : rebuild 3 bs = .ok v) (hl : bs.length = 4) : v.bytes = 4 := by
  rw [rebuild_bytes_eq_length 3 bs v h, hl]

/-! ## 3. Effective Addresses and Pointer Offset Lemmas -/

section Addresses
variable {L : Launch} {g : Nat} {t : TState}

theorem elemAcc_ok {loc : Loc} {n count j : Nat} (hn : 0 < n) (hal : loc.addr % (n * count) = 0) :
    elemAcc loc n count j = .ok { loc := loc.at (n * j), size := n, elem := j } := by
  unfold elemAcc
  rw [ite_eq_right (by omega)]
  rfl

theorem effAddr_global {r a : Nat} (h : t.regs r = some (b64 a)) (ha : a < 2 ^ 64) :
    effAddr L g t .global r 0 = .ok ⟨.global, 0, a⟩ := by
  have : a < 18446744073709551616 := by simpa using ha
  simp [effAddr, readBits, readReg, h, b64, truncBits, bind, Except.bind, pure, Except.pure,
    Nat.mod_eq_of_lt this]

theorem effAddr_global_off {r a k : Nat} (h : t.regs r = some (b64 a)) (ha : a + k < 2 ^ 64) :
    effAddr L g t .global r k = .ok ⟨.global, 0, a + k⟩ := by
  have h1 : a < 2 ^ 64 := by omega
  have h2 : k < 2 ^ 64 := by omega
  have hbv : BitVec.ofNat 64 a + BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 (a + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  simp only [effAddr, readBits_b64 h h1, bind, Except.bind, pure, Except.pure, hbv,
    toNat_ofNat_lt ha]

theorem sharedEffAddr_b32 {cluster : Bool} {r a : Nat} (h : t.regs r = some (b32 a))
    (ha : a < 2 ^ 32) :
    sharedEffAddr L g t cluster r 0 = .ok ⟨.shared, g / L.block, a⟩ := by
  have h64 : a < 2 ^ 64 := by omega
  simp only [sharedEffAddr, readReg, h, b32, readBits, bind, Except.bind, pure, Except.pure,
    truncBits_ofNat ha (by decide)]
  simp [truncBits_ofNat ha (by decide), toNat_ofNat_lt h64]

theorem sharedEffAddr_b32_off {cluster : Bool} {r a k : Nat} (h : t.regs r = some (b32 a))
    (ha : a + k < 2 ^ 32) :
    sharedEffAddr L g t cluster r k = .ok ⟨.shared, g / L.block, a + k⟩ := by
  have ha32 : a < 2 ^ 32 := by omega
  have h64 : a + k < 2 ^ 64 := by omega
  have hbv : BitVec.ofNat 64 a + BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 (a + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  simp only [sharedEffAddr, readReg, h, b32, readBits, bind, Except.bind, pure, Except.pure,
    truncBits_ofNat ha32 (by decide), hbv, truncBits_ofNat ha (by decide), toNat_ofNat_lt h64]

theorem effAddr_b32 {r a : Nat} (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) :
    effAddr L g t .shared r 0 = .ok ⟨.shared, g / L.block, a⟩ :=
  sharedEffAddr_b32 h ha

theorem effAddr_shared_off {r a k : Nat} (h : t.regs r = some (b32 a)) (ha : a + k < 2 ^ 32) :
    effAddr L g t .shared r k = .ok ⟨.shared, g / L.block, a + k⟩ :=
  sharedEffAddr_b32_off h ha

theorem mbarLoc_b32 {r a : Nat} (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 8 = 0) :
    mbarLoc L g t r 0 = .ok ⟨.shared, g / L.block, a⟩ := by
  simp only [mbarLoc, effAddr_b32 h ha, bind, Except.bind, hal, ↓reduceIte, pure, Except.pure]

theorem mbarClusterLoc_b32 {r a : Nat} (h : t.regs r = some (b32 a)) (ha : a < 2 ^ 32)
    (hal : a % 8 = 0) :
    mbarClusterLoc L g t r 0 = .ok ⟨.shared, g / L.block, a⟩ := by
  simp only [mbarClusterLoc, sharedEffAddr_b32 h ha, bind, Except.bind, hal, ↓reduceIte, pure,
    Except.pure]

theorem readSharedAddress_b32 {r x : Nat} (hg : g < L.threads) (hcta : g / L.block < L.grid)
    (hx : x < 2 ^ 32) (hr : t.regs r = some (b32 x)) :
    readSharedAddress L g t 32 false true (.reg r) = .ok ⟨.shared, g / L.block, x⟩ := by
  have h64 : x < 2 ^ 64 := by omega
  have h32 : x < 4294967296 := hx
  simp [readSharedAddress, readValue, readReg, hr, b32, truncBits_ofNat hx (by decide),
    toNat_ofNat_lt h64, hg, hcta, h32, bind, Except.bind, pure, Except.pure]

/-- Adding a non-negative immediate to a 32-bit symbolic shared pointer. -/
theorem execLocal_add_sharedPtr {d r i c a k : Nat} {ik : IType}
    (hr : t.regs r = some (.ptr 32 false (.shared i c) (BitVec.ofNat 64 a)))
    (ha : a + k < 2 ^ 32) (hk : k < 2 ^ 31) (hik : ik ≠ .b := by decide) :
    execLocal L g t (.int ⟨.add, .int ik 32, false, [some d], [.reg r, .imm k]⟩) =
      .ok (next (setReg t d (.ptr 32 false (.shared i c) (BitVec.ofNat 64 (a + k))))) := by
  have hka : (BitVec.ofNat 64 a).toNat = a := toNat_ofNat_lt (by omega)
  have hs : toSigned 32 (truncBits 32 (BitVec.ofInt 64 (k : Int))) = k := by
    unfold toSigned
    simp only [BitVec.toNat_ofNat, truncBits, BitVec.toNat_ofInt]
    split_ifs <;> omega
  have hv : BitVec.ofInt 64 ((a : Int) + k) = BitVec.ofNat 64 (a + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [execLocal_int (by cases ik <;> first | rfl | exact absurd rfl hik)]
  simp only [execInt, DType.width, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  have hp : decide (a < 2 ^ 32) = true := by simp; omega
  have hlo : (0 : Int) ≤ (a : Int) + k := by omega
  have hhi : (a : Int) + k < 2 ^ 32 := by omega
  simp only [readBits, offsetPointer, hka, hs, hv, hp, hlo, hhi, bind, Except.bind, pure,
    Except.pure]
  simp

/-- Adding a non-negative immediate to a symbolic `.local` pointer. -/
theorem execLocal_add_localPtr {w d r owner a k : Nat} {gen : Bool} {ik : IType}
    (hw : w = 32 ∨ w = 64)
    (hr : t.regs r = some (.ptr w gen (.local owner) (BitVec.ofNat 64 a)))
    (ha : a + k < 2 ^ 32) (hk : k < 2 ^ 31) (hik : ik ≠ .b := by decide) :
    execLocal L g t (.int ⟨.add, .int ik w, false, [some d], [.reg r, .imm k]⟩) =
      .ok (next (setReg t d (.ptr w gen (.local owner) (BitVec.ofNat 64 (a + k))))) := by
  have hka : (BitVec.ofNat 64 a).toNat = a := toNat_ofNat_lt (by omega)
  have hs : toSigned w (truncBits w (BitVec.ofInt 64 (k : Int))) = k := by
    rcases hw with rfl | rfl <;> (
      unfold toSigned
      simp only [BitVec.toNat_ofNat, truncBits, BitVec.toNat_ofInt]
      split_ifs <;> omega)
  have hv : BitVec.ofInt 64 ((a : Int) + k) = BitVec.ofNat 64 (a + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [execLocal_int (by
    rcases hw with rfl | rfl <;> cases ik <;> first | rfl | exact absurd rfl hik)]
  simp only [execInt, DType.width, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  have hlo : (0 : Int) ≤ (a : Int) + k := by omega
  have hhi : (a : Int) + k < 2 ^ 32 := by omega
  simp only [readBits, offsetPointer, hka, hs, hv, hw, hlo, hhi, bind, Except.bind, pure,
    Except.pure]
  simp

/-- Adding a non-negative immediate to a 64-bit global address register (`b64`). -/
theorem execLocal_add_globalPtr {d r a k : Nat} {ik : IType}
    (hr : t.regs r = some (b64 a)) (ha : a + k < 2 ^ 64) (hik : ik ≠ .b := by decide) :
    execLocal L g t (.int ⟨.add, .int ik 64, false, [some d], [.reg r, .imm k]⟩) =
      .ok (next (setReg t d (b64 (a + k)))) := by
  have ha64 : a < 2 ^ 64 := by omega
  have hbv : truncBits 64 (BitVec.ofNat 64 a + truncBits 64 (BitVec.ofInt 64 (k : Int))) =
      BitVec.ofNat 64 (a + k) := by
    rw [truncBits_64, truncBits_64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  rw [execLocal_int (by cases ik <;> first | rfl | exact absurd rfl hik)]
  simp only [execInt, DType.width, readValue, readReg, hr, b64, readBits,
    truncBits_ofNat ha64 (by decide), hbv, bind, Except.bind, pure, Except.pure]

/-- `accessLoc` for a `.local` access with a 32-bit register base and zero offset. -/
theorem accessLoc_local_b32 {a : MemAccess} {r addr : Nat}
    (hsp : a.space = some .local) (hbase : a.addr.base = .reg r 32) (hoff : a.addr.off = 0)
    (hr : t.regs r = some (b32 addr)) (haddr : addr < 2 ^ 32) :
    accessLoc L g t a = .ok ⟨.local, g, addr⟩ := by
  have h64 : addr < 2 ^ 64 := by omega
  simp only [accessLoc, hsp, hbase, hoff, readBits_b32 hr haddr, wrapAddr, bind, Except.bind,
    pure, Except.pure]
  simp [truncBits_ofNat haddr (by decide), toNat_ofNat_lt h64]

/-- `accessLoc` for a `.local` symbol with a non-negative offset. -/
theorem accessLoc_local_sym {a : MemAccess} {symOff : Nat}
    (hsp : a.space = some .local) (hbase : a.addr.base = .localSym symOff)
    (hoff : 0 ≤ ((L.localBase + symOff : Nat) : Int) + a.addr.off) :
    accessLoc L g t a =
      .ok ⟨.local, g, (((L.localBase + symOff : Nat) : Int) + a.addr.off).toNat⟩ := by
  have hoff' : 0 ≤ (L.localBase : Int) + (symOff : Int) + a.addr.off := by
    simpa [Nat.cast_add] using hoff
  simp only [accessLoc, hsp, hbase, absLoc, hoff', ↓reduceIte, pure, Except.pure, Nat.cast_add]

end Addresses

/-! ## 4. Store-Byte Extraction (`StoreBytes`) -/

/-- Element `t.sub` of a 32-bit shared vector store writes the bytes of its source register's
value (after `storeValue`). -/
theorem fires_stv32_bytes {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {base a : Nat}
    {srcs : List Opnd} {pc : Nat} {e : Event} {o : Option TState} {r : Nat} {v : Value}
    {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) (hs : srcs[t.sub]? = some (.reg r))
    (hv : t.regs r = some v)
    (hn : srcs.length = 1 ∨ srcs.length = 2 ∨ srcs.length = 4)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := srcs.length, addr := ⟨.reg base 32, 0⟩, srcs := srcs })) e o) :
    ∀ acc bs, e.kind = .wr acc bs → ∃ v', storeValue 32 v = .ok v' ∧ bs = v'.toBytes := by
  intro acc bs hk
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik 32, vec := srcs.length,
                                addr := ⟨.reg base 32, 0⟩, srcs := srcs } =
      some .threadAccess := by
    rcases hn with h | h | h <;> cases ik <;> simp [MemAccess.rule, memTypeOk, DType.width, h]
  have hmem : eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := srcs.length, addr := ⟨.reg base 32, 0⟩, srcs := srcs }) =
      storeTmpl L g t .shared 32 base 0 srcs := by
    simp only [eventTmpl, memTmpl, hrule, DType.width]
    rfl
  rw [hmem] at hf
  simp only [storeTmpl, effAddr_b32 hr ha, bind, Except.bind] at hf
  cases hea : elemAcc ⟨.shared, g / L.block, a⟩ 4 srcs.length t.sub with
  | error f =>
    simp only [hea, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok a' =>
    simp only [hea, hs, readValue, readReg, hv, pure, Except.pure] at hf
    rcases hsv : storeValue 32 v with f | v' <;> simp only [hsv] at hf
    · simp only [Fires] at hf
      rw [hf.1] at hk
      cases hk
    · simp only [Fires] at hf
      rw [hf.1] at hk
      cases hk
      exact ⟨v', rfl, rfl⟩

/-! ## 5. Tensor-Copy Coordinates (`TensorCoords`) -/

/-- A unicast `cpTensor` template is either `.ub f` or `.tensorIssue a s (next t)`. -/
theorem tensorTmpl_cpTensor_unicast {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} :
    (∃ f, tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm) = .ub f) ∨
      ∃ a s, tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm) =
        .tensorIssue a s (next t) := by
  unfold tensorTmpl
  simp only [cachePolicyRead, ofExec, bind, Except.bind, pure, Except.pure]
  cases tensorLoadCopy L g t ca grp dst off map cs mb moff lm with
  | error f => exact .inl ⟨f, rfl⟩
  | ok pair =>
    rcases pair with ⟨a, s⟩
    by_cases hrt : TensorRoute L (g / L.block) s.clusterAddress s.group s.sharedBase s.mbar
    · exact .inr ⟨a, s, by simp [hrt]⟩
    · exact .inl ⟨.badValue, by simp [hrt, throw, throwThe, MonadExceptOf.throw]⟩

/-- A unicast `cpTensor` template that produces `.tensorIssue a s (next t)` came from
`tensorLoadCopy = .ok (a, s)`. -/
theorem tensorTmpl_unicast_issue {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode}
    {a : Nat} {s : TensorCopy.Spec}
    (h : tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm) =
      .tensorIssue a s (next t)) :
    tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s) := by
  unfold tensorTmpl at h
  simp only [cachePolicyRead, ofExec, bind, Except.bind, pure, Except.pure] at h
  cases hc : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with
  | error f => simp [hc] at h
  | ok pair =>
    rcases pair with ⟨a', s'⟩
    simp only [hc] at h
    by_cases hrt : TensorRoute L (g / L.block) s'.clusterAddress s'.group s'.sharedBase s'.mbar
    · simp only [hrt, ↓reduceIte] at h
      cases h
      rfl
    · simp [hrt, throw, throwThe, MonadExceptOf.throw] at h

/-- A unicast two-coordinate tensor load whose coordinate registers hold 32-bit values below
`2 ^ 31` has those values as its box's origin. -/
theorem fires_cpTensor_origin2 {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {grp : Bool} {dst mb r0 r1 : Nat} {off moff : Int} {map : Opnd} {lm : TensorMode}
    {pc : Nat} {e : Event} {v0 v1 : Nat}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor true grp dst off map [.reg r0, .reg r1] mb moff
      none lm)) e (some u))
    (h0 : t.regs r0 = some (b32 v0)) (h1 : t.regs r1 = some (b32 v1)) (hv0 : v0 < 2 ^ 31)
    (hv1 : v1 < 2 ^ 31) :
    ∀ a s, e.kind = .tensorIssue a s → ∀ i : Fin (s.outer + 1),
      s.origin i = if i.val = 0 then (v0 : Int) else if i.val = 1 then (v1 : Int) else 0 := by
  intro a s hk
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor true grp dst off map [.reg r0, .reg r1] mb moff
      none lm)) e (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := grp)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := [.reg r0, .reg r1])
    (lm := lm) with ⟨f, hT⟩ | ⟨a', s', hT⟩
  · rw [hT] at hf'
    simp [Fires] at hf'
  · rw [hT] at hf'
    obtain ⟨rfl, -⟩ := hf'
    have hcopy := tensorTmpl_unicast_issue hT
    simp only [Kind.tensorIssue.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    unfold tensorLoadCopy at hcopy
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      List.mapM_cons, List.mapM_nil, readBits_b32 h0 (by omega),
      readBits_b32 h1 (by omega)] at hcopy
    rcases hm : tensorMap L g t map [.reg r0, .reg r1] lm with f | ⟨a'', outer, d⟩ <;>
      rw [hm] at hcopy
    · cases hcopy
    rcases hd : sharedEffAddr L g t true dst off with f | dl <;> simp only [hd] at hcopy
    · cases hcopy
    all_goals repeat' (split at hcopy <;> (try (cases hcopy; done)))
    all_goals cases hcopy
    all_goals intro i
    all_goals rcases i with ⟨_ | _ | i, hi⟩
    all_goals simp
    all_goals first
      | (rw [Nat.mod_eq_of_lt (by omega)]; exact toInt_ofNat_lt32 hv0)
      | (rw [Nat.mod_eq_of_lt (by omega)]; exact toInt_ofNat_lt32 hv1)

end

end PTX.V5.Core
