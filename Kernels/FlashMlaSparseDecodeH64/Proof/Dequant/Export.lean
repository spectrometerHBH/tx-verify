-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard6
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Continuations
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
import Lemmas.Exec.Order.WaitOrderEnables

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

section

-- domain: consistent
public section

/-! # Warpgroup 2's lane constants and the chunk store's location

The lane registers `%r58`, `%r59`, `%r60` as numbers (`lane_tab`, evaluated for the 384 thread
indices) and the chunk store's location (`store_loc`: `dequant b`'s chunk `dqChunk i r s`, `i` the
lane's index in its warpgroup), shared by `Dequant/Export/Mem.lean` and the chunk walk. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MemRow Dequant
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

namespace Dequant

/-- `%r58`, `%r59`, `%r60` of the thread index word `x`. -/
@[expose]
def f58 (x : BitVec 64) : BitVec 64 :=
  or32 (or32 (andi (shl (shru (andi x 127) 3) 7) 896) (andi (shl x 4) 1024))
    (shl (xor32 (andi (shru (andi x 127) 3) 7) (andi x 7)) 4)
@[expose]
def f59 (x : BitVec 64) : BitVec 64 := shl (andi x 7) 3
@[expose]
def f60 (x : BitVec 64) : BitVec 64 := mul32 (shru (andi x 127) 3) (i32 576)

theorem lane_tab : ∀ t < 384, (f58 (BitVec.ofNat 64 t)).toNat = dqCol (t % 128) ∧
    (f59 (BitVec.ofNat 64 t)).toNat = t % 8 * 8 ∧
    (f60 (BitVec.ofNat 64 t)).toNat = t % 128 / 8 * 576 := by
  decide +kernel

theorem tid_lt (g : Nat) : g % 384 < 384 := Nat.mod_lt _ (by decide)

/-- `%r58` as a number. -/
theorem r58_eq (hp : Pre P L m) (g : Nat) :
    Control.r58W L g = BitVec.ofNat 64 (dqCol (g % 128)) := by
  obtain ⟨h, -, -⟩ := lane_tab (g % 384) (tid_lt g)
  have hc := (dqCol_table (g % 128) (Nat.mod_lt _ (by decide))).2.1
  apply BitVec.eq_of_toNat_eq
  rw [show Control.r58W L g = f58 (tw L g) from rfl, tw, tidOf_eq hp, h,
    Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 384), BitVec.toNat_ofNat]
  omega

/-- **The chunk store's location**: chunk `(r, s)` of the lane in `dequant b`. -/
theorem store_loc (hp : Pre P L m) (g : Nat) (b : Bool) (r : Fin 4) (s : Fin 8) :
    smLoc L g (chunkW L g b r s) 0 =
      wsLoc L (g / L.block) ((Region.dequant (slotF b)).lo + dqChunk (g % 128) r s) := by
  have h3 := sharedBase_lt hp
  have hc := (dqCol_table (g % 128) (Nat.mod_lt _ (by decide))).2.1
  have hr := r.isLt
  have hs := s.isLt
  have hsel : Word.sel (Control.s0 b) (sbw L) (addi (sbw L) 65536) =
      bif b then addi (sbw L) 65536 else sbw L := by cases b <;> rfl
  unfold chunkW Control.r2014W
  rw [r58_eq hp, hsel]
  cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> split_ifs <;>
    simp only [smLoc, wsLoc, add32, addi, r32, i32, sbw, slotF,
      truncBits, Region.lo, dqChunk, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
      Loc.mk.injEq, true_and, ↓reduceIte, Bool.false_eq_true] <;> simp <;> omega

end Dequant

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The locations of warpgroup 2's shared reads

`scale_loc`, `rawRd_loc`: the location of a scale element and of a raw word as the workspace's
byte (`wsLoc`), from the lane's offsets (`r59`, `r60`) and the slot's raw buffer. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MemRow Dequant
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

namespace Dequant

theorem r60_eq (hp : Pre P L m) (g : Nat) :
    Control.r60W L g = BitVec.ofNat 64 (g % 128 / 8 * 576) := by
  obtain ⟨-, -, h⟩ := lane_tab (g % 384) (tid_lt g)
  apply BitVec.eq_of_toNat_eq
  rw [show Control.r60W L g = f60 (tw L g) from rfl, tw, tidOf_eq hp, h,
    Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 384), BitVec.toNat_ofNat]
  omega

theorem r59_eq (hp : Pre P L m) (g : Nat) :
    Control.r59W L g = BitVec.ofNat 64 (g % 8 * 8) := by
  obtain ⟨-, h, -⟩ := lane_tab (g % 384) (tid_lt g)
  apply BitVec.eq_of_toNat_eq
  rw [show Control.r59W L g = f59 (tw L g) from rfl, tw, tidOf_eq hp, h,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 384), BitVec.toNat_ofNat]
  omega

theorem raw_sel (b : Bool) :
    Word.sel (Control.s0 b) (addi (sbw L) 131072) (addi (sbw L) 167936) =
      bif b then addi (sbw L) 167936 else addi (sbw L) 131072 := by cases b <;> rfl

/-- A word `c` above the raw buffer at `base` plus `off` is the workspace's byte
`base + c + off`. -/
theorem raw_addr' (hp : Pre P L m) (g : Nat) {base c off : Nat} (hb : base ≤ 167936)
    (hc : c + off < 36864) :
    smLoc L g (add32 (addi (sbw L) (Int.ofNat base)) (BitVec.ofNat 64 c)) (Int.ofNat off) =
      wsLoc L (g / L.block) (base + c + off) := by
  have h3 := sharedBase_lt hp
  simp only [smLoc, wsLoc, add32, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  simp
  omega

/-- A word `c` above a raw buffer's base plus `off` is that buffer's byte `c + off`. -/
theorem raw_addr (hp : Pre P L m) (g : Nat) (b : Bool) {c off : Nat}
    (hc : c + off < 36864) :
    smLoc L g (add32 (bif b then addi (sbw L) 167936 else addi (sbw L) 131072)
      (BitVec.ofNat 64 c)) (Int.ofNat off) =
      wsLoc L (g / L.block) ((Region.raw (slotF b)).lo + c + off) := by
  cases b
  · exact raw_addr' hp g (base := 131072) (by decide) hc
  · exact raw_addr' hp g (base := 167936) (by decide) hc

/-- **The scale read's location**: element `j` of row `r`'s scale vector in `raw b`. -/
theorem scale_loc (hp : Pre P L m) (g : Nat) (b : Bool) (r : Fin 4) (j : Nat) :
    (smLoc L g (Control.r2338W L g b) (scaleOff r)).at (4 * j) =
      wsLoc L (g / L.block)
        ((Region.raw (slotF b)).lo + g % 128 / 8 * 576 + (512 + 9216 * r.val) + 4 * j) := by
  have hr := r.isLt
  have hi : g % 128 / 8 * 576 ≤ 15 * 576 := Nat.mul_le_mul_right _ (by omega)
  have hw : Control.r2338W L g b =
      add32 (bif b then addi (sbw L) 167936 else addi (sbw L) 131072)
        (BitVec.ofNat 64 (g % 128 / 8 * 576)) := by
    rw [← raw_sel, ← r60_eq hp]
  have ho : scaleOff r = Int.ofNat (512 + 9216 * r.val) := by
    simp only [scaleOff, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hw, ho, raw_addr hp g b (by omega)]
  simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

/-- Two words `c`, `c'` above the raw buffer at `base` plus `off`. -/
theorem raw_addr2' (hp : Pre P L m) (g : Nat) {base c c' off : Nat} (hb : base ≤ 167936)
    (hc : c + c' + off < 36864) :
    smLoc L g (add32 (add32 (addi (sbw L) (Int.ofNat base)) (BitVec.ofNat 64 c))
      (BitVec.ofNat 64 c')) (Int.ofNat off) = wsLoc L (g / L.block) (base + (c + c') + off) := by
  have h3 := sharedBase_lt hp
  simp only [smLoc, wsLoc, add32, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  simp
  omega

theorem raw_addr2 (hp : Pre P L m) (g : Nat) (b : Bool) {c c' off : Nat}
    (hc : c + c' + off < 36864) :
    smLoc L g (add32 (add32 (bif b then addi (sbw L) 167936 else addi (sbw L) 131072)
      (BitVec.ofNat 64 c)) (BitVec.ofNat 64 c')) (Int.ofNat off) =
      wsLoc L (g / L.block) ((Region.raw (slotF b)).lo + (c + c') + off) := by
  cases b
  · exact raw_addr2' hp g (base := 131072) (by decide) hc
  · exact raw_addr2' hp g (base := 167936) (by decide) hc

/-- **The raw read's location**: word `s` of row `r` of the lane in `raw b`. -/
theorem rawRd_loc (hp : Pre P L m) (g : Nat) (b : Bool) (r : Fin 4) (s : Fin 8) :
    (smLoc L g (rawRowW L g b) (rawOff r s)).at (8 * 0) =
      wsLoc L (g / L.block) ((Region.raw (slotF b)).lo + (g % 128 / 8 * 576 + g % 8 * 8) +
        (9216 * r.val + 64 * s.val)) := by
  have hr := r.isLt
  have hs := s.isLt
  have hi : g % 128 / 8 * 576 ≤ 15 * 576 := Nat.mul_le_mul_right _ (by omega)
  have h8 : g % 8 * 8 ≤ 56 := by omega
  have ho : rawOff r s = Int.ofNat (9216 * r.val + 64 * s.val) := by
    simp only [rawOff, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hw : rawRowW L g b = add32 (add32
      (bif b then addi (sbw L) 167936 else addi (sbw L) 131072)
      (BitVec.ofNat 64 (g % 128 / 8 * 576))) (BitVec.ofNat 64 (g % 8 * 8)) := by
    rw [← raw_sel, ← r60_eq hp, ← r59_eq hp]
  rw [hw, ho, raw_addr2 hp g b (by omega)]
  simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

end Dequant

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

-- domain: consistent
public section

/-! # Warpgroup 2's states fire no undefined behaviour: the control sites

`noUbAt_<family>`: the event fired from a state of the control machine at the site is no fault:
the set-up and the barrier's events have no fault alternative in the shape table; the polls name
8-aligned barrier words (`ring_m8`, `ringQ_m8`); the length loads read through a set pointer
(`LenOk`); the scale and raw loads read at 16- and 8-aligned addresses of the lane's rows
(`scale_loc`, `rawRd_loc`). The stores need the payload register, which is a data register:
`Data/NoUb.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open Data (chunkReg)

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The set-up's pointers are set at the length loads. -/
@[expose]
def LenOk (P : Params) (d : D) : Prop :=
  (d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
    (d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false)

/-- The obligation of one site: the event is no fault. -/
abbrev NoUbAt (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) : Prop :=
  SiteFires P L g w d (fun e => ∀ f, e.kind ≠ .ub f)

/-- The Q barrier's word is 8-byte aligned. -/
theorem ringQ_m8 (hp : Pre P L m) :
    (truncBits 32 (truncBits 32 (qW L) + BitVec.ofInt 64 0)).toNat % 8 = 0 := by
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  simp only [qW, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

theorem noUbAt_simple (hp : Pre P L m) (d : D)
    (hs : d.site = .smr ∨ d.site = .fpx ∨ d.site = .arrD ∨ d.site = .arrF ∨ d.site = .bar ∨
      d.site = .exit) : NoUbAt P L g w d := by
  intro t ins e o hat hi hc hf
  rcases hs with hs | hs | hs | hs | hs | hs
  · have h := shapeAt_smr (g := g) (w := w) d hs hat hi hc hf
    simp only [EvK, hs] at h
    obtain ⟨inst, hk⟩ := h
    rw [hk]; intro f h; cases h
  · have h := shapeAt_fpx (g := g) (w := w) d hs hat hi hc hf
    simp only [EvK, hs] at h
    rw [h]; intro f h; cases h
  · have h := shapeAt_arrD hp (g := g) (w := w) d hs hat hi hc hf
    simp only [EvK, hs] at h
    rw [h]; intro f h; cases h
  · have h := shapeAt_arrF hp (g := g) (w := w) d hs hat hi hc hf
    simp only [EvK, hs] at h
    rw [h]; intro f h; cases h
  · have h := shapeAt_bar hp (g := g) (w := w) d hs hat hi hc hf
    simp only [EvK, hs] at h
    rw [h]; intro f h; cases h
  · have h := shapeAt_exit (g := g) (w := w) d hs hat hi hc hf
    simp only [EvK, hs] at h
    rw [h]; intro f h; cases h


theorem noUbAt_polls (hp : Pre P L m) (d : D)
    (hs : d.site = .wq ∨ d.site = .wraw ∨ d.site = .wsv) : NoUbAt P L g w d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  rcases hs with hs | hs | hs <;> cases hs <;> dq_open
  · exact poll_nonub (A := Assumptions.all) (by rw [hpc]; decide)
      (holds_mem hF (mem_factsFrom (r := 2434) (by decide +kernel)))
      (holds_mem hF (mem_factsFrom (r := 2435) (by decide +kernel)))
      (ringQ_m8 hp) hf
  · exact poll_nonub (A := Assumptions.all) (by rw [hpc]; decide)
      (holds_mem hF (mem_factsFrom (r := 2458) (by decide +kernel)))
      (holds_mem hF (mem_factsFrom (r := 2459) (by decide +kernel)))
      (ring_m8 hp sb (by decide)) hf
  · exact poll_nonub (A := Assumptions.all) (by rw [hpc]; decide)
      (holds_mem hF (mem_factsFrom (r := 2461) (by decide +kernel)))
      (holds_mem hF (mem_factsFrom (r := 2462) (by decide +kernel)))
      (ring_m8 hp sb (by decide)) hf

theorem noUbAt_len (hp : Pre P L m) (d : D) (hl : LenOk P d)
    (hs : d.site = .lenA ∨ d.site = .lenB) : NoUbAt P L g w d := by
  intro t ins e o hat hi hc hf
  rcases hs with hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (hl.1 hs)
    obtain ⟨bs, hk, -⟩ := topk_read hp (w := w) hx hs hat hi hc hf
    rw [hk]; intro f h; cases h
  · obtain ⟨x, hx⟩ := len_ptr (hl.2 hs)
    obtain ⟨bs, hk, -⟩ := extra_read hp (w := w) hx hs hat hi hc hf
    rw [hk]; intro f h; cases h


/-- A scale vector is 16-byte aligned. -/
theorem scale_al (hp : Pre P L m) (g : Nat) (b : Bool) (r : Fin 4) :
    (smLoc L g (r2338W L g b) (scaleOff r)).addr % 16 = 0 := by
  have h := congrArg Loc.addr (scale_loc (L := L) hp g b r 0)
  simp only [Loc.at, wsLoc, Region.lo] at h
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have := (slotF b).isLt
  omega

/-- A raw word is 8-byte aligned. -/
theorem raw_al (hp : Pre P L m) (g : Nat) (b : Bool) (r : Fin 4) (s : Fin 8) :
    (smLoc L g (rawRowW L g b) (rawOff r s)).addr % 8 = 0 := by
  have h := congrArg Loc.addr (rawRd_loc (L := L) hp g b r s)
  simp only [Loc.at, wsLoc, Region.lo] at h
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have := (slotF b).isLt
  omega

theorem scale_nonub (hp : Pre P L m) (b : Bool) {t : TState} {base pc : Nat} {ds : List Nat}
    {off : Int} {e : Event} {o : Option TState}
    (hr : t.regs base = some (.bits 32 (r2338W L g b))) (hoff : ∃ r : Fin 4, off = scaleOff r)
    (hlen : ds.length = 4)
    (hf : Fires pc (loadTmpl Assumptions.all L g t .shared false 32 ds base off) e o) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨r, rfl⟩ := hoff
  exact sharedLoad_noFault hr (by decide) (by rw [hlen]; exact scale_al hp g b r) hf

theorem raw_nonub (hp : Pre P L m) (b : Bool) {t : TState} {base pc : Nat} {ds : List Nat}
    {off : Int} {e : Event} {o : Option TState}
    (hr : t.regs base = some (.bits 32 (rawRowW L g b))) (hoff : ∃ (r : Fin 4) (s : Fin 8),
      off = rawOff r s) (hlen : ds.length = 1)
    (hf : Fires pc (loadTmpl Assumptions.all L g t .shared false 64 ds base off) e o) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨r, s, rfl⟩ := hoff
  exact sharedLoad_noFault hr (by decide) (by rw [hlen]; exact raw_al hp g b r s) hf

theorem noUbAt_scale (hp : Pre P L m) (d : D) (hs : ∃ r, d.site = .scale r) :
    NoUbAt P L g w d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨r, hs⟩ := hs
  cases hs
  fin_cases r <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact scale_nonub hp sb (holds_mem hF (mem_factsFrom (by decide +kernel)))
      (by decide +kernel) rfl hf

theorem noUbAt_raw0 (hp : Pre P L m) (d : D) (hs : ∃ i, d.site = .raw 0 i) :
    NoUbAt P L g w d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨i, hs⟩ := hs
  cases hs
  fin_cases i <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact raw_nonub hp sb (holds_mem hF (mem_factsFrom (by decide +kernel)))
      (by decide +kernel) rfl hf

theorem noUbAt_raw1 (hp : Pre P L m) (d : D) (hs : ∃ i, d.site = .raw 1 i) :
    NoUbAt P L g w d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨i, hs⟩ := hs
  cases hs
  fin_cases i <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact raw_nonub hp sb (holds_mem hF (mem_factsFrom (by decide +kernel)))
      (by decide +kernel) rfl hf

theorem noUbAt_raw2 (hp : Pre P L m) (d : D) (hs : ∃ i, d.site = .raw 2 i) :
    NoUbAt P L g w d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨i, hs⟩ := hs
  cases hs
  fin_cases i <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact raw_nonub hp sb (holds_mem hF (mem_factsFrom (by decide +kernel)))
      (by decide +kernel) rfl hf

theorem noUbAt_raw3 (hp : Pre P L m) (d : D) (hs : ∃ i, d.site = .raw 3 i) :
    NoUbAt P L g w d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨i, hs⟩ := hs
  cases hs
  fin_cases i <;> dq_open <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact raw_nonub hp sb (holds_mem hF (mem_factsFrom (by decide +kernel)))
      (by decide +kernel) rfl hf

theorem noUbAt_raw (hp : Pre P L m) (d : D) (hs : ∃ r i, d.site = .raw r i) :
    NoUbAt P L g w d := by
  obtain ⟨r, i, hs⟩ := hs
  fin_cases r
  exacts [noUbAt_raw0 hp d ⟨i, hs⟩, noUbAt_raw1 hp d ⟨i, hs⟩, noUbAt_raw2 hp d ⟨i, hs⟩,
    noUbAt_raw3 hp d ⟨i, hs⟩]

/-- A 16-byte shared store of a 16-byte register to an aligned address is no fault. -/
theorem st128_nonub {t : TState} {base src pc : Nat} {x : BitVec 64} {v : Value} {e : Event}
    {o : Option TState} (hr : t.regs base = some (.bits 32 x)) (hs : t.sub = 0)
    (hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 0)).toNat % 16 = 0)
    (hv : t.regs src = some v) (hb : v.bytes = 16)
    (hf : Fires pc (storeTmpl L g t .shared 128 base 0 [.reg src]) e o) :
    ∀ f, e.kind ≠ .ub f := by
  intro f he
  have h := V5.Core.fires_ub hf he
  simp only [storeTmpl, sharedWordAddress hr, smLoc, hs, elemAcc, bind, Except.bind] at h
  have hal' : (truncBits 32 (truncBits 32 x)).toNat % 16 = 0 := by simpa using hal
  simp [hal', readValue, readReg, hv, storeValue_of_bytes (w := 128) hb, pure, Except.pure] at h

/-- A chunk's address is 16-byte aligned. -/
theorem chunk_al (hp : Pre P L m) (g : Nat) (b : Bool) (r : Fin 4) (s : Fin 8) :
    (smLoc L g (chunkW L g b r s) 0).addr % 16 = 0 := by
  have h := congrArg Loc.addr (store_loc (L := L) hp g b r s)
  simp only [wsLoc, Region.lo] at h
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have h3 := MemRow.dqChunk_al (i := g % 128) (r := r.val) (s := s.val) (Nat.mod_lt _ (by decide))
  have := (slotF b).isLt
  omega

/-- The register a store site stores. -/
@[expose]
def chunkRegOf (d : D) : Nat :=
  match d.site with
  | .store r s => chunkReg r.val s.val
  | _ => 0

theorem store_nonub (hp : Pre P L m) (b : Bool) (r : Fin 4) (s : Fin 8) {t : TState}
    {base src pc : Nat} {v : Value} {e : Event} {o : Option TState}
    (hr : t.regs base = some (.bits 32 (chunkW L g b r s))) (hs : t.sub = 0)
    (hv : t.regs src = some v) (hb : v.bytes = 16)
    (hf : Fires pc (storeTmpl L g t .shared 128 base 0 [.reg src]) e o) :
    ∀ f, e.kind ≠ .ub f :=
  st128_nonub hr hs (chunk_al hp g b r s) hv hb hf

theorem noUbAt_store (hp : Pre P L m) (d : D) (hs : ∃ r i, d.site = .store r i) :
    ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
      (Dequant.Control.sites P L g w).AtD d t → (Dequant.Control.sites P L g w).inv d →
      kernel.code[(Dequant.Control.sites P L g w).pc d]? = some ins →
      Fires ((Dequant.Control.sites P L g w).pc d)
        (eventTmpl Assumptions.all L g t ins.op) e o →
      (∃ v, t.regs (chunkRegOf d) = some v ∧ v.bytes = 16) → ∀ f, e.kind ≠ .ub f := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨r, i, hs⟩ := hs
  cases hs
  fin_cases r <;> fin_cases i <;>
    dq_open <;>
  (rintro ⟨v, hv, hb⟩
   have h0 : t.sub = 0 := hsub.trans (by change el < 1 at hi; omega)
   change Fires _ (storeTmpl L g t .shared _ _ 0 _) e o at hf
   try simp only [chunkRegOf] at hv)
  · exact store_nonub hp sb 0 0 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 1 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 2 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 3 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 4 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 5 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 6 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 0 7 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 0 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 1 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 2 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 3 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 4 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 5 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 6 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 1 7 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 0 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 1 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 2 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 3 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 4 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 5 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 6 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 2 7 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 0 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 1 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 2 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 3 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 4 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 5 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 6 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf
  · exact store_nonub hp sb 3 7 (holds_mem hF (mem_factsFrom (by decide +kernel))) h0 hv hb hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

-- domain: valid-rows
public section

/-! # The chunk stores fire no undefined behaviour, and the data machine's states with them

`noUbAt_store`: a chunk store at the aligned address of its lane (`store_loc`) of the payload
register, which holds a 16-byte value, is no fault. `dq_nonub`: the event fired from any state of
the data machine is no fault, the control sites by `Dequant/NoUbSite.lean` on the erased
concrete state, the stores by the data fact of their chunk. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The control state's concrete state of a data state's. -/
theorem ctl_atD {d : D} {t : TState} (hat : (sites P L g w).AtD d t) :
    (Control.sites P L g w).AtD d.c t :=
  by
  obtain ⟨hpc, hsub, hacc, hf, hF⟩ := hat
  exact ⟨hpc, hsub, hacc, hf, ((holds_append _ _ _).mp hF).1⟩

/-- **The event fired from a state of the data machine is no fault.** -/
theorem dq_nonub (hp : Pre P L m) (d : D) (hl : LenOk P d.c) {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : (sites P L g w).AtD d t) (hi : (sites P L g w).inv d)
    (hc : kernel.code[(sites P L g w).pc d]? = some ins)
    (hf : Fires ((sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hC := ctl_atD hat
  cases hs : d.c.site with
  | smr => exact noUbAt_simple hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | fpx => exact noUbAt_simple hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | arrD => exact noUbAt_simple hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | arrF => exact noUbAt_simple hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | bar => exact noUbAt_simple hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | exit => exact noUbAt_simple hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | wq => exact noUbAt_polls hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | wraw => exact noUbAt_polls hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | wsv => exact noUbAt_polls hp (w := w) d.c (by simp [hs]) hC hi hc hf
  | lenA => exact noUbAt_len hp (w := w) d.c hl (by simp [hs]) hC hi hc hf
  | lenB => exact noUbAt_len hp (w := w) d.c hl (by simp [hs]) hC hi hc hf
  | scale r => exact noUbAt_scale hp (w := w) d.c ⟨r, hs⟩ hC hi hc hf
  | raw r i => exact noUbAt_raw hp (w := w) d.c ⟨r, i, hs⟩ hC hi hc hf
  | store r s =>
    obtain ⟨-, -, -, -, hF0⟩ := hat
    have hF' := ((holds_append _ _ _).mp hF0).2
    simp only [dF, hs, holds_append] at hF'
    obtain ⟨-, hreg, -⟩ := hF'
    refine noUbAt_store hp (w := w) d.c ⟨r, s, hs⟩ hC hi hc hf
      ⟨chunkVal L g d s, ?_, dequantChunk_width _ _⟩
    simpa [chunkRegOf, hs] using hreg

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

-- domain: valid-rows
public section

/-! # The data thread machine follows a dequantizer lane on valid data

`followD`: on valid data (`DqValid`) the data thread machine (`threadD`) follows lane `g` of warps
8-11 up to its event `k`, with the invariant that its words are the trace's last loads
(`Dequant.Data.InvD`): by induction from `Follow`, the control state at each prefix is the erased
data state (`control_of_data`), and the data step exists by `dataNext_ok`. `deq_slot`: a followed
state of such a lane is the startup's or warpgroup 2's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Dequant
open Dequant.Data

theorem mem_take_get {f : Event} {j : Nat} (h : f ∈ (X.tr g).take j) :
    ∃ j' < j, X.get (g, j') = some f := by
  obtain ⟨i, hi, hf⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at hf
  rw [List.length_take] at hi
  exact ⟨i, by omega, by rw [← hf]; exact List.getElem?_eq_getElem _⟩

/-- A state of a lane of warps 8–11: the startup's or warpgroup 2's. -/
theorem deq_slot (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (hg : g < L.threads) {i : Nat} {s : (threadD P L g).D}
    (hs : valueStateAt P L X g i = some (some s)) :
    (∃ b, s.1 = .inl b) ∨ ∃ d, s.1 = .inr ⟨.inl .dequant, d⟩ := by
  have hJ := (follow_iff.mp hFw g hg i).2 _ (control_of_data hs)
  obtain ⟨q, n⟩ := s
  rcases q with b | ⟨e | r, d⟩
  · exact .inl ⟨b, rfl⟩
  · cases e with
    | dequant => exact .inr ⟨d, rfl⟩
    | wg0 | wg1 =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warp] at hw
      omega
  · exact hJ.elim

theorem startup_site_pc_le (site : Startup.Site) : site.pc ≤ 2606 := by
  cases site with
  | sh j => fin_cases j <;> decide
  | elect j => fin_cases j <;> decide
  | init n => exact (by decide : ∀ n : Fin 23, Startup.initPc n ≤ 2606) n
  | enter r => cases r <;> decide
  | _ => decide

theorem startup_pc_le (b : Startup.D) : b.site.pc ≤ 2606 := startup_site_pc_le b.site

theorem atPc_nil {l : List Event} {p : Nat} (h : ∀ x ∈ l, x.pc ≠ p) : atPc l p = [] := by
  unfold atPc
  exact List.filter_eq_nil_iff.mpr fun x hx => by simpa using h x hx

/-- A role entered from the startup starts at its first state. -/
theorem invD_enter {b : Startup.D} {d : D} {l : List Event} (hl : ∀ x ∈ l, x.pc ≤ 2606)
    (h : enterTable (startupCode P L g) (valuePartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) b = .inr ⟨.inl .dequant, d⟩) :
    InvD l d := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h
    refine ⟨fun r h => Site.noConfusion h, fun r h => by simp [InRow] at h,
      fun r i h => by simp [Done] at h, fun r => ?_, fun r h => Site.noConfusion h,
      fun r h => by simp [InRow] at h, fun r i h => by simp [Done] at h⟩
    rw [atPc_nil (fun x hx => by have := hl x hx; unfold dqScalePc; omega)]
    simp
  · cases h

/-- **On valid data the data thread machine follows the lane** up to its event `k`, with the
invariant. -/
theorem followD (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e)
    (hσk : ∃ σk, threadStateAt P L X g k = some (some σk)) (hv : DqValid X g k) :
    ∀ j ≤ k, ∃ s, valueStateAt P L X g j = some (some s) ∧
      (∀ d, s.1 = .inr ⟨.inl .dequant, d⟩ → InvD ((X.tr g).take j) d) ∧
      ∀ b, s.1 = .inl b → ∀ x ∈ (X.tr g).take j, x.pc ≤ 2606 := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σk, hσk⟩ := hσk
  intro j hj
  induction j with
  | zero =>
    refine ⟨_, valueState_zero, fun d hd => invD_enter (b := (startupCode P L g).init)
      (by simp) hd, fun b _ x hx => by simp at hx⟩
  | succ j ih =>
    obtain ⟨s, hs, hI, hSt⟩ := ih (by omega)
    have hf : X.get (g, j) = some ((X.tr g)[j]'(by omega)) := List.getElem?_eq_getElem _
    generalize (X.tr g)[j]'(by omega) = f at hf
    have hfu : ∀ fl, f.kind ≠ .ub fl := fun fl h => by
      obtain ⟨pc, kd⟩ := f
      cases h
      have := ubLast hX hf he
      omega
    have hσ := control_of_data hs
    have hc1 : threadStateAt P L X g (j + 1) =
        (thread P L g).next (eraseThread P L g s) f := by
      rw [threadState_succ (P := P) (L := L) hf, hσ]; rfl
    obtain ⟨σ', hσ'⟩ : ∃ σ', (thread P L g).next (eraseThread P L g s) f = some (some σ') := by
      rcases h : (thread P L g).next (eraseThread P L g s) f with _ | _ | σ'
      · rw [threadState_none_mono (hc1.trans h) (show j + 1 ≤ k by omega)] at hσk
        cases hσk
      · exact absurd (hc1.trans h) (follow_iff.mp hFw g hg (j + 1)).1
      · exact ⟨σ', rfl⟩
    have hpc := valueThread_event_pc hp hX hf hs hfu
    obtain ⟨-, -, -, -, hinv, -, -⟩ := valueThread_fired_site hp hX hf hs hfu
    have hgood : ∀ f' ∈ (X.tr g).take j ++ [f], GoodEv f' := by
      intro f' hf'
      rcases List.mem_append.mp hf' with h | h
      · obtain ⟨j', hj', hg'⟩ := mem_take_get h
        exact hv j' (by omega) f' hg'
      · obtain rfl := List.mem_singleton.mp h
        exact hv j (by omega) f' hf
    have htake : (X.tr g).take (j + 1) = (X.tr g).take j ++ [f] := by
      have hf' : (X.tr g)[j]? = some f := hf
      rw [List.take_add_one, hf']; rfl
    rw [valueState_succ (P := P) (L := L) hf, hs, htake]
    obtain ⟨q, n⟩ := s
    rcases deq_slot hFw hw hg hs with ⟨b, hb⟩ | ⟨d, hd⟩
    · obtain rfl : q = .inl b := hb
      obtain ⟨s', ht'⟩ := role_next_start_of (R := threadParts P L g) (R' := valueParts P L g)
        (n' := n)
        hσ'
      have hle : f.pc ≤ 2606 := hpc.trans_le (startup_pc_le b)
      have hall : ∀ x ∈ (X.tr g).take j ++ [f], x.pc ≤ 2606 := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hSt b rfl x hx
        · rw [List.mem_singleton.mp hx]; exact hle
      obtain ⟨b', -, hb'⟩ := role_next_start (R := valueParts P L g) ht'
      rw [valueEnter_eq] at hb'
      exact ⟨s', ht', fun d' hd' => invD_enter hall (hb'.symm.trans hd'),
        fun _ _ => hall⟩
    · obtain rfl : q = .inr ⟨.inl .dequant, d⟩ := hd
      obtain ⟨c', hc, -⟩ := role_next_role (R := threadParts P L g) hσ'
      obtain ⟨d', hd'⟩ := dataNext_ok (hI d rfl) hinv hpc hc hgood
      have hn : (fragD P L g .dequant).next d f = some (some d') := by
        change Data.succ P L g d f = _
        simp only [Data.succ, show Control.succ P L g d.c f = some (some c') from hc, hd']
      obtain ⟨s', ht'⟩ : ∃ s',
          (threadD P L g).next (.inr ⟨.inl .dequant, d⟩, n) f =
            some (some s') := role_next_of_role (R := valueParts P L g) hn
      obtain ⟨d'', hn', hs''⟩ := role_next_role (R := valueParts P L g) ht'
      refine ⟨s', ht', fun d₁ hd₁ => ?_, fun b₁ hb₁ => by rw [hs''] at hb₁; cases hb₁⟩
      rw [hs''] at hd₁
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hd₁
      subst hd₁
      obtain ⟨c'', hc'', hdn⟩ := next_ctl (w := warpW L g) hn'
      exact invD_step (hI d rfl) hinv hpc hc'' hdn

end Dequant

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The strict chain of a dequantizer lane

`dq_strict`: the data thread machine's state before an event of a lane of warps 8-11 is strictly
good (`Code.Good`) and fires the event from its site's template, with no fault alternative, when
the events before it are no undefined behaviour and the data they read is valid. The step before
it is strict for its event (`valueThread_strict_site`): the startup's (`startup_steps`), or the data
machine's (`dataStepFor_all`), whose only event condition, that a scale element's bytes rebuild,
is the valid data (`DqValid`) the lane read. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Dequant
open Dequant.Data

/-- A valid scale or raw load's bytes rebuild. -/
theorem wfE_of_valid {k j : Nat} (hv : DqValid X g k) (hj : j < k) {e : Event}
    (he : X.get (g, j) = some e) {r : Nat} (hr : r < 4) (hpc : e.pc = dqScalePc r) : WfE e := by
  obtain ⟨-, hs⟩ := hv j hj e he
  obtain ⟨w, hw, -⟩ := hs r hr hpc
  intro x bs hk
  unfold readWord at hw
  rw [hk] at hw
  cases hb : rebuild 3 bs with
  | ok v => exact ⟨v, rfl⟩
  | error f => simp [hb, Except.toOption] at hw

/-- **The step before a state of a dequantizer lane is strict.** -/
theorem dq_prev (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) {k j : Nat} (hj : j + 1 = k)
    {e : Event} (he : X.get (g, k) = some e) (hv : DqValid X g k)
    (hub : ∀ (f : Fault) (ej : Event), X.get (g, j) = some ej → ej.kind ≠ .ub f)
    {dj σ : (threadD P L g).D} {ej : Event} (hej : (X.tr g)[j]? = some ej)
    (hdj : valueStateAt P L X g j = some (some dj))
    (hn : (threadD P L g).next dj ej = some (some σ)) : (valueThreadSite P L g).StepFor dj ej := by
  have hg := V5.Frame.lt_of_get hX he
  rcases deq_slot hFw hw hg hdj with ⟨b, hb⟩ | ⟨dd, hdd⟩
  · obtain ⟨q, n⟩ := dj
    obtain rfl : q = .inl b := hb
    exact fun {t u} ins hat hi hc hf => valueThread_start_stepFor hp ins hat hi hc hf
  · obtain ⟨q, n⟩ := dj
    obtain rfl : q = .inr ⟨.inl .dequant, dd⟩ := hdd
    have hget : X.get (g, j) = some ej := hej
    have hfu : ∀ f, ej.kind ≠ .ub f := fun f => hub f ej hget
    have hpc := valueThread_event_pc hp hX hget hdj hfu
    have hstep : (Dequant.Data.sites P L g (warpW L g)).StepFor dd ej := by
      apply dataStepFor_all (w := warpW L g) hp dd ej
      rintro ⟨r, hr⟩
      have hpc' : ej.pc = dqScalePc r.val := by
        rw [hpc, ← scale_pc r]
        show dd.c.site.pc = _
        rw [hr]
      exact wfE_of_valid hv (by omega) hget r.isLt hpc'
    have hs : (valueParts P L g (.inl .dequant)).StepFor dd ej := hstep
    exact fun {t u} ins hat hi hc hf => valueThread_role_stepFor (n := n) hs ins hat hi hc hf

end Dequant

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The predecessor of a warpgroup-2 state

A warpgroup-2 state past the set-up follows a warpgroup-2 state on the event between
(`deq_pred`: the startup enters the role at its first site). Shared by the proofs that walk a
lane's states backwards (`Dequant/Export/Use.lean`, `Dequant/Export/QPoll.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The state before a warpgroup-2 state past the set-up** is a warpgroup-2 state that steps to
it on the event between. -/
theorem deq_pred (hFw : Follow P L X) (hg : g < L.threads) {i : Nat} {f : Event}
    {d : Dequant.Control.D} {n : Cls → Nat} (hf : X.get (g, i) = some f)
    (hs1 : threadStateAt P L X g (i + 1) = some (some (.inr ⟨.inl .dequant, d⟩, n)))
    (hsite : d.site ≠ .smr) :
    ∃ d' n', threadStateAt P L X g i = some (some (.inr ⟨.inl .dequant, d'⟩, n')) ∧
      Dequant.Control.succ P L g d' f = some (some d) := by
  rw [threadState_succ (P := P) (L := L) hf] at hs1
  rcases hs : threadStateAt P L X g i with _ | _ | ⟨q, n'⟩
  · rw [hs] at hs1; cases hs1
  · rw [hs] at hs1; cases hs1
  · rw [hs] at hs1
    change (thread P L g).next (q, n') f = _ at hs1
    rcases q with b | ⟨e | r, d'⟩
    · rw [next_startup] at hs1
      obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp hs1
      obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp hx
      simp only [Prod.mk.injEq] at hy
      obtain ⟨hy, -⟩ := hy
      unfold enterTable V5.SiteMachine.enter at hy
      split at hy
      · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hy
        obtain ⟨rfl, hy⟩ := hy
        cases eq_of_heq hy
        exact absurd rfl hsite
      · cases hy
    · rw [next_frag] at hs1
      obtain ⟨x, hx1, hx⟩ := Option.map_eq_some_iff.mp hs1
      obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.mp hx
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Sum.inl.injEq] at hy
      obtain ⟨⟨rfl, hy⟩, -⟩ := hy
      cases eq_of_heq hy
      exact ⟨d', n', rfl, hx1⟩
    · exact ((follow_iff.mp hFw g hg i).2 _ hs).elim

/-- A state of a later index is not the first one. -/
theorem deq_pred_index {i : Nat} {d : Dequant.Control.D} {n : Cls → Nat}
    (hs : threadStateAt P L X g i = some (some (.inr ⟨.inl .dequant, d⟩, n))) :
    ∃ i', i = i' + 1 := by
  cases i with
  | zero => rw [threadState_zero, thread_init] at hs; cases hs
  | succ i' => exact ⟨i', rfl⟩

/-- An earlier event of a lane with an event at `k`, which is not undefined behaviour. -/
theorem deq_earlier_ev (hX : Consistent L kernel Assumptions.all m X) {i k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hik : i < k) :
    ∃ f, X.get (g, i) = some f ∧ ∀ fl, f.kind ≠ .ub fl := by
  have hk := len_of_get he
  refine ⟨(X.tr g)[i]'(by simp only at hk; omega), List.getElem?_eq_getElem _, fun fl h => ?_⟩
  have hf : X.get (g, i) = some ⟨((X.tr g)[i]'(by simp only at hk; omega)).pc, .ub fl⟩ := by
    rw [← h]
    exact List.getElem?_eq_getElem _
  have := ubLast hX hf he
  omega

/-- The warpgroup-2 state at an event fires it. -/
theorem deq_ev (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : Nat} {f : Event} {d : Dequant.Control.D} {n : Cls → Nat}
    (hf : X.get (g, i) = some f) (hub : ∀ fl, f.kind ≠ .ub fl)
    (hs : threadStateAt P L X g i = some (some (.inr ⟨.inl .dequant, d⟩, n))) :
    Dequant.Ev L g d f := by
  obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw hf hub
  rw [hs] at hσ
  cases hσ
  exact hev

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section
-- Merged from ScaleBytes.lean
/-! # The bytes of the scale word

The sixteen scale bytes of a row (`scaleWordOf`, element 0 lowest) are the bytes of the four words
the scale loads read: byte `4 w + b` is byte `b` of word `w` (`scaleWordOf_byte`). A 32-bit word
read is below `2 ^ 32` (`readWord_lt32`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX Numeric.Dequant

noncomputable section

/-- A 32-bit word a read event rebuilds to is below `2 ^ 32`. -/
theorem readWord_lt32 {e : Event} {y : Nat} (h : readWord 32 e = some y) : y < 2 ^ 32 :=
  Dequant.Data.bitsWord_lt (n := 32) (by rw [← Dequant.Data.readWord_eq]; exact h)

/-- **Byte `4 w + b` of the scale bytes of four loads is byte `b` of load `w`'s word.** -/
theorem scaleWordOf_byte {e0 e1 e2 e3 : Event} {y0 y1 y2 y3 : Nat}
    (h0 : readWord 32 e0 = some y0) (h1 : readWord 32 e1 = some y1)
    (h2 : readWord 32 e2 = some y2) (h3 : readWord 32 e3 = some y3) {w b : Nat} (hw : w < 4)
    (hb : b < 4) :
    byteAt (scaleWordOf [e0, e1, e2, e3]) (4 * w + b) = byteAt ([y0, y1, y2, y3].getD w 0) b := by
  have l0 := readWord_lt32 h0
  have l1 := readWord_lt32 h1
  have l2 := readWord_lt32 h2
  have hs : scaleWordOf [e0, e1, e2, e3] = Dequant.scWord y0 y1 y2 y3 := by
    simp only [scaleWordOf, h0, h1, h2, h3, Option.getD_some, Dequant.scWord]
  rw [hs]
  have h4 := Dequant.byteAt_scWord (w0 := y0) (w1 := y1) (w2 := y2) (w3 := y3) l0 l1 l2 b hb
  obtain ⟨c0, c1, c2, c3⟩ := h4
  interval_cases w
  · simpa using c0
  · rw [show 4 * 1 + b = 4 + b by omega]; simpa using c1
  · rw [show 4 * 2 + b = 4 + (4 + b) by omega]; simpa using c2
  · rw [show 4 * 3 + b = 4 + (4 + (4 + b)) by omega]; simpa using c3

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Loads.lean
/-! # The loads of warpgroup 2 by their pcs

An event of a lane at the pc of a raw load (`dqRawPc r s`, `ld.shared.b64`) is a read of eight
bytes, at the pc of a scale load (`dqScalePc r`, one of the four elements of a
`ld.shared.v4.b32`) a read of four bytes, unless it is an undefined-behaviour event; and the lane
is one of warps 8-11 (`dequant_loads`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Dequant Dequant.Data

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A raw load by its pc**: an event of a lane at `dqRawPc r s` that is no undefined behaviour is
a read of eight bytes of a lane of warps 8-11. -/
theorem dequant_raw_load (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {r s : Nat}
    (hr : r < 4) (hs : s < 8) (hpc : e.pc = dqRawPc r s) :
    MbarRow.DequantAt L g e.pc ∧ ∃ a bs, e.kind = .rd a bs ∧ a.size = 8 := by
  have hrange : 2606 ≤ e.pc ∧ e.pc < 3611 := by rw [hpc]; unfold dqRawPc; split_ifs <;> omega
  obtain ⟨d, -, ⟨hpcd, hk⟩, hw1, hw2⟩ := RoleView.dequant_at hp hX hFw he hub hrange
  refine ⟨⟨hw1, hw2, hrange⟩, ?_⟩
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hq : Site.pc site = dqRawPc r s := hpcd.symm.trans hpc
  cases site with
  | raw r' s' =>
    rcases hk with ⟨a, bs, hk, -, hsz⟩ | ⟨f, hk⟩
    · exact ⟨a, bs, hk, hsz⟩
    · exact absurd hk (hub f)
  | scale r' => exact absurd hq (scale_ne_raw r' ⟨r, hr⟩ ⟨s, hs⟩)
  | store r' s' => exact absurd hq (store_ne_raw r' ⟨r, hr⟩ s' ⟨s, hs⟩)
  | _ =>
    exfalso
    simp only [Site.pc] at hq
    unfold dqRawPc at hq
    split_ifs at hq <;> omega

/-- **A scale load by its pc**: an event of a lane at `dqScalePc r` that is no undefined behaviour
is a read of four bytes of a lane of warps 8-11. -/
theorem dequant_scale_load (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {r : Nat}
    (hr : r < 4) (hpc : e.pc = dqScalePc r) :
    MbarRow.DequantAt L g e.pc ∧ ∃ a bs, e.kind = .rd a bs ∧ a.size = 4 := by
  have hrange : 2606 ≤ e.pc ∧ e.pc < 3611 := by rw [hpc]; unfold dqScalePc; omega
  obtain ⟨d, -, ⟨hpcd, hk⟩, hw1, hw2⟩ := RoleView.dequant_at hp hX hFw he hub hrange
  refine ⟨⟨hw1, hw2, hrange⟩, ?_⟩
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hq : Site.pc site = dqScalePc r := hpcd.symm.trans hpc
  cases site with
  | scale r' =>
    rcases hk with ⟨a, bs, hk, -, hsz⟩ | ⟨f, hk⟩
    · exact ⟨a, bs, hk, hsz⟩
    · exact absurd hk (hub f)
  | raw r' s' => exact absurd hq (raw_ne_scale r' ⟨r, hr⟩ s')
  | store r' s' => exact absurd hq (store_ne_scale r' ⟨r, hr⟩ s')
  | _ =>
    exfalso
    simp only [Site.pc] at hq
    unfold dqScalePc at hq
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

-- domain: valid-rows
public section

/-! # Where a dequantizer lane's raw and scale loads read

A raw load of the lane at `dqRawPc r s` reads eight bytes at tile row `g % 128 / 8 + 16 r`, column
`8 (g % 8) + 64 s` of a raw tile `b` of its CTA (`dequant_rawLoc`); a scale load at `dqScalePc r`
reads four bytes in the same row at column `512 + 4 j`, where `j` is the number of its events at
that pc before it, modulo 4 (`dequant_scaleLoc`, valid data: the data machine's element counter,
`Dequant.Data.InvD.pos`). Both are in block-use `v` of the tile: `v + 1` successful polls of
`rawReady b` and `v` arrivals on `rawFree b` before the load. Events of a row (pcs 2695 to 3594) are
no poll and no arrival (`dequant_rowQuiet`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow Dequant Dequant.Data

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- **An event of a row is no poll and no arrival**: a lane of warps 8-11's event at a pc of a
block's rows (a scale load, a raw load or a chunk store) that is no undefined behaviour is a read
or a write. -/
theorem dequant_rowQuiet (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j : Nat} {x : Event} (hx : X.get (g, j) = some x)
    (hub : ∀ f, x.kind ≠ .ub f) (hr : 2695 ≤ x.pc ∧ x.pc ≤ 3594) :
    ∀ l, okPoll l x = false ∧ arrivesOn l x = false := by
  have hrange : 2606 ≤ x.pc ∧ x.pc < 3611 := by omega
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw hx hub
  obtain ⟨d, n, rfl, -, ⟨hpcd, hk⟩, -, -⟩ := dequant_state hp hJ hi hev hpcσ hrange
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have key : (∃ a bs, x.kind = .rd a bs) ∨ (∃ a bs, x.kind = .wr a bs) →
      ∀ l, okPoll l x = false ∧ arrivesOn l x = false := fun h l => by
    rcases h with ⟨a, bs, h⟩ | ⟨a, bs, h⟩
    · exact ⟨V5.okPoll_notWait (by simp [h]), V5.arrivesOn_notArrive (by simp [h])⟩
    · exact ⟨V5.okPoll_notWait (by simp [h]), V5.arrivesOn_notArrive (by simp [h])⟩
  refine key ?_
  cases site with
  | scale r =>
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · exact .inl ⟨a, bs, hk⟩
    · exact absurd hk (hub f)
  | raw r s =>
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · exact .inl ⟨a, bs, hk⟩
    · exact absurd hk (hub f)
  | store r s =>
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · exact .inr ⟨a, bs, hk⟩
    · exact absurd hk (hub f)
  | _ =>
    exfalso
    simp only [Site.pc] at hpcd
    omega

/-- The barrier counts of a loop state of block `i` at a row site: slot `b`'s polls of `rawReady`
and `svDone` are `uses b (i + 1)`, its arrivals on `rawFree` and `dequantReady` `uses b i`. -/
private theorem slot_counts (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) {i : Nat} {d : Control.D}
    (h : LoopCounts L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) i)
    (hR : incR d.site = 1) (hS : incS d.site = 1) (hD : incD d.site = 0) (b : Fin 2) :
    okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = uses b (i + 1) ∧
      arrivals (mbarLoc L (g / L.block) (.rawFree b)) ((X.tr g).take k) = uses b i ∧
      okPolls (mbarLoc L (g / L.block) (.svDone b)) ((X.tr g).take k) = uses b (i + 1) ∧
      arrivals (mbarLoc L (g / L.block) (.dequantReady b)) ((X.tr g).take k) = uses b i := by
  obtain ⟨-, -, hn⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hn b
  simp only [wg2_okPolls hp hX hFw hw, wg2_arrivals hp hX hFw hw]
  simp only [MbarRow.loc, hR, hS, hD, incF, Nat.add_zero] at h1 h2 h3 h4 ⊢
  exact ⟨h1, h4, h2, h3⟩

/-- The block's slot is the slot of its index. -/
private theorem slot_of_counts {i : Nat} {d : Control.D}
    {n : Cnt → Nat} (h : LoopCounts L g d n i) : slotF d.sb = MbarRow.slot2 i := by
  rw [h.1, slotF_slot2]

/-- **A raw load's location** (a lane of warps 8-11): the load at `dqRawPc r s` reads eight bytes at
tile row `g % 128 / 8 + 16 r`, column `8 (g % 8) + 64 s` of a raw tile `b`, at use `v`. -/
theorem dequant_rawLoc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) {r s : Nat} (hr : r < 4) (hs : s < 8)
    (hpc : pc = dqRawPc r s) :
    ∃ (b : Fin 2) (v : Nat), a.size = 8 ∧
      a.loc.addr = L.sharedBase + (Region.raw b).lo +
        (576 * (g % 128 / 8 + 16 * r) + (g % 8 * 8 + 64 * s)) ∧
      okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.rawFree b)) ((X.tr g).take k) = v := by
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun _ h => by cases h
  have hrange : 2606 ≤ pc ∧ pc < 3611 := by rw [hpc]; unfold dqRawPc; split_ifs <;> omega
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, ⟨hpcd, hk⟩, hw1, hw2⟩ := dequant_state hp hJ hi hev hpcσ hrange
  have hc := hR (state_ub hX hσ he)
  rw [show (fun c => n (.dequant c)) = fun c => ((X.tr g).take k).countP (Dequant.cls c) from
    funext fun c => state_count hσ (.dequant c)] at hc
  have hc := hc (wg2_take_noUb hX he)
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hq : site.pc = dqRawPc r s := hpcd.symm.trans hpc
  cases site with
  | raw r' s' =>
    obtain ⟨rfl, rfl⟩ := raw_inj (r := r') (s := s') (r' := ⟨r, hr⟩) (i := ⟨s, hs⟩) hq
    obtain ⟨i, -, hi'⟩ := hc
    obtain ⟨h1, h2, -, -⟩ := slot_counts hp hX hFw ⟨hw1, hw2⟩ hi' rfl rfl rfl (slotF sb)
    have hsl : slotF sb = MbarRow.slot2 i := slot_of_counts hi'
    have h1' : uses (slotF sb) (i + 1) = uses (slotF sb) i + 1 := by
      rw [uses_succ, hsl]; simp
    rcases hk with ⟨a', bs', hk, hl, hsz⟩ | ⟨f, hk⟩
    · simp only [Kind.rd.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.rawRd_loc hp] at hl
      refine ⟨slotF sb, _, hsz, ?_, h1.trans h1', h2⟩
      rw [hl]; simp only [wsLoc, Region.lo]; omega
    · cases hk
  | scale r' => exact absurd hq (scale_ne_raw r' ⟨r, hr⟩ ⟨s, hs⟩)
  | store r' s' => exact absurd hq (store_ne_raw r' ⟨r, hr⟩ s' ⟨s, hs⟩)
  | _ =>
    exfalso
    simp only [Site.pc] at hq
    unfold dqRawPc at hq
    split_ifs at hq <;> omega

/-- **A scale load's location** (valid data): the load at `dqScalePc r` reads four bytes at tile row
`g % 128 / 8 + 16 r`, column `512 + 4 j` of a raw tile `b`, at use `v`, where `j` is the number of
the lane's earlier events at that pc modulo 4. -/
theorem dequant_scaleLoc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) {r : Nat} (hr : r < 4) (hpc : pc = dqScalePc r)
    (hv : DqValid X g k) :
    ∃ (b : Fin 2) (v : Nat), a.size = 4 ∧
      a.loc.addr = L.sharedBase + (Region.raw b).lo + (576 * (g % 128 / 8 + 16 * r) + (512 + 4 *
        (((X.tr g).take k).countP (fun x => decide (x.pc = dqScalePc r)) % 4))) ∧
      okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.rawFree b)) ((X.tr g).take k) = v := by
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun _ h => by cases h
  have hrange : 2606 ≤ pc ∧ pc < 3611 := by rw [hpc]; unfold dqScalePc; omega
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, n, rfl, hR, ⟨hpcd, hk⟩, hw1, hw2⟩ := dequant_state hp hJ hi hev hpcσ hrange
  obtain ⟨st, hst, hI, -⟩ := followD hp hX hFw ⟨hw1, hw2⟩ he ⟨_, hσ⟩ hv k le_rfl
  have h1 := control_of_data hst
  rw [hσ] at h1
  obtain ⟨dD, nD, rfl, hdc⟩ : ∃ dD nD, st = (.inr ⟨.inl .dequant, dD⟩, nD) ∧ dD.c = d := by
    rcases deq_slot hFw ⟨hw1, hw2⟩ hg hst with ⟨b, hb⟩ | ⟨dD, hdD⟩
    · obtain ⟨q, nq⟩ := st
      obtain rfl : q = .inl b := hb
      simp [eraseThread, V5.SiteMachine.eraseSum] at h1
    · obtain ⟨q, nq⟩ := st
      obtain rfl : q = .inr ⟨.inl .dequant, dD⟩ := hdD
      simp [eraseThread, V5.SiteMachine.eraseSum, eraseValuePart, eraseFrag, dequantErase] at h1
      exact ⟨dD, nq, rfl, h1.1.symm⟩
  have hc := hR (state_ub hX hσ he)
  rw [show (fun c => n (.dequant c)) = fun c => ((X.tr g).take k).countP (Dequant.cls c) from
    funext fun c => state_count hσ (.dequant c)] at hc
  have hc := hc (wg2_take_noUb hX he)
  have hI' := hI dD rfl
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hq : site.pc = dqScalePc r := hpcd.symm.trans hpc
  cases site with
  | scale r' =>
    obtain rfl : r' = ⟨r, hr⟩ := scalePc_inj (r := r') (r' := ⟨r, hr⟩) (by
      rw [← scale_pc]; exact hq)
    obtain ⟨i, -, hi'⟩ := hc
    obtain ⟨h1, h2, -, -⟩ := slot_counts hp hX hFw ⟨hw1, hw2⟩ hi' rfl rfl rfl (slotF sb)
    have hsl : slotF sb = MbarRow.slot2 i := slot_of_counts hi'
    have h1' : uses (slotF sb) (i + 1) = uses (slotF sb) i + 1 := by
      rw [uses_succ, hsl]; simp
    have hpos := hI'.pos ⟨r, hr⟩
    rw [hdc] at hpos
    simp only [↓reduceIte] at hpos
    rw [List.countP_eq_length_filter] at *
    rcases hk with ⟨a', bs', hk, hl, hsz⟩ | ⟨f, hk⟩
    · simp only [Kind.rd.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.scale_loc hp] at hl
      refine ⟨slotF sb, _, hsz, ?_, h1.trans h1', h2⟩
      rw [hl, ← hpos]
      simp only [wsLoc, Region.lo, atPc]
      omega
    · cases hk
  | raw r' s' => exact absurd hq (raw_ne_scale r' ⟨r, hr⟩ s')
  | store r' s' => exact absurd hq (store_ne_scale r' ⟨r, hr⟩ s')
  | _ =>
    exfalso
    simp only [Site.pc] at hq
    unfold dqScalePc at hq
    omega

/-! ### Lists -/

private theorem atPc_cons (x : Event) (l : List Event) (p : Nat) :
    atPc (x :: l) p = (if x.pc = p then [x] else []) ++ atPc l p := by
  unfold atPc
  rw [List.filter_cons]
  by_cases h : x.pc = p <;> simp [h]

/-- The `i`-th event at pc `p` of a list is the event at an index whose prefix holds `i` of them. -/
private theorem atPc_idx : ∀ (l : List Event) (p i : Nat), i < (atPc l p).length →
    ∃ kj < l.length, ∃ x, l[kj]? = some x ∧ (atPc l p)[i]? = some x ∧
      (atPc (l.take kj) p).length = i := by
  intro l p
  induction l with
  | nil => intro i hi; simp [atPc] at hi
  | cons x l ih =>
    intro i hi
    rw [atPc_cons] at hi ⊢
    by_cases hx : x.pc = p
    · simp only [hx, ↓reduceIte, List.singleton_append, List.length_cons] at hi ⊢
      cases i with
      | zero => exact ⟨0, by simp, x, by simp, by simp, by simp [atPc]⟩
      | succ i =>
        obtain ⟨kj, hkj, y, h2, h3, h4⟩ := ih i (by omega)
        refine ⟨kj + 1, by simpa using hkj, y, by simpa using h2, by simpa using h3, ?_⟩
        rw [List.take_succ_cons, atPc_cons]; simpa [hx] using h4
    · simp only [hx, ↓reduceIte, List.nil_append] at hi ⊢
      obtain ⟨kj, hkj, y, h2, h3, h4⟩ := ih i hi
      refine ⟨kj + 1, by simpa using hkj, y, by simpa using h2, h3, ?_⟩
      rw [List.take_succ_cons, atPc_cons]; simpa [hx] using h4

/-- An event at pc `p` whose prefix holds `i` events at `p`, `i` at least the count of `l1`, lies
after `l1`. -/
private theorem idx_ge {l1 l2 : List Event} {p i kj : Nat} {x : Event}
    (hi : (atPc l1 p).length ≤ i) (hk : (l1 ++ l2)[kj]? = some x) (hx : x.pc = p)
    (hc : (atPc ((l1 ++ l2).take kj) p).length = i) : l1.length ≤ kj := by
  by_contra hlt
  have hkj : kj < l1.length := by omega
  have h1 : (l1 ++ l2)[kj]? = l1[kj]? := List.getElem?_append_left hkj
  rw [h1] at hk
  have h2 : (l1 ++ l2).take kj = l1.take kj := List.take_append_of_le_length (by omega)
  rw [h2] at hc
  have h3 : l1.take (kj + 1) = l1.take kj ++ [x] := by
    rw [List.take_add_one, hk]; rfl
  have h4 : (atPc (l1.take (kj + 1)) p).length ≤ (atPc l1 p).length :=
    ((List.take_sublist _ _).filter _).length_le
  rw [h3, atPc_eq hx, List.length_append, List.length_singleton, hc] at h4
  omega

/-- No poll and no arrival among the events after `l1`: the prefixes past `l1` count as the
whole list. -/
private theorem counts_take {l1 l2 : List Event} {kj : Nat} (hq : ∀ x ∈ l2, ∀ l,
    okPoll l x = false ∧ arrivesOn l x = false) (hk : l1.length ≤ kj) (l : Loc) :
    okPolls l ((l1 ++ l2).take kj) = okPolls l (l1 ++ l2) ∧
      arrivals l ((l1 ++ l2).take kj) = arrivals l (l1 ++ l2) := by
  have h0 : ∀ l' : List Event, (∀ x ∈ l', ∀ l, okPoll l x = false ∧ arrivesOn l x = false) →
      okPolls l l' = 0 ∧ arrivals l l' = 0 := fun l' h =>
    ⟨List.countP_eq_zero.mpr fun x hx => by simpa using (h x hx l).1,
      List.countP_eq_zero.mpr fun x hx => by simpa using (h x hx l).2⟩
  have h2 := h0 (l2.take (kj - l1.length)) fun x hx => hq x (List.mem_of_mem_take hx)
  have h3 := h0 l2 hq
  rw [List.take_append, List.take_of_length_le (by omega : l1.length ≤ kj)]
  simp only [okPolls, arrivals, List.countP_append] at h2 h3 ⊢
  omega

/-! ### The events of a row before a store -/

private theorem lastN_get {A : List Event} {n j : Nat} (hn : n ≤ A.length) :
    (lastN n A).length = n ∧ (lastN n A)[j]? = A[A.length - n + j]? := by
  refine ⟨lastN_length hn, ?_⟩
  unfold lastN
  rw [List.getElem?_drop]

/-- **The `j`-th of the last `n` events at pc `p` before event `k`**, when the last `n` all come
after
a point `l1` from which every event is a row event (`Since`): its index, its pc, its prefix count at
`p`, and that no poll and no arrival lies between it and event `k`. -/
private theorem pick_event (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {e : Event} (he : X.get (g, k) = some e) {p n j : Nat} (hj : j < n)
    (hs : Since ((X.tr g).take k) p n) :
    (lastAt X g k p n).length = n ∧ ∃ kj x, kj < k ∧ X.get (g, kj) = some x ∧ x.pc = p ∧
      (lastAt X g k p n)[j]? = some x ∧ (∀ f, x.kind ≠ .ub f) ∧
      (atPc ((X.tr g).take kj) p).length = (atPc ((X.tr g).take k) p).length - n + j ∧
      ∀ l, okPolls l ((X.tr g).take kj) = okPolls l ((X.tr g).take k) ∧
        arrivals l ((X.tr g).take kj) = arrivals l ((X.tr g).take k) := by
  obtain ⟨l1, l2, hl, hn, hr2⟩ := hs
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hlen : ((X.tr g).take k).length = k := by simp; omega
  have hq : ∀ x ∈ l2, ∀ l, okPoll l x = false ∧ arrivesOn l x = false := by
    intro x hx
    have hxl : x ∈ (X.tr g).take k := by rw [hl]; exact List.mem_append_right _ hx
    obtain ⟨j', hj', hget⟩ := mem_take_get hxl
    exact dequant_rowQuiet hp hX hFw hget (fun f h => by
      obtain ⟨pcx, kd⟩ := x; cases h; have := ubLast hX hget he; omega) (hr2 x hx)
  have hA : atPc ((X.tr g).take k) p = atPc l1 p ++ atPc l2 p := by
    rw [hl]; simp [atPc, List.filter_append]
  have hAl : (atPc ((X.tr g).take k) p).length = (atPc l1 p).length + (atPc l2 p).length := by
    rw [hA, List.length_append]
  obtain ⟨kj, hkj, x, hx1, hx2, hx3⟩ := atPc_idx ((X.tr g).take k) p
    ((atPc ((X.tr g).take k) p).length - n + j) (by omega)
  have hxpc : x.pc = p := by
    have := List.mem_of_getElem? hx2
    simpa [atPc] using (List.mem_filter.mp this).2
  have hge : l1.length ≤ kj := idx_ge (l1 := l1) (l2 := l2)
    (i := (atPc ((X.tr g).take k) p).length - n + j) (by omega)
    (by rw [← hl]; exact hx1) hxpc (by rw [← hl]; exact hx3)
  have hkk : kj < k := by omega
  have hget : X.get (g, kj) = some x := by
    have := List.getElem?_take_of_lt (l := X.tr g) hkk
    show (X.tr g)[kj]? = some x
    rw [← this]; exact hx1
  have htk : ((X.tr g).take k).take kj = (X.tr g).take kj := by
    rw [List.take_take]; congr 1; omega
  obtain ⟨hl4, hl5⟩ := lastN_get (A := atPc ((X.tr g).take k) p) (n := n) (j := j) (by omega)
  refine ⟨hl4, kj, x, hkk, hget, hxpc, ?_, fun f h => ?_, ?_, fun l => ?_⟩
  · exact hl5.trans hx2
  · obtain ⟨pcx, kd⟩ := x; cases h; have := ubLast hX hget he; omega
  · rw [← htk]; exact hx3
  · rw [← htk, hl]; exact counts_take hq hge l

/-- Two uses of a slot, one more than the other, are the block's slot. -/
private theorem slot_pick {b : Fin 2} {i v : Nat} (h1 : uses b (i + 1) = v + 1)
    (h2 : uses b i = v) : b = MbarRow.slot2 i := by
  by_contra h
  have := uses_succ b i
  simp only [h, ↓reduceIte] at this
  omega

/-- **The loads a chunk store consumes** (valid data): the store `(r, s)` of the lane into
dequantized tile `bw`, at use `u` (`u` arrivals on `dequantReady bw` before it), consumes a last raw
load and four last scale loads that are loads of its own block: after the `u + 1`-th poll of
`rawReady bw`, with no poll between them and the store. The raw load reads row
`g % 128 / 8 + 16 r`, column `8 (g % 8) + 64 s` of raw tile `bw`; scale load `j` (in trace order)
reads
the same row's column `512 + 4 j`. -/
theorem dequant_store_loads (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {a : Acc} {bs : List Byte} {r s : Nat} (hr : r < 4) (hs : s < 8)
    (he : X.get (g, k) = some ⟨dqStorePc r s, .wr a bs⟩) (hv : DqValid X g k) {bw : Fin 2}
    (hws : MemRow.WsAcc L (g / L.block) ((Region.dequant bw).lo + MemRow.dqChunk (g % 128) r s)
      16 a) :
    ∃ u : Nat, arrivals (mbarLoc L (g / L.block) (.dequantReady bw)) ((X.tr g).take k) = u ∧
      okPolls (mbarLoc L (g / L.block) (.rawReady bw)) ((X.tr g).take k) = u + 1 ∧
      (∃ (kr : Nat) (ar : Acc) (bsr : List (Option Byte)), kr < k ∧
        X.get (g, kr) = some ⟨dqRawPc r s, .rd ar bsr⟩ ∧
        lastAt X g k (dqRawPc r s) 1 = [⟨dqRawPc r s, .rd ar bsr⟩] ∧ ar.size = 8 ∧
        ar.loc.addr = L.sharedBase + (Region.raw bw).lo +
          (576 * (g % 128 / 8 + 16 * r) + (g % 8 * 8 + 64 * s)) ∧
        okPolls (mbarLoc L (g / L.block) (.rawReady bw)) ((X.tr g).take kr) = u + 1) ∧
      (lastAt X g k (dqScalePc r) 4).length = 4 ∧
      ∀ j < 4, ∃ (kj : Nat) (aj : Acc) (bsj : List (Option Byte)), kj < k ∧
        X.get (g, kj) = some ⟨dqScalePc r, .rd aj bsj⟩ ∧
        (lastAt X g k (dqScalePc r) 4)[j]? = some ⟨dqScalePc r, .rd aj bsj⟩ ∧ aj.size = 4 ∧
        aj.loc.addr = L.sharedBase + (Region.raw bw).lo +
          (576 * (g % 128 / 8 + 16 * r) + (512 + 4 * j)) ∧
        okPolls (mbarLoc L (g / L.block) (.rawReady bw)) ((X.tr g).take kj) = u + 1 := by
  have hub : ∀ f, Kind.wr a bs ≠ .ub f := fun _ h => by cases h
  have hrange : 2606 ≤ dqStorePc r s ∧ dqStorePc r s < 3611 := by
    unfold dqStorePc; split_ifs <;> omega
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, n, rfl, hR, ⟨hpcd, hk⟩, hw1, hw2⟩ := dequant_state hp hJ hi hev hpcσ hrange
  obtain ⟨st, hst, hI, -⟩ := followD hp hX hFw ⟨hw1, hw2⟩ he ⟨_, hσ⟩ hv k le_rfl
  have h1 := control_of_data hst
  rw [hσ] at h1
  obtain ⟨dD, nD, rfl, hdc⟩ : ∃ dD nD, st = (.inr ⟨.inl .dequant, dD⟩, nD) ∧ dD.c = d := by
    rcases deq_slot hFw ⟨hw1, hw2⟩ hg hst with ⟨b, hb⟩ | ⟨dD, hdD⟩
    · obtain ⟨q, nq⟩ := st
      obtain rfl : q = .inl b := hb
      simp [eraseThread, V5.SiteMachine.eraseSum] at h1
    · obtain ⟨q, nq⟩ := st
      obtain rfl : q = .inr ⟨.inl .dequant, dD⟩ := hdD
      simp [eraseThread, V5.SiteMachine.eraseSum, eraseValuePart, eraseFrag, dequantErase] at h1
      exact ⟨dD, nq, rfl, h1.1.symm⟩
  have hc := hR (state_ub hX hσ he)
  rw [show (fun c => n (.dequant c)) = fun c => ((X.tr g).take k).countP (Dequant.cls c) from
    funext fun c => state_count hσ (.dequant c)] at hc
  have hc := hc (wg2_take_noUb hX he)
  have hI' := hI dD rfl
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | store r' s' =>
    have hq : (Site.store r' s').pc = dqStorePc r s := hpcd.symm
    obtain ⟨rfl, rfl⟩ : r' = ⟨r, hr⟩ ∧ s' = ⟨s, hs⟩ := by
      have := r'.isLt; have := s'.isLt
      rw [Dequant.Data.store_pc] at hq
      unfold dqStorePc at hq
      refine ⟨Fin.ext (show r'.val = r from ?_), Fin.ext (show s'.val = s from ?_)⟩ <;>
        split_ifs at hq <;> omega
    obtain ⟨i, -, hi'⟩ := hc
    have hsc := slot_counts hp hX hFw ⟨hw1, hw2⟩ hi' rfl rfl rfl
    obtain ⟨hp1, ha1, -, hd1⟩ := hsc (slotF sb)
    have hsl : slotF sb = MbarRow.slot2 i := slot_of_counts hi'
    rcases hk with ⟨a', bs', hk, hl, hsz⟩ | ⟨f, hk⟩
    · simp only [Kind.wr.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.store_loc hp] at hl
      have hbw : bw = slotF sb := by
        have h := (hws.1.symm.trans hl)
        simp only [wsLoc, Loc.mk.injEq] at h
        have h2 := h.2.2
        revert h2
        cases sb <;> fin_cases bw <;> simp [slotF, Region.lo]
      subst hbw
      have hsite : dD.c.site = .store ⟨r, hr⟩ ⟨s, hs⟩ := by rw [hdc]
      have hpos := hI'.pos ⟨r, hr⟩
      rw [hsite, ite0_ne (fun h => by cases h)] at hpos
      have hsR := hI'.qrw ⟨r, hr⟩ ⟨s, hs⟩ (by rw [hsite]; simp [Done])
      have hsS := hI'.qsc ⟨r, hr⟩ (by rw [hsite]; simp [InRow])
      have hsr : (uses (slotF sb) (i + 1)) = uses (slotF sb) i + 1 := by
        rw [uses_succ, hsl]; simp
      refine ⟨uses (slotF sb) i, hd1, by rw [hp1, hsr], ?_, ?_⟩
      · obtain ⟨hlen, kr, x, hkr, hget, hxpc, hnth, hnoub, -, hq⟩ :=
          pick_event hp hX hFw he (p := dqRawPc r s) (n := 1) (j := 0) (by omega) hsR
        obtain ⟨-, ar, bsr, hkind, hsz8⟩ := dequant_raw_load hp hX hFw hget hnoub hr hs hxpc
        obtain ⟨pcx, kx⟩ := x
        simp only at hxpc hkind
        subst hxpc hkind
        obtain ⟨b, v, -, haddr, hpl, har⟩ := dequant_rawLoc hp hX hFw hget hr hs rfl
        obtain ⟨hpk, hak, -, -⟩ := hsc b
        rw [(hq _).1] at hpl
        rw [(hq _).2] at har
        obtain rfl : b = slotF sb :=
          (slot_pick (hpk.symm.trans hpl) (hak.symm.trans har)).trans hsl.symm
        have hv' : v = uses (slotF sb) i := by rw [← har, ha1]
        subst hv'
        obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
        rw [hy] at hnth
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hnth
        refine ⟨kr, ar, bsr, hkr, hget, by rw [hy, hnth], hsz8, haddr, ?_⟩
        rw [(hq _).1]; exact hpl
      · have hpos' : (atPc ((X.tr g).take k) (dqScalePc r)).length % 4 = 0 := hpos
        have h4 : 4 ≤ (atPc ((X.tr g).take k) (dqScalePc r)).length := by
          obtain ⟨l1, l2, hl, hn, -⟩ := hsS
          rw [hl]; simp only [atPc, List.filter_append, List.length_append] at hn ⊢
          omega
        refine ⟨(pick_event hp hX hFw he (p := dqScalePc r) (n := 4) (j := 0) (by omega)
          hsS).1, fun j hj => ?_⟩
        obtain ⟨-, kj, x, hkj, hget, hxpc, hnth, hnoub, hcnt, hq⟩ :=
          pick_event hp hX hFw he (p := dqScalePc r) (n := 4) (j := j) hj hsS
        obtain ⟨-, aj, bsj, hkind, hsz4⟩ := dequant_scale_load hp hX hFw hget hnoub hr hxpc
        obtain ⟨pcx, kx⟩ := x
        simp only at hxpc hkind
        subst hxpc hkind
        obtain ⟨b, v, -, haddr, hpl, har⟩ := dequant_scaleLoc hp hX hFw hget hr rfl
          (fun j' hj' e' he' => hv j' (by omega) e' he')
        have hcp : ((X.tr g).take kj).countP (fun x => decide (x.pc = dqScalePc r)) =
            (atPc ((X.tr g).take kj) (dqScalePc r)).length := List.countP_eq_length_filter
        rw [hcp, hcnt, show ((atPc ((X.tr g).take k) (dqScalePc r)).length - 4 + j) % 4 = j by
          omega] at haddr
        obtain ⟨hpk, hak, -, -⟩ := hsc b
        rw [(hq _).1] at hpl
        rw [(hq _).2] at har
        obtain rfl : b = slotF sb := (slot_pick (hpk.symm.trans hpl) (hak.symm.trans har)).trans
          hsl.symm
        have hv' : v = uses (slotF sb) i := by rw [← har, ha1]
        subst hv'
        refine ⟨kj, aj, bsj, hkj, hget, hnth, hsz4, haddr, ?_⟩
        rw [(hq _).1]; exact hpl
    · cases hk
  | scale r' =>
    exfalso
    have hq : (Site.scale r').pc = dqStorePc r s := hpcd.symm
    have := r'.isLt
    simp only [Site.pc, rowBase] at hq
    unfold dqStorePc at hq
    split_ifs at hq <;> omega
  | raw r' s' =>
    exfalso
    have hq : (Site.raw r' s').pc = dqStorePc r s := hpcd.symm
    have := r'.isLt; have := s'.isLt
    simp only [Site.pc, rowBase] at hq
    unfold dqStorePc at hq
    split_ifs at hq <;> omega
  | _ =>
    exfalso
    simp only [Site.pc] at hpcd
    unfold dqStorePc at hpcd
    split_ifs at hpcd <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 2's memory accesses

`memRow_dequant` (`MemRow.Dequant`): from the event table (`Dequant/Ev.lean`), whose addresses
are the control machine's registers: the chunk store `(r, s)` writes the 16 bytes at
`%r2014 + 2048 r + 8192 s` (`store_loc`: `dequant b`'s chunk `dqChunk i r s`, `i` the lane's
index in its warpgroup), the scale read element `j` of row `r` reads 4 bytes at
`%r2338 + 512 + 9216 r + 4 j`, the raw read `(r, s)` 8 bytes at `%r2338 + %r59 + 9216 r + 64 s`,
all in `raw b` (`scale_in`, `raw_in`); `%r2338` is `raw b`'s row `i / 8` (576 bytes a row),
`%r59` the lane's word `8 (i % 8)` in its row. The lane's registers `%r58`, `%r59`, `%r60` as
numbers: `lane_tab` (evaluated for the 384 thread indices). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MemRow Dequant
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

open Dequant in
private theorem not_mem {e : Event} {K : Kind} (h : e.kind = K)
    (h1 : ∀ a bs, K ≠ .rd a bs := by simp) (h2 : ∀ a bs, K ≠ .nc a bs := by simp)
    (h3 : ∀ a bs, K ≠ .wr a bs := by simp) (h4 : ∀ a o n, K ≠ .rmw a o n := by simp) :
    ¬ MemEvent e := by
  rintro (⟨a, bs, h'⟩ | ⟨a, bs, h'⟩ | ⟨a, bs, h'⟩ | ⟨a, o, n, h'⟩)
  · exact h1 a bs (h ▸ h')
  · exact h2 a bs (h ▸ h')
  · exact h3 a bs (h ▸ h')
  · exact h4 a o n (h ▸ h')

/-- **Row `MemRow.Dequant`**: a memory event of a warpgroup-2 lane at a pc of its code is a
length read (`.nc`), a shared read in a raw buffer of its CTA, or the 16-byte store of one of
its chunks of a dequantized tile of its CTA. -/
theorem memRow_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Dequant P L X := by
  intro g k e _ he hat hmem
  obtain ⟨-, -, hlo, hhi⟩ := hat
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => (not_mem h) hmem
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc ⟨hlo, hhi⟩
  have hc : g % 128 / 8 * 576 ≤ 15 * 576 := Nat.mul_le_mul_right _ (by omega)
  have h8 : g % 8 * 8 ≤ 56 := by omega
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | lenA | lenB =>
    rcases hk with ⟨a, bs, hk⟩ | ⟨f, hk⟩
    · exact .inl ⟨a, bs, hk⟩
    · exact absurd hk (hub f)
  | scale r =>
    have hel : el < 4 := hi
    have hr := r.isLt
    rcases hk with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hk⟩
    · rw [Dequant.scale_loc hp] at hl
      refine .inr (.inl ⟨a, bs, slotF sb, hk, wsAcc_in ⟨hl, hs⟩ ?_ ?_⟩) <;>
        simp only [Region.lo, Region.size] <;> omega
    · exact absurd hk (hub f)
  | raw r s =>
    have hr := r.isLt
    have hs' := s.isLt
    rcases hk with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hk⟩
    · rw [Dequant.rawRd_loc hp] at hl
      refine .inr (.inl ⟨a, bs, slotF sb, hk, wsAcc_in ⟨hl, hs⟩ ?_ ?_⟩) <;>
        simp only [Region.lo, Region.size] <;> omega
    · exact absurd hk (hub f)
  | store r s =>
    rcases hk with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hk⟩
    · rw [Dequant.store_loc hp] at hl
      exact .inr (.inr ⟨a, bs, slotF sb, r, s, hk, hl, hs⟩)
    · exact absurd hk (hub f)
  | smr => obtain ⟨_, hk⟩ := hk; exact absurd hmem (not_mem hk)
  | wq | wraw | wsv =>
    rcases hk with ⟨_, hk⟩ | ⟨f, hk⟩
    · exact absurd hmem (not_mem hk)
    · exact absurd hk (hub f)
  | fpx | arrD | arrF | bar | exit => exact absurd hmem (not_mem hk)

/-- **No access of the dequantizer covers an mbarrier's bytes** (the dequantizer part of
`bytes`): it is a non-coherent read, or a shared access in a raw block or a dequantized tile,
below the first mbarrier of the lane's CTA. -/
theorem dq_mem_noMbar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hat : MbarRow.DequantAt L g e.pc) (hm : MemRow.MemEvent e) :
    (∃ a bs, e.kind = .nc a bs) ∨ ∃ a : Acc, ((∃ bs, e.kind = .rd a bs) ∨ ∃ bs, e.kind = .wr a bs) ∧
      a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  rcases memRow_dequant hp hX hFw hg he hat hm with h | ⟨a, bs, b, hk, hs, hc, hlo, hhi⟩ |
    ⟨a, bs, b, r, s, hk, hl, hsz⟩
  · exact .inl h
  · refine .inr ⟨a, .inl ⟨bs, hk⟩, hs, hc, by omega, ?_⟩
    fin_cases b <;> simp only [Region.lo, Region.size] at hhi ⊢ <;> omega
  · have hb := dqChunk_lt (i := g % 128) (Nat.mod_lt _ (by decide)) r.isLt s.isLt
    refine .inr ⟨a, .inr ⟨bs, hk⟩, by rw [hl]; rfl, by rw [hl]; rfl, by rw [hl]; simp [wsLoc], ?_⟩
    rw [hl, hsz]
    fin_cases b <;> simp only [wsLoc, Region.lo] <;> omega

/-- The slot counts of a loop state of block `i` past its raw-ready poll: `uses b i + 1`
successful polls of `rawReady b` and `uses b i` arrivals on `rawFree b`, `b` the block's slot. -/
private theorem rd_counts (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k i : Nat} {d : Control.D}
    (hw : 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12)
    (h : LoopCounts L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) i)
    (hinc : incR d.site = 1) :
    okPolls (mbarLoc L (g / L.block) (.rawReady (slotF d.sb))) ((X.tr g).take k) =
        uses (slotF d.sb) i + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.rawFree (slotF d.sb))) ((X.tr g).take k) =
        uses (slotF d.sb) i := by
  obtain ⟨hsb, -, hn⟩ := h
  obtain ⟨h1, -, -, h4⟩ := hn (slotF d.sb)
  rw [wg2_okPolls hp hX hFw hw, wg2_arrivals hp hX hFw hw]
  simp only [MbarRow.loc] at h1 h4
  rw [h1, h4, hinc, uses_succ]
  simp [incF, hsb, slotF_slot2]

/-- **The use of a raw read, with its place**: a shared read of a dequant lane covers bytes of
`raw b` of its CTA, tile row `R` (576 bytes each) from column `c0` with `c0 + size ≤ 528` (a raw
word, size 8, ends by 512; a scale element, size 4, starts at 512 or later), after
`v + 1` successful polls of `rawReady b` and `v` arrivals on `rawFree b` (block `i` of the read
uses slot `b = i % 2`, after its poll and before its release). -/
theorem dequant_rd (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.DequantAt L g pc) :
    ∃ b : Fin 2, MemRow.SharedIn L (g / L.block) (.raw b) a ∧
      (∃ R c0, a.loc.addr = L.sharedBase + (Region.raw b).lo + (576 * R + c0) ∧
        c0 + a.size ≤ 528 ∧ (a.size = 8 → c0 + 8 ≤ 512) ∧ (a.size = 4 → 512 ≤ c0)) ∧ ∃ v,
      okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.rawFree b)) ((X.tr g).take k) = v := by
  obtain ⟨hw1, hw2, hlo, hhi⟩ := hat
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc ⟨hlo, hhi⟩
  have hc := hR (state_ub hX hσ he)
  rw [show (fun c => n (.dequant c)) = fun c => ((X.tr g).take k).countP (Dequant.cls c) from
    funext fun c => state_count hσ (.dequant c)] at hc
  have hc := hc (wg2_take_noUb hX he)
  have hci : g % 128 / 8 * 576 ≤ 15 * 576 := Nat.mul_le_mul_right _ (by omega)
  have h8 : g % 8 * 8 ≤ 56 := by omega
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | scale r =>
    have hel : el < 4 := hi
    have hr := r.isLt
    obtain ⟨i, -, hi⟩ := hc
    obtain ⟨h1, h2⟩ := rd_counts hp hX hFw ⟨hw1, hw2⟩ hi rfl
    rcases hk with ⟨a', bs', hk, hl, hs⟩ | ⟨f, hk⟩
    · simp only [Kind.rd.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.scale_loc hp] at hl
      refine ⟨slotF sb, wsAcc_in ⟨hl, hs⟩ ?_ ?_, ⟨g % 128 / 8 + 16 * r.val, 512 + 4 * el,
        ?_, ?_, ?_, ?_⟩, _, h1, h2⟩
      · simp only [Region.lo]; omega
      · simp only [Region.lo, Region.size]; omega
      · rw [hl]; simp only [wsLoc, Region.lo]; omega
      · rw [hs]; omega
      · intro h8; rw [hs] at h8; omega
      · intro _; omega
    · cases hk
  | raw r s =>
    have hr := r.isLt
    have hs' := s.isLt
    obtain ⟨i, -, hi⟩ := hc
    obtain ⟨h1, h2⟩ := rd_counts hp hX hFw ⟨hw1, hw2⟩ hi rfl
    rcases hk with ⟨a', bs', hk, hl, hs⟩ | ⟨f, hk⟩
    · simp only [Kind.rd.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.rawRd_loc hp] at hl
      refine ⟨slotF sb, wsAcc_in ⟨hl, hs⟩ ?_ ?_, ⟨g % 128 / 8 + 16 * r.val,
        g % 8 * 8 + 64 * s.val, ?_, ?_, ?_, ?_⟩, _, h1, h2⟩
      · simp only [Region.lo]; omega
      · simp only [Region.lo, Region.size]; omega
      · rw [hl]; simp only [wsLoc, Region.lo]; omega
      · rw [hs]; omega
      · intro _; omega
      · intro h4; rw [hs] at h4; omega
    · cases hk
  | lenA | lenB => rcases hk with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | store r s => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | wq | wraw | wsv => rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | smr => obtain ⟨_, hk⟩ := hk; cases hk
  | fpx | arrD | arrF | bar | exit => cases hk

/-- **The use of a raw read**: a shared read of a dequant lane covers bytes of `raw b` of its
CTA, after `v + 1` successful polls of `rawReady b` and `v` arrivals on `rawFree b`. -/
theorem dequant_rdUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.DequantAt L g pc) :
    ∃ b : Fin 2, MemRow.SharedIn L (g / L.block) (.raw b) a ∧ ∃ v,
      okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.rawFree b)) ((X.tr g).take k) = v := by
  obtain ⟨b, h, -, v, h1, h2⟩ := dequant_rd hp hX hFw he hat
  exact ⟨b, h, v, h1, h2⟩

/-- The slot counts of a loop state of block `i` at a store: `uses b i + 1` successful polls of
`svDone b` and `uses b i` arrivals on `dequantReady b`, `b` the block's slot. -/
private theorem wr_counts (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k i : Nat} {d : Control.D}
    (hw : 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12)
    (h : LoopCounts L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) i)
    (hS : incS d.site = 1) (hD : incD d.site = 0) :
    okPolls (mbarLoc L (g / L.block) (.svDone (slotF d.sb))) ((X.tr g).take k) =
        uses (slotF d.sb) i + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.dequantReady (slotF d.sb))) ((X.tr g).take k) =
        uses (slotF d.sb) i := by
  obtain ⟨hsb, -, hn⟩ := h
  obtain ⟨-, h2, h3, -⟩ := hn (slotF d.sb)
  rw [wg2_okPolls hp hX hFw hw, wg2_arrivals hp hX hFw hw]
  simp only [MbarRow.loc] at h2 h3
  rw [h2, h3, hS, hD, uses_succ]
  simp [hsb, slotF_slot2]

/-- **The use of a chunk store**: a dequant lane's write is a 16-byte chunk of the dequantized
tile `b` of its CTA, after `u + 1` successful polls of `svDone b` and `u` arrivals on
`dequantReady b`. -/
theorem dequant_wrUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.DequantAt L g pc) :
    ∃ (b : Fin 2) (r : Fin 4) (s : Fin 8) (u : Nat),
      MemRow.WsAcc L (g / L.block) ((Region.dequant b).lo + MemRow.dqChunk (g % 128) r s) 16 a ∧
      okPolls (mbarLoc L (g / L.block) (.svDone b)) ((X.tr g).take k) = u + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.dequantReady b)) ((X.tr g).take k) = u ∧
      u < ringUses 2 b.val (blocksOf P L (g / L.block)) := by
  obtain ⟨hw1, hw2, hlo, hhi⟩ := hat
  have hub : ∀ f, Kind.wr a bs ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc ⟨hlo, hhi⟩
  have hc := hR (state_ub hX hσ he)
  rw [show (fun c => n (.dequant c)) = fun c => ((X.tr g).take k).countP (Dequant.cls c) from
    funext fun c => state_count hσ (.dequant c)] at hc
  have hc := hc (wg2_take_noUb hX he)
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | store r s =>
    obtain ⟨i, hwd, hi'⟩ := hc
    obtain ⟨h1, h2⟩ := wr_counts hp hX hFw ⟨hw1, hw2⟩ hi' rfl rfl
    have hR' := deq_rounds hp hX hσ rfl
    have hlt := hwd.1
    rw [hR'] at hlt
    have hsl := hi'.1
    have hu : uses (slotF sb) i = i / 2 := by
      simp only at hsl
      rw [hsl, slotF_slot2, uses_slot]
    rcases hk with ⟨a', bs', hk, hl, hs⟩ | ⟨f, hk⟩
    · simp only [Kind.wr.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.store_loc hp] at hl
      refine ⟨slotF sb, r, s, _, ⟨hl, hs⟩, h1, h2, ?_⟩
      simp only at hsl
      rw [hu, hsl, slotF_slot2]
      simp only [MbarRow.slot2, ringUses]
      omega
    · cases hk
  | lenA | lenB => rcases hk with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | scale r => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | raw r s => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | wq | wraw | wsv => rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | smr => obtain ⟨_, hk⟩ := hk; cases hk
  | fpx | arrD | arrF | bar | exit => cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from Tmem.lean
/-! # Warpgroup 2 fires no `tcgen05` event

`tmemRow_dequant`: no event of warpgroup 2's shape table (`Dequant/Ev.lean`, through
`dequant_at`) is a `tcgen05` event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Dequant`**. -/
theorem tmemRow_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Dequant P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, -, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, -⟩ :=
    dequant_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hlo, hhi⟩
  obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
  cases site <;>
    simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv, hk] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # Warpgroup 2's `.nc` reads are allocated

Warpgroup 2's two `.nc` reads are its length loads (pcs 2620 and 2630), whose pointers are set
(`deqWordsOk`): each reads the four bytes of its row of the array (`Dequant.Control.topk_read`,
`Dequant.Control.extra_read`), which `Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Warpgroup 2's `.nc` read covers allocated bytes only.** -/
theorem dequant_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : DequantAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, -, hlo, hhi⟩ := hat
  obtain ⟨d, ⟨-, hK⟩, hA, hB, t, ins, o, hat', hinv, hc', hf⟩ :=
    RoleView.dequant_fired_at hp hX hFw he hub ⟨hlo, hhi⟩
  have hs : d.site = .lenA ∨ d.site = .lenB := by
    unfold Dequant.EvK at hK
    revert hK
    generalize d.site = s
    intro hK
    cases s <;> simp [Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv, hk] at hK ⊢
  rcases hs with hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (hA hs)
    obtain ⟨bs', hr⟩ := Dequant.Control.topk_read hp hx hs hat' hinv hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
  · obtain ⟨x, hx⟩ := len_ptr (hB hs)
    obtain ⟨bs', hr⟩ := Dequant.Control.extra_read hp hx hs hat' hinv hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NoUb.lean
/-! # Warpgroup 2 makes no undefined behaviour

`dequant_noUb`: an event fired from a state of warpgroup 2 of a followed lane is no undefined
behaviour, and the machine stops at it only if it is the exit, when the data the lane read is valid
before every event (`hdq`, from the lane's own events being no undefined behaviour:
`Protocol/Values/DqValid.lean`).

The state before the event of the data thread machine is strictly good and fires the event from its
site's template (`dq_strict`: the step before it is strict, by the startup's or by
`dataStepFor_all`), so each site's template is no fault: the set-up and the barrier by the shape
table, the polls and the shared accesses at aligned addresses of the lane (`dq_nonub`), the length
loads through a set pointer (`deq_words`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Dequant

/-- The set-up's pointers are set at the length loads (from the words the state has recorded). -/
private theorem lenOk_of_words {d : Control.D} (h : deqWordsOk P L g d) : LenOk P d := by
  constructor
  · intro hs
    simp only [deqWordsOk, hs] at h
    exact h.1
  · intro hs
    simp only [deqWordsOk, hs] at h
    exact h.1


/-- The machine stops at a warpgroup-2 event only at the exit. -/
private theorem stop_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Control.D} {n : Cls → Nat} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .dequant, d⟩, n)))
    (hnu : ∀ f, e.kind ≠ .ub f) (h : Control.succ P L g d e = none) : e.kind = .exit := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := deq_fired hp hX he hnu hσ
  have hok := deq_words hp hX hσ d n rfl
  obtain ⟨-, hk⟩ := shape (w := warpW L g) hp hat hi hc hf
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | exit => simpa [EvK] using hk
  | lenA =>
    simp only [deqWordsOk] at hok
    rw [Control.deq_topk hp hX he hat hi hc hf hok.1 rfl] at h
    simp at h
  | lenB =>
    simp only [deqWordsOk] at hok
    rw [Control.deq_extra hp hX he hat hi hc hf hok.1 rfl] at h
    simp at h
  | smr | fpx | arrD | arrF | bar | store _ _ => simp [Control.succ] at h
  | wq =>
    simp only [EvK, PollEv] at hk
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · simp [Control.succ, hk] at h
    · exact absurd hk (hnu f)
  | wraw | wsv =>
    simp only [EvK, PollEv] at hk
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · simp [Control.succ, Control.poll, hk] at h
    · exact absurd hk (hnu f)
  | scale _ =>
    simp only [EvK, LoadEv] at hk
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · simp [Control.succ, hk] at h
    · exact absurd hk (hnu f)
  | raw _ _ =>
    simp only [EvK, LoadEv] at hk
    rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · simp [Control.succ, Control.dataRd, hk] at h
    · exact absurd hk (hnu f)

end Dequant


open Dequant Dequant.Data in
/-- **Warpgroup 2 makes no undefined behaviour.** -/
theorem dequant_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hdq : ∀ g k, NoUbBefore X g k → DqValid X g k)
    (g k : Nat) (e : Event) (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .dequant) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  cases hr with
  | dequant d n =>
  have hg := V5.Frame.lt_of_get hX he
  have hJ := (follow_iff.mp hFw g hg k).2 _ hσ
  have hw : 8 ≤ warp L g ∧ warp L g < 12 := by
    obtain ⟨-, -, -, hg2⟩ := hJ
    have hg3 : wgOf L g = 2 := hg2
    simp only [wgOf, tidOf] at hg3
    simp only [warp]
    omega
  have hk := noUbBefore_of_get hX he
  have hv := hdq g k hk
  obtain ⟨st, hst, -, -⟩ := followD hp hX hFw hw he ⟨_, hσ⟩ hv k le_rfl
  have h1 := control_of_data hst
  rw [hσ] at h1
  obtain ⟨dD, nD, rfl, hdc⟩ : ∃ dD nD, st = (.inr ⟨.inl .dequant, dD⟩, nD) ∧ dD.c = d := by
    rcases deq_slot hFw hw hg hst with ⟨b, hb⟩ | ⟨dD, hdD⟩
    · obtain ⟨q, nq⟩ := st
      obtain rfl : q = .inl b := hb
      simp [eraseThread, V5.SiteMachine.eraseSum] at h1
    · obtain ⟨q, nq⟩ := st
      obtain rfl : q = .inr ⟨.inl .dequant, dD⟩ := hdD
      simp [eraseThread, V5.SiteMachine.eraseSum, eraseValuePart, eraseFrag, dequantErase] at h1
      exact ⟨dD, nq, rfl, h1.1.symm⟩
  obtain ⟨t, o, ins, hgood, hc, hf⟩ := valueThread_strict_site hp
    hX he hst (fun j dj ej hj hej hs hn =>
      dq_prev hp hX hFw hw hj he hv (fun f ej' hget => hk.ne (by omega) hget f) hej hs hn)
  have hlen : LenOk P dD.c := by
    rw [hdc]
    exact lenOk_of_words (deq_words hp hX hσ d n rfl)
  have hnu := dq_nonub (w := warpW L g) hp dD hlen hgood.1 hgood.2 hc hf
  refine ⟨hnu, fun hs => ?_⟩
  have h1' := thread_counted_next_dead.mp (next_none_of_stops he hσ hs)
  have h2 : Control.succ P L g d e = none := by
    rw [V5.SiteMachine.branch_next_inr] at h1'
    exact Option.map_eq_none_iff.mp h1'
  exact stop_exit hp hX he hσ hnu h2

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

-- domain: consistent
public section

/-! # A dequant lane's store follows its Q poll

A dequant lane enters its block loop only through the successful poll of `qUtccp` at pc 2644
(site `wq`); every state of the loop is reached from `wq` by that poll or from a loop state, so a
loop event, in particular a chunk store, follows the lane's poll of `qUtccp` in program order
(`dequant_qPoll`), which the Q ring's query copy is observed by (`qUtccp_observes`). The walk is
`deq_pred` backwards from the state of the store. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The sites of the block loop. -/
private def LoopSite : Dequant.Site → Bool
  | .wraw | .wsv | .scale _ | .raw _ _ | .store _ _ | .fpx | .arrD | .arrF => true
  | _ => false

/-- A loop state follows a loop state, or the Q poll's state on the poll's event. -/
private theorem succ_loop {d' d : Dequant.Control.D} {f : Event}
    (h : Dequant.Control.succ P L g d' f = some (some d)) (hd : LoopSite d.site = true) :
    LoopSite d'.site = true ∨ (d'.site = .wq ∧ ∃ x y a b, f.kind = .wait x y true a b) := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d'
  cases site
  case wq =>
    right
    refine ⟨rfl, ?_⟩
    obtain ⟨pc, k⟩ := f
    cases k <;> simp only [Dequant.Control.succ] at h <;> try (cases h; done)
    rename_i x y ok a b
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [LoopSite] at hd
    · exact ⟨x, y, a, b, rfl⟩
  all_goals
    simp only [Dequant.Control.succ, Dequant.Control.poll, Dequant.Control.dataRd,
      Dequant.Control.afterSmr, Dequant.Control.afterA,
      Dequant.Control.advance, Dequant.Control.scaleNext, ncWordNext] at h
    repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst h
    all_goals simp [LoopSite] at hd ⊢

/-- **The loop states follow the Q poll**: a state of the block loop at index `i ≤ k` of a lane
with an event at `k` follows the lane's successful poll of `qUtccp` at pc 2644. -/
private theorem loop_qpoll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    ∀ i, i ≤ k → ∀ (d : Dequant.Control.D) (n : Cls → Nat),
      threadStateAt P L X g i = some (some (.inr ⟨.inl .dequant, d⟩, n)) →
      LoopSite d.site = true →
      ∃ j < i, X.get (g, j) =
        some ⟨2644, .wait (mbarLoc L (g / L.block) .qUtccp) 0 true true .cta⟩ := by
  intro i
  induction i with
  | zero =>
    intro _ d n hs
    obtain ⟨i', hi'⟩ := deq_pred_index hs
    omega
  | succ i ih =>
    intro hik d n hs hd
    obtain ⟨f, hf, hub⟩ := deq_earlier_ev hX he (by omega : i < k)
    obtain ⟨d', n', hs', hsucc⟩ := deq_pred hFw hg hf hs
      (by intro h; rw [h] at hd; simp [LoopSite] at hd)
    rcases succ_loop hsucc hd with h1 | ⟨hwq, x, y, a, b, hk⟩
    · obtain ⟨j, hj, hget⟩ := ih (by omega) d' n' hs' h1
      exact ⟨j, by omega, hget⟩
    · refine ⟨i, by omega, ?_⟩
      obtain ⟨hpc, hk'⟩ := deq_ev hp hX hFw hf hub hs'
      obtain ⟨pc, kd⟩ := f
      simp only [Dequant.EvK, hwq, Dequant.PollEv] at hk' hpc hk
      subst hk
      rcases hk' with ⟨ok, hk'⟩ | ⟨f', hk'⟩
      · simp only [Kind.wait.injEq] at hk'
        obtain ⟨h1, h2, -, h3, h4⟩ := hk'
        subst h1 h3 h4
        have h5 : (truncBits 32 (Word.i32 0)).toNat % 2 = 0 := by decide
        rw [h5] at h2
        subst h2
        rw [hpc, Dequant.q_loc hp] at hf
        exact hf
      · cases hk'

/-- **A dequant lane's store follows its poll of `qUtccp`**: a store of a lane of warpgroup 2 at
a pc of its code is preceded in program order by the lane's successful poll of `qUtccp` of its
CTA at pc 2644. -/
theorem dequant_qPoll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : DequantAt L g pc) :
    ∃ j < k, X.get (g, j) =
      some ⟨2644, .wait (mbarLoc L (g / L.block) .qUtccp) 0 true true .cta⟩ := by
  obtain ⟨-, -, hlo, hhi⟩ := hat
  have hg := V5.Frame.lt_of_get hX he
  have hub : ∀ fl, Kind.wr a bs ≠ .ub fl := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc
    ⟨hlo, hhi⟩
  have hl : LoopSite d.site = true := by
    obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
    cases site <;>
      simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv, LoopSite] at hk ⊢
  exact loop_qpoll hp hX hFw hg he k le_rfl d n hσ hl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from Bar.lean
/-! # Warpgroup 2's named barrier

`dequant_bar`: a named-barrier event of a lane of warps 8–11 at a pc of warpgroup 2's code is
`everyone_sync` at pc 3610: barrier 12 of the whole CTA, `bar.sync`, without a thread count (the
code's count register holds 384 = `L.block`, recorded as `none`: `BarRow.recCnt`).
`barRow_dequant`: the row `BarRow.Dequant`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier event at a warpgroup-2 pc is `bar.sync 12` of the CTA at pc 3610.** -/
theorem dequant_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.DequantAt L g e.pc) (hb : Execution.isBar e = true) :
    e.pc = 3610 ∧ e.kind = .bar 12 none .sync := by
  obtain ⟨-, -, hlo, hhi⟩ := hat
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    obtain ⟨d, -, ⟨hpc, hk⟩, -⟩ := dequant_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
    obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
    cases site <;>
      simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk
    case bar => exact ⟨hpc, by rw [hk.1, hk.2.1, hk.2.2]⟩
  | _ => simp [Execution.isBar] at hb

/-- **Row `BarRow.Dequant`**: a barrier event of a lane of warpgroup 2 is `everyone_sync` at
3610. -/
theorem barRow_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Dequant P L X := fun _ he hat hb =>
  dequant_bar hp hX hFw he hat hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mbar.lean
/-! # Warpgroup 2's mbarrier row

`mbarRow_dequant`: an event of a warpgroup-2 lane at a pc of its code that names an mbarrier is
fired from a warpgroup-2 state (`dequant_at`, `Common/Where.lean`) whose site is one of the
role's mbarrier sites, on the site's object (`Dequant/Objs.lean`); the reference invariant's
counts are the lane's prefix counts of successful polls and arrivals (`wg2_okPolls`,
`wg2_arrivals`, `Common/DequantLane.lean`): in block `i` each family's two slots were used `i`
times, slot `i % 2` of them `i / 2` times, which give the ring slots and parities of
`DequantUse`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MbarRow.Dequant`**: every event of a warpgroup-2 lane at a pc of its code that names an
mbarrier is one of `DequantUse`. -/
theorem mbarRow_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Dequant P L X := by
  intro g k e l _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  obtain ⟨hw8, hw12, hr1, hr2⟩ := hat
  obtain ⟨d, hR, hev, hw⟩ := dequant_at hp hX hFw he hub ⟨hr1, hr2⟩
  have hc := hR (wg2_take_noUb hX he)
  have hP := wg2_okPolls hp hX hFw hw k
  have hA := wg2_arrivals hp hX hFw hw k
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | wq =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' := hm.trans (Dequant.q_loc hp)
      obtain ⟨h0, -⟩ := hc
      dsimp only at h0
      refine .qWait rfl hl' ⟨ok, by rw [hm]; rfl⟩ ?_
      rw [hP, hl']
      exact h0
    · exact absurd hk (hub f)
  | wraw =>
    obtain ⟨i, -, hsb, hpb, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hpb hn
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have h2 : polls2 L g .rawReady ((X.tr g).take k) = i := by
        unfold polls2
        rw [hP, hP, (hn 0).1, (hn 1).1]
        exact Dequant.uses_sum i
      have hl' : l = loc L g (.rawReady (slot2 i)) := by
        rw [hm, Dequant.raw_loc hp, hsb, Dequant.slotF_slot2]
      refine .rawWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [← hm, hP, hl', (hn _).1, Dequant.rawPar_bit, hpb]
      simp only [Dequant.incR, Nat.add_zero, Dequant.uses_slot, decide_eq_true_eq]
      congr 1
      split_ifs <;> omega
    · exact absurd hk (hub f)
  | wsv =>
    obtain ⟨i, -, hsb, hpb, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hpb hn
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have h2 : polls2 L g .svDone ((X.tr g).take k) = i := by
        unfold polls2
        rw [hP, hP, (hn 0).2.1, (hn 1).2.1]
        exact Dequant.uses_sum i
      have hl' : l = loc L g (.svDone (slot2 i)) := by
        rw [hm, Dequant.sv_loc hp, hsb, Dequant.slotF_slot2]
      refine .svWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [← hm, hP, hl', (hn _).2.1, Dequant.svPar_bit, hpb]
      simp only [Dequant.incS, Nat.add_zero, Dequant.uses_slot, decide_eq_true_eq]
      congr 1
      split_ifs <;> omega
    · exact absurd hk (hub f)
  | arrD =>
    obtain ⟨i, -, hsb, -, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hn
    simp only [Dequant.EvK] at hk
    subst hk
    simp only [MbarRow.Names] at hm
    have h2 : arrs2 L g .dequantReady ((X.tr g).take k) = i := by
      unfold arrs2
      rw [hA, hA, (hn 0).2.2.1, (hn 1).2.2.1]
      exact Dequant.uses_sum i
    have hl' : l = loc L g (.dequantReady (slot2 i)) := by
      rw [hm, Dequant.ready_loc hp, hsb, Dequant.slotF_slot2]
    exact .readyArrive rfl (by rw [h2]; exact hl') (by rw [hm]; rfl)
  | arrF =>
    obtain ⟨i, -, hsb, -, hn⟩ := hc
    dsimp only [Dequant.SlotCounts] at hsb hn
    simp only [Dequant.EvK] at hk
    subst hk
    simp only [MbarRow.Names] at hm
    have h2 : arrs2 L g .rawFree ((X.tr g).take k) = i := by
      unfold arrs2
      obtain ⟨-, -, -, h0⟩ := hn 0
      obtain ⟨-, -, -, h1⟩ := hn 1
      rw [hA, hA, h0, h1]
      exact Dequant.uses_sum i
    have hl' : l = loc L g (.rawFree (slot2 i)) := by
      rw [hm, Dequant.free_loc hp, hsb, Dequant.slotF_slot2]
    exact .freeArrive rfl (by rw [h2]; exact hl') (by rw [hm]; rfl)
  | smr =>
    obtain ⟨inst, hk⟩ := hk
    subst hk; simp [MbarRow.Names] at hm
  | lenA | lenB =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | scale _ | raw _ _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | store _ _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | fpx | bar | exit =>
    simp only [Dequant.EvK] at hk
    subst hk
    simp [MbarRow.Names] at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Count.lean
/-! # Warpgroup 2's arrivals against its polls

The inputs of the ring objects the dequant lanes arrive on (`Protocol/Raw/Observe.lean`'s
`RawInputs.deqArr`, the `dequantReady` gate of `Protocol/Dequant/Obj.lean`), for a lane of warps
8–11 (the protocol's `deqLane L c b`):

* `dequant_freeArr`: an arrival on `rawFree s` follows more successful polls of `rawReady s`
  than the lane's earlier arrivals on `rawFree s`;
* `dequant_readyArr`: an arrival on `dequantReady s` follows more successful polls of `svDone s`
  than the lane's earlier arrivals on `dequantReady s`.

Both from the reference invariant at the arrival (`dequant_at`): in block `j` the arrivals are at
the sites `arrD`, `arrF` on slot `j % 2`, whose barriers were used `uses s j` times before the
block, and the block's two polls of the slot are made. The prefix counts are the ledger's
(`wg2_okPolls`, `wg2_arrivals`, `Common/DequantLane.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem loc_fam {g c : Nat} {f f' : MbarFam} (h : mbarLoc L c f = loc L g f') :
    c = g / L.block ∧ f = f' := by
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.off_inj h.2⟩

private theorem free_slot {g c j : Nat} {s : Fin 2}
    (h : mbarLoc L c (.rawFree s) = loc L g (.rawFree (slot2 j))) :
    c = g / L.block ∧ s = slot2 j := by
  obtain ⟨h1, h2⟩ := loc_fam h
  exact ⟨h1, MbarFam.rawFree.inj h2⟩

private theorem ready_slot {g c j : Nat} {s : Fin 2}
    (h : mbarLoc L c (.dequantReady s) = loc L g (.dequantReady (slot2 j))) :
    c = g / L.block ∧ s = slot2 j := by
  obtain ⟨h1, h2⟩ := loc_fam h
  exact ⟨h1, MbarFam.dequantReady.inj h2⟩

/-- An arrival of a warpgroup-2 lane is one of block `j`'s two arrivals, with the block's counts. -/
private theorem arrive_block (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g i pc tx cnt : Nat} {l : Loc} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive l tx cnt rel sc⟩) :
    ∃ j, (∀ b, Dequant.SlotCounts L g (fun c => ((X.tr g).take i).countP (Dequant.cls c)) b
      (Dequant.uses b (j + 1)) (Dequant.uses b (j + 1)) (Dequant.uses b (j + 1))
      (Dequant.uses b j)) ∧ l = loc L g (.rawFree (slot2 j)) ∨
    (∀ b, Dequant.SlotCounts L g (fun c => ((X.tr g).take i).countP (Dequant.cls c)) b
      (Dequant.uses b (j + 1)) (Dequant.uses b (j + 1)) (Dequant.uses b j) (Dequant.uses b j)) ∧
      l = loc L g (.dequantReady (slot2 j)) := by
  have hin := wg2_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨l, tx, cnt, rel, sc, rfl⟩)))
  simp only [Dequant.inRole, decide_eq_true_eq] at hin
  obtain ⟨d, hR, hev, -⟩ :=
    dequant_at hp hX hFw he (fun f h => by cases h) ⟨hin.1, by dsimp only; omega⟩
  have hc := hR (wg2_take_noUb hX he)
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
  cases site with
  | arrD =>
    obtain ⟨j, -, hsb, -, hn⟩ := hc
    dsimp only at hsb
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    refine ⟨j, .inr ⟨hn, ?_⟩⟩
    rw [hk.1, Dequant.ready_loc hp, hsb, Dequant.slotF_slot2]
  | arrF =>
    obtain ⟨j, -, hsb, -, hn⟩ := hc
    dsimp only at hsb
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    refine ⟨j, .inl ⟨hn, ?_⟩⟩
    rw [hk.1, Dequant.free_loc hp, hsb, Dequant.slotF_slot2]
  | lenA | lenB | wq | wraw | wsv | scale _ | raw _ _ | store _ _ =>
    simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk
  | smr | fpx | bar | exit => simp [Dequant.EvK] at hk

/-- **A dequant lane's arrival on `rawFree s` follows more successful polls of `rawReady s`
than its earlier arrivals on `rawFree s`** (`RawInputs.deqArr`). -/
theorem dequant_freeArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g c i pc tx cnt : Nat} {s : Fin 2} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive (mbarLoc L c (.rawFree s)) tx cnt rel sc⟩) :
    arrivals (mbarLoc L c (.rawFree s)) ((X.tr g).take i) <
      okPolls (mbarLoc L c (.rawReady s)) ((X.tr g).take i) := by
  obtain ⟨j, ⟨hn, hl⟩ | ⟨-, hl⟩⟩ := arrive_block hp hX hFw hw he
  · obtain ⟨rfl, rfl⟩ := free_slot hl
    obtain ⟨h1, -, -, h4⟩ := hn (slot2 j)
    rw [wg2_arrivals hp hX hFw hw, wg2_okPolls hp hX hFw hw]
    simp only [loc] at h1 h4
    rw [h1, h4, Dequant.uses_succ]
    simp
  · exact absurd (loc_fam hl).2 (by simp)

/-- **A dequant lane's arrival on `dequantReady s` follows more successful polls of `svDone s`
than its earlier arrivals on `dequantReady s`** (the `dequantReady` gate's input). -/
theorem dequant_readyArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g c i pc : Nat} {s : Fin 2} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, i) = some ⟨pc, .arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.dequantReady s)) ((X.tr g).take i) <
      okPolls (mbarLoc L c (.svDone s)) ((X.tr g).take i) := by
  obtain ⟨j, ⟨-, hl⟩ | ⟨hn, hl⟩⟩ := arrive_block hp hX hFw hw he
  · exact absurd (loc_fam hl).2 (by simp)
  · obtain ⟨rfl, rfl⟩ := ready_slot hl
    obtain ⟨-, h2, h3, -⟩ := hn (slot2 j)
    rw [wg2_arrivals hp hX hFw hw, wg2_okPolls hp hX hFw hw]
    simp only [loc] at h2 h3
    rw [h2, h3, Dequant.uses_succ]
    simp

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

public section

/-! # Warpgroup 2's time at the waits of its blocks

A dequant lane whose next event is its wait on `rawReady j` (pc 2677) or on `svDone j` (pc 2684)
of CTA `c` is a lane of warps 8–11 of the CTA, waits for a use below the CTA's uses of the slot
(`ringUses 2 j (blocksOf P L c)`), and is no earlier than the wait's slot (`rrWait`, `svWaitD` of
`Lib/Slots.lean`) of that use's block `2 u + j`, `u` its successful polls of the slot
(`deq_rrWait`, `deq_svWait`).

From one view of the lane's state (`deq_wait_end`): the wait of block `i` below the CTA's block
count with the block's slot counts (`Dequant/Ref.lean`), at `frame i + deqOff + idx`; on the trace
(`deq_poll`) the wait is on slot `i % 2` after `i / 2` successful polls. The lemma table of the
role is in `Dequant/Export/Time.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A state's counts on the role's classes at prefix `i`. -/
private def waitCnt (X : Execution) (g i : Nat) : Dequant.Cnt → Nat :=
  fun c => ((X.tr g).take i).countP (Dequant.cls c)

section
variable {g : Nat}

/-- An object named by the lane's own name is its CTA's, of the same family. -/
private theorem waitLocFamily {c : Nat} {f f' : MbarFam} (h : mbarLoc L c f = MbarRow.loc L g f') :
    c = g / L.block ∧ f = f' := by
  simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.off_inj h.2⟩

variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw


/-- **A dequant lane whose next event is a wait of its block** (pcs 2677, 2684): its state is
the wait of block `i` below the CTA's block count, with the block's slot counts, at time
`frame i + deqOff + idx`. -/
private theorem deq_wait_end {e : Event} (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 2677 ∨ e.pc = 2684) :
    ∃ d : Dequant.Control.D, ∃ i, Dequant.Ev L g d e ∧ (d.site = .wraw ∨ d.site = .wsv) ∧
      (8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12) ∧ i < blocksOf P L (g / L.block) ∧
      Dequant.slotF d.sb = MbarRow.slot2 i ∧
      (∀ b, Dequant.SlotCounts L g (waitCnt X g (X.tr g).length) b
        (Dequant.uses b (i + Dequant.incR d.site)) (Dequant.uses b i) (Dequant.uses b i)
        (Dequant.uses b i)) ∧
      V5.Progress.threadTime (timed P L) X g = frame i + deqOff + d.site.idx := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := dequant_state hp hJ hi hev hpc' (by omega)
  have hs : d.site = .wraw ∨ d.site = .wsv := by
    have h1 := hE.1
    rcases Dequant.small_site (s := d.site) (by omega) with h | h | h | h | h | h <;>
      rw [h] at h1 ⊢ <;> simp [Dequant.Site.pc] at h1 ⊢ <;> omega
  have hc : (fun c => n (.dequant c)) = waitCnt X g (X.tr g).length :=
    funext fun c => state_count hσ (.dequant c)
  have h0 : waitCnt X g (X.tr g).length .ub = 0 := by
    obtain ⟨Y, hY, hpre, he⟩ := id hn
    have := wg2_take_noUb hY he
    unfold waitCnt
    rw [List.take_length]
    rwa [hpre] at this
  have hR0 := hR (next_ub hn hσ)
  rw [hc] at hR0
  have hR' := deq_rounds hp hX hσ (by rcases hs with h | h <;> rw [h] <;> rfl)
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  simp only at hs
  have hlp : site.inLoop = true := by rcases hs with rfl | rfl <;> rfl
  have hel : Dequant.elOff ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ = 0 := by
    rcases hs with rfl | rfl <;> rfl
  have hRl := hR0 h0
  obtain ⟨i, hwd, hsb, -, hcnt⟩ : ∃ i, Dequant.LoopWords ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ i ∧
      Dequant.LoopCounts L g ⟨site, el, ac, l0, l1, cnt, sb, pb⟩
        (waitCnt X g (X.tr g).length) i := by
    rcases hs with rfl | rfl <;> exact hRl
  refine ⟨_, i, hE, hs, hw, ?_, ?_, fun b => ?_, ?_⟩
  · rw [← hR']; exact hwd.1
  · simp only at hsb
    rw [hsb, Dequant.slotF_slot2]
  · obtain ⟨h1, h2, h3, h4⟩ := hcnt b
    rcases hs with rfl | rfl <;> exact ⟨h1, h2, h3, h4⟩
  · rw [threadTime_of_state hσ]
    show idleBase + 29 + Dequant.place _ = _
    rw [Dequant.place_loop hlp, Dequant.blk_eq hwd, hel]
    simp only [frame, idleBase, roleBase, deqBlk0, loopBase, deqOff, deqOrg, stride]
    omega

/-- The ring a block's wait site polls. -/
private def waitFam : Dequant.Site → Fin 2 → MbarFam
  | .wraw => .rawReady
  | _ => .svDone

/-- **A dequant lane whose next event is a wait of its block**, on the trace: the wait is on slot
`i % 2` of the site's ring, after `i / 2` successful polls of it, at `frame i + deqOff + idx`. -/
private theorem deq_poll {e : Event} {l : Loc} {q : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (he : e.kind = .wait l q ok acq sc)
    (hpc : e.pc = 2677 ∨ e.pc = 2684) :
    ∃ (s : Dequant.Site) (i : Nat), e.pc = s.pc ∧ (8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12) ∧
      i < blocksOf P L (g / L.block) ∧ l = MbarRow.loc L g (waitFam s (MbarRow.slot2 i)) ∧
      okPolls l (X.tr g) = i / 2 ∧
      V5.Progress.threadTime (timed P L) X g = frame i + deqOff + s.idx := by
  obtain ⟨d, i, hE, hs, hw, hi, hsb, hcnt, ht⟩ :=
    deq_wait_end hp hX hFw hn (fun _ h => by rw [he] at h; cases h) hpc
  have hk := hE.2
  unfold Dequant.EvK at hk
  have hP := wg2_okPolls hp hX hFw hw (X.tr g).length l
  obtain ⟨h1, h2, -, -⟩ := hcnt (MbarRow.slot2 i)
  simp only [waitCnt, List.take_length] at h1 h2 hP
  have hl : l = MbarRow.loc L g (waitFam d.site (MbarRow.slot2 i)) := by
    rcases hs with h | h <;> rw [h] at hk ⊢
    · obtain ⟨_, hk⟩ | ⟨_, hk⟩ := hk <;> rw [he] at hk
      · obtain ⟨h3, -⟩ := Kind.wait.inj hk
        rw [h3, Dequant.raw_loc hp, hsb]
        rfl
      · cases hk
    · obtain ⟨_, hk⟩ | ⟨_, hk⟩ := hk <;> rw [he] at hk
      · obtain ⟨h3, -⟩ := Kind.wait.inj hk
        rw [h3, Dequant.sv_loc hp, hsb]
        rfl
      · cases hk
  refine ⟨d.site, i, hE.1, hw, hi, hl, ?_, ht⟩
  rw [hP, hl]
  rcases hs with h | h <;> rw [h]
  · rw [h] at h1
    exact h1.trans (Dequant.uses_slot i)
  · exact h2.trans (Dequant.uses_slot i)

/-- **A dequant lane at a wait of its block on slot `j` of ring `F`** (site at offset `o`): it is a
lane of warps 8–11 of the CTA, waits for a use below the CTA's uses of the slot and is no earlier
than the wait's slot of that use's block. -/
private theorem ring_wait {pc o c p : Nat} {F : Fin 2 → MbarFam} {j : Fin 2} {ok acq : Bool}
    {sc : MbarScope} (hpc : pc = 2677 ∨ pc = 2684) (hinj : ∀ a b, F a = F b → a = b)
    (hF : ∀ s : Dequant.Site, s.pc = pc → waitFam s = F ∧ s.idx = o)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (mbarLoc L c (F j)) p ok acq sc⟩) :
    (g / L.block = c ∧ 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12) ∧
    okPolls (mbarLoc L c (F j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c) ∧
    frame (2 * okPolls (mbarLoc L c (F j)) (X.tr g) + j.val) + deqOff + o ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨s, i, hpc', hw, hi, hl, hP, ht⟩ := deq_poll hp hX hFw hn rfl hpc
  obtain ⟨hFs, ho⟩ := hF s hpc'.symm
  rw [hFs] at hl
  obtain ⟨rfl, hj⟩ := waitLocFamily hl
  cases hinj _ _ hj
  rw [hP, ht, ho]
  refine ⟨⟨rfl, hw⟩, ?_, ?_⟩ <;> simp only [ringUses, MbarRow.slot2, frame, loopBase, stride] <;>
    omega

/-- **A dequant lane at its wait on `rawReady j`** (pc 2677): a lane of warps 8–11 of CTA `c`, it
waits for a use below the CTA's uses of the slot and is no earlier than `rrWait` of that use's
block. -/
theorem deq_rrWait {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2677, .wait (mbarLoc L c (.rawReady j)) p ok acq sc⟩) :
    (g / L.block = c ∧ 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12) ∧
    okPolls (mbarLoc L c (.rawReady j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c) ∧
    rrWait (2 * okPolls (mbarLoc L c (.rawReady j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g :=
  ring_wait hp hX hFw (.inl rfl) (fun _ _ h => MbarFam.rawReady.inj h) (fun s h => by
    rcases Dequant.small_site (s := s) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Dequant.Site.pc, waitFam, Dequant.Site.idx, deqWraw] at h ⊢) hn

/-- **A dequant lane at its wait on `svDone j`** (pc 2684): a lane of warps 8–11 of CTA `c`, it
waits for a use below the CTA's uses of the slot and is no earlier than `svWaitD` of that use's
block. -/
theorem deq_svWait {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2684, .wait (mbarLoc L c (.svDone j)) p ok acq sc⟩) :
    (g / L.block = c ∧ 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12) ∧
    okPolls (mbarLoc L c (.svDone j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c) ∧
    svWaitD (2 * okPolls (mbarLoc L c (.svDone j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g :=
  ring_wait hp hX hFw (.inr rfl) (fun _ _ h => MbarFam.svDone.inj h) (fun s h => by
    rcases Dequant.small_site (s := s) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Dequant.Site.pc, waitFam, Dequant.Site.idx, deqWsv] at h ⊢) hn

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 2's time facts

**The role's lemma table** (channel: producer early / waiter / producer exit). Common
hypotheses: `hp : Pre P L m`, `hX : Consistent L kernel Assumptions.all m X`, `hFw : Follow P L X`;
a producer lane `g` additionally `hub : ¬ HasUb X` (early only),
`hw : 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12`, `hg : g < L.threads` (early only) and
`hc : g / L.block = c`; an exit fact `hx : X.get (g, k) = some ⟨pc, .exit⟩`. A waiter is given by
`hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait (mbarLoc L c F) p ok acq sc⟩`.
`R = blocksOf P L c`; `A`, `u` the lane's arrivals on, successful polls of, the slot's object.

* `qUtccp` (wait 2644): waiter `dequant_slot_wait` (`t = qUtccpSlot`); producer MMA.
* `rawReady j` (wait 2677): waiter `deq_rrWait` (`u < ringUses 2 j R`, `rrWait (2u+j) ≤ t`);
  producer TMA (lane Eb).
* `svDone j` (wait 2684): waiter `deq_svWait` (`u < ringUses 2 j R`, `svWaitD (2u+j) ≤ t`);
  producer MMA (`mma_svEarly`, `mma_svExit`).
* `dequantReady j` (arrival 3597): early `deq_drEarly` (`A < ringUses 2 j R → t ≤ drArr (2A+j)`),
  exit `deq_drExit` (`ringUses 2 j R ≤ A`); waiter MMA (`mma_drWait`).
* `rawFree j` (arrival 3599): early `deq_rfEarly` (`A < ringUses 2 j R → t ≤ rfArr (2A+j)`),
  exit `deq_rfExit` (`ringUses 2 j R ≤ A`); waiter TMA (lane Eb).

The waiters' conclusions also give `g / L.block = c` and the lane's warp in 8–11; the waits at 2677
and 2684 are in `Dequant/Export/Wait.lean` (imported here). `t` is
`V5.Progress.threadTime (timed P L) X g`; the slots are those of `Lib/Slots.lean`.

A dequant lane whose next event is its wait on `bar_q_utccp` (pc 2644) is at the slot of the MMA
lane's commit (`dequant_slot_wait`; the input `QueryTime.deqSlot` of `Protocol/Query/Lag.lean`):
its state is warpgroup 2's Q poll (`dequant_state`), at place 3 of the role, glued at
`idleBase + 29 + 3 = qUtccpSlot` (`Common/Time.lean`).

The producers' facts come from one view of the lane's last state (`deq_end`): a startup or set-up
state (time at most `136`), a block-`r` state at `frame r + deqOff + x` with its slot counts
(`Dequant/Ref.lean`), or the closing barrier or exit with every use made (`deq_view`,
`deq_exit_at`); per ring (`arr_early`, `arr_exit`) the arrival count of the slot counts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem wq_of_pc {s : Dequant.Site} (h : s.pc = 2644) : s = .wq := by
  rcases Dequant.small_site (s := s) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Dequant.Site.pc] at h ⊢

/-- **A dequant lane at its wait on `bar_q_utccp` is at the slot.** -/
theorem dequant_slot_wait (hp : Pre P L m) (hFw : Follow P L X) {g c p : Nat} {ok acq : Bool}
    {sc : MbarScope} (_hd : MbarRow.DequantAt L g 2644)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2644, .wait (mbarLoc L c .qUtccp) p ok acq sc⟩) :
    V5.Progress.threadTime (timed P L) X g = qUtccpSlot := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn (fun _ h => by cases h)
  obtain ⟨d, n, rfl, -, hE, -⟩ :=
    dequant_state hp hJ hi hev hpc ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hs : d.site = .wq := wq_of_pc hE.1.symm
  rw [threadTime_of_state hσ]
  simp [time, fragTime, dequantTime, Dequant.time, Dequant.place, hs, idleBase, roleBase,
    qUtccpSlot]

/-! ### The view of a lane's last state -/

section
variable {g : Nat}

/-- A state's counts on the role's classes at prefix `i`. -/
private def pc' (X : Execution) (g i : Nat) : Dequant.Cnt → Nat :=
  fun c => ((X.tr g).take i).countP (Dequant.cls c)

/-- The slot counts at every use among `R` blocks. -/
private abbrev Full (L : Launch) (g : Nat) (n : Dequant.Cnt → Nat) (R : Nat) : Prop :=
  ∀ b, Dequant.SlotCounts L g n b (Dequant.uses b R) (Dequant.uses b R) (Dequant.uses b R)
    (Dequant.uses b R)

/-- **A state with the reference invariant**: a set-up state (place at most 3), a block-`r`
state with its slot counts, or the closing barrier or exit with every use made. -/
private theorem deq_view {d : Dequant.Control.D} {n : Dequant.Cnt → Nat} (hR : Dequant.Ref L g d n)
    (h0 : n .ub = 0) :
    Dequant.place d ≤ 3 ∨
    (∃ r, d.site.inLoop = true ∧ Dequant.LoopWords d r ∧
      ∀ b, Dequant.SlotCounts L g n b (Dequant.uses b (r + Dequant.incR d.site))
        (Dequant.uses b (r + Dequant.incS d.site)) (Dequant.uses b (r + Dequant.incD d.site))
        (Dequant.uses b (r + Dequant.incF d.site))) ∨
    ((d.site = .bar ∨ d.site = .exit) ∧ Full L g n (Dequant.rounds d.l0 d.l1)) := by
  have hJ := hR h0
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | smr | lenA | lenB | wq => left; simp [Dequant.place]
  | bar => exact .inr (.inr ⟨.inl rfl, hJ⟩)
  | exit => exact .inr (.inr ⟨.inr rfl, hJ⟩)
  | _ =>
    obtain ⟨r, hw, -, -, hc⟩ := hJ
    exact .inr (.inl ⟨r, rfl, hw, hc⟩)

/-- No undefined behaviour in any prefix. -/
private theorem noUb {c : Event → Bool} (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl)
    (hub : ¬ HasUb X) (i : Nat) : ((X.tr g).take i).countP c = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => hub (by
    obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
    obtain ⟨fl, hk⟩ := hc f hcl
    obtain ⟨pc, kd⟩ := f
    simp only at hk
    subst hk
    exact ⟨(g, j), pc, fl, hj⟩)

private theorem ubD (f : Event) (h : Dequant.cls .ub f = true) : ∃ fl, f.kind = .ub fl := by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨fl, rfl⟩
  | wait l q ok a sc => cases ok <;> simp [Dequant.cls, Dequant.kindOf] at h
  | _ => simp [Dequant.cls, Dequant.kindOf] at h

private theorem ubG (f : Event) (h : cls .ub f = true) : ∃ fl, f.kind = .ub fl := by
  obtain ⟨pc, kd⟩ := f
  cases kd <;> simp [cls] at h ⊢

variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hub : ¬ HasUb X) (hw : 8 ≤ MbarRow.warp L g ∧ MbarRow.warp L g < 12) (hg : g < L.threads)
include hp hX hFw hub hw hg

/-- **The time of a state of the lane**, plus `δ` when the machine moves on from it. -/
private theorem deq_step {Q : Nat → Prop} (hpro : ∀ t, t ≤ 136 → Q t)
    (hloop : ∀ i r x (s : Dequant.Site), i ≤ (X.tr g).length → r < blocksOf P L (g / L.block) →
      x ≤ 83 + Dequant.incD s → Dequant.incD s ≤ 1 → x ≤ 84 →
      (∀ b, Dequant.SlotCounts L g (pc' X g i) b (Dequant.uses b (r + Dequant.incR s))
        (Dequant.uses b (r + Dequant.incS s)) (Dequant.uses b (r + Dequant.incD s))
        (Dequant.uses b (r + Dequant.incF s))) → Q (frame r + deqOff + x))
    (hend : ∀ i, i ≤ (X.tr g).length → Full L g (pc' X g i) (blocksOf P L (g / L.block)) → False)
    {i δ : Nat} {σ : (thread P L g).D} (hi : i ≤ (X.tr g).length) (hδ : δ ≤ 1)
    (hσ : threadStateAt P L X g i = some (some σ))
    (hmv : δ = 1 → ∀ d n, σ = (.inr ⟨.inl .dequant, d⟩, n) → d.site ≠ .arrD ∧ d.site ≠ .arrF) :
    Q (time P L g σ + δ) := by
  rcases deq_state hFw hw hg hσ with ht | ⟨d, n, rfl, hR⟩
  · exact hpro _ (by omega)
  have hc : (fun c => n (.dequant c)) = pc' X g i := funext fun c => state_count hσ (.dequant c)
  rw [hc] at hR
  have ht : time P L g (.inr ⟨.inl .dequant, d⟩, n) = idleBase + 29 + Dequant.place d := rfl
  rw [ht]
  have h0 := noUb (g := g) ubD hub i
  have hR0 := hR ((state_count hσ .ub).trans (noUb (g := g) ubG hub i))
  rcases deq_view hR0 h0 with hpl | ⟨r, hl, hrw, hcnt⟩ | ⟨hbx, hF⟩
  · exact hpro _ (by simp only [idleBase, roleBase]; omega)
  · have hs : deqSetup d.site = false := by
      obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
      cases site <;> simp_all [Dequant.Site.inLoop, deqSetup]
    have hR' := deq_rounds hp hX hσ hs
    have hpl := Dequant.place_loop hl
    rw [Dequant.blk_eq hrw] at hpl
    have hrr := hrw.1
    rw [hR'] at hrr
    have hD : Dequant.incD d.site ≤ 1 := by unfold Dequant.incD; split <;> omega
    have hx : Dequant.place d + δ - deqBlk0 - stride * r ≤ 83 + Dequant.incD d.site ∧
        Dequant.place d + δ - deqBlk0 - stride * r ≤ 84 := by
      by_cases hA : d.site = .arrD ∨ d.site = .arrF
      · have h0 : δ = 0 := by
          by_contra h1
          obtain ⟨h2, h3⟩ := hmv (by omega) d n rfl
          rcases hA with hA | hA <;> contradiction
        rcases hA with hA | hA <;>
          simp only [hpl, hA, Dequant.elOff, Dequant.Site.idx, Dequant.incD, h0] <;> omega
      · have := Dequant.idx_el_le d (fun h => hA (.inl h)) (fun h => hA (.inr h))
        omega
    have heq : idleBase + 29 + Dequant.place d + δ =
        frame r + deqOff + (Dequant.place d + δ - deqBlk0 - stride * r) := by
      rw [hpl]
      simp only [frame, idleBase, roleBase, deqBlk0, loopBase, deqOff, deqOrg, stride]
      omega
    rw [heq]
    exact hloop i r _ d.site hi hrr hx.1 hD hx.2 hcnt
  · have hs : deqSetup d.site = false := by rcases hbx with h | h <;> rw [h] <;> rfl
    rw [deq_rounds hp hX hσ hs] at hF
    exact (hend i hi hF).elim

/-- **The lane's last state**: the principle behind the producers' facts. -/
private theorem deq_end {Q : Nat → Prop} (hpro : ∀ t, t ≤ 136 → Q t)
    (hloop : ∀ i r x (s : Dequant.Site), i ≤ (X.tr g).length → r < blocksOf P L (g / L.block) →
      x ≤ 83 + Dequant.incD s → Dequant.incD s ≤ 1 → x ≤ 84 →
      (∀ b, Dequant.SlotCounts L g (pc' X g i) b (Dequant.uses b (r + Dequant.incR s))
        (Dequant.uses b (r + Dequant.incS s)) (Dequant.uses b (r + Dequant.incD s))
        (Dequant.uses b (r + Dequant.incF s))) → Q (frame r + deqOff + x))
    (hend : ∀ i, i ≤ (X.tr g).length → Full L g (pc' X g i) (blocksOf P L (g / L.block)) → False) :
    Q (V5.Progress.threadTime (timed P L) X g) := by
  have step := @deq_step _ _ _ _ _ hp hX hFw hub hw hg Q hpro hloop hend
  rw [threadTime_eq_stateAt]
  cases hs : threadStateAt P L X g (X.tr g).length with
  | some o =>
    cases o with
    | none => exact hpro 0 (by omega)
    | some σ => simpa using step (Nat.le_refl _) (Nat.zero_le 1) hs (by omega)
  | none =>
    simp only
    cases hs' : threadStateAt P L X g ((X.tr g).length - 1) with
    | none => exact hpro 0 (by omega)
    | some o =>
      cases o with
      | none => exact hpro 0 (by omega)
      | some σ =>
        refine step (by omega) (Nat.le_refl 1) hs' fun _ d n hd => ?_
        have hpos : 0 < (X.tr g).length := by
          rcases Nat.eq_zero_or_pos (X.tr g).length with h | h
          · rw [h, threadState_zero] at hs; cases hs
          · exact h
        obtain ⟨f, hf⟩ : ∃ f, (X.tr g)[(X.tr g).length - 1]? = some f :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hn := threadState_succ (P := P) (L := L) hf
        rw [Nat.sub_add_cancel hpos, hs, hs', hd] at hn
        refine ⟨fun h => deq_arr_next (.inl h) hn.symm, fun h => deq_arr_next (.inr h) hn.symm⟩

omit hub hg in
/-- The arrivals of the lane on its CTA's slot objects at prefix `i`. -/
private theorem arr_at (i : Nat) (f : MbarFam) :
    arrivals (MbarRow.loc L g f) ((X.tr g).take i) ≤ arrivals (MbarRow.loc L g f) (X.tr g) ∧
    arrivals (MbarRow.loc L g f) ((X.tr g).take i) =
      pc' X g i (.arrive (MbarRow.loc L g f)) :=
  ⟨(List.take_sublist i _).countP_le, wg2_arrivals hp hX hFw hw i _⟩

/-- **A lane short of its arrivals on slot `j` of a ring** (family `fam`, the arrival count
`sel` of the slot counts, the arrival at offset `o + inc s` of a block's site `s`) is no later than
the slot of its next arrival. -/
private theorem arr_early {c : Nat} {j : Fin 2} {fam : Fin 2 → MbarFam}
    {sel : Nat → Nat → Nat → Nat → Nat} {inc : Dequant.Site → Nat} {o : Nat}
    (hsel : ∀ n b a s r f, Dequant.SlotCounts L g n b a s r f →
      n (.arrive (MbarRow.loc L g (fam b))) = sel a s r f)
    (hinc : ∀ i s, sel (Dequant.uses j (i + Dequant.incR s)) (Dequant.uses j (i + Dequant.incS s))
      (Dequant.uses j (i + Dequant.incD s)) (Dequant.uses j (i + Dequant.incF s)) =
        Dequant.uses j (i + inc s))
    (hfull : ∀ R, sel (Dequant.uses j R) (Dequant.uses j R) (Dequant.uses j R)
      (Dequant.uses j R) = Dequant.uses j R)
    (hx : ∀ s x, x ≤ 83 + Dequant.incD s → Dequant.incD s ≤ 1 → x ≤ 84 →
      x ≤ o + inc s ∧ inc s ≤ 1) (ho : o ≤ 84) (hc : g / L.block = c)
    (hlt : arrivals (mbarLoc L c (fam j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      frame (2 * arrivals (mbarLoc L c (fam j)) (X.tr g) + j.val) + deqOff + o := by
  subst hc
  have hj := j.isLt
  refine deq_end (Q := fun t => t ≤ frame (2 * arrivals (mbarLoc L (g / L.block)
    (fam j)) (X.tr g) + j.val) + deqOff + o) hp hX hFw hub hw hg (fun t ht => ?_)
    (fun i r x s hi _ hx1 hD hx2 hcnt => ?_)
    (fun i hi hF => ?_)
  · simp only [frame, loopBase, stride, deqOff]; omega
  · have h3 := (hsel _ _ _ _ _ _ (hcnt j)).trans (hinc r s)
    obtain ⟨hle, heq⟩ := arr_at hp hX hFw hw i (fam j)
    obtain ⟨hxo, hi1⟩ := hx s x hx1 hD hx2
    simp only [MbarRow.loc] at hle heq
    simp only [frame, loopBase, stride, Dequant.uses, MbarRow.loc] at h3 ⊢
    omega
  · have h3 := (hsel _ _ _ _ _ _ (hF j)).trans (hfull _)
    obtain ⟨hle, heq⟩ := arr_at hp hX hFw hw i (fam j)
    simp only [MbarRow.loc] at hle heq
    simp only [ringUses, Dequant.uses, MbarRow.loc] at h3 hlt
    omega

/-- **A dequant lane short of its uses of `dequantReady j` is no later than the arrival slot of
its next use.** -/
theorem deq_drEarly {c : Nat} {j : Fin 2} (hc : g / L.block = c)
    (hlt : arrivals (mbarLoc L c (.dequantReady j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      drArr (2 * arrivals (mbarLoc L c (.dequantReady j)) (X.tr g) + j.val) :=
  arr_early hp hX hFw hub hw hg (fam := MbarFam.dequantReady) (sel := fun _ _ r _ => r)
    (inc := Dequant.incD) (fun _ _ _ _ _ _ ⟨_, _, h, _⟩ => h) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ h1 h2 _ => ⟨h1, h2⟩) (by decide) hc hlt

/-- **A dequant lane short of its uses of `rawFree j` is no later than the arrival slot of its
next use.** -/
theorem deq_rfEarly {c : Nat} {j : Fin 2} (hc : g / L.block = c)
    (hlt : arrivals (mbarLoc L c (.rawFree j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      rfArr (2 * arrivals (mbarLoc L c (.rawFree j)) (X.tr g) + j.val) :=
  arr_early hp hX hFw hub hw hg (fam := MbarFam.rawFree) (sel := fun _ _ _ f => f)
    (inc := Dequant.incF) (fun _ _ _ _ _ _ ⟨_, _, _, h⟩ => h) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ h3 => ⟨h3, Nat.zero_le 1⟩) (by decide) hc hlt

omit hub hg in
/-- The slot counts behind an `exit`: every use made. -/
private theorem exit_full {k pc : Nat} (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    Full L g (pc' X g k) (blocksOf P L (g / L.block)) := by
  obtain ⟨d, hR, hs, hr⟩ := deq_exit_at hp hX hFw hw hx
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  simp only at hs hr
  subst hs
  rw [← hr]
  exact hR (wg2_take_noUb hX hx)

omit hub hg in
/-- **A lane that exited has made all its arrivals on slot `j` of a ring** (family `fam`, the
arrival count `sel` of the slot counts). -/
private theorem arr_exit {c k pc : Nat} {j : Fin 2} {fam : Fin 2 → MbarFam}
    {sel : Nat → Nat → Nat → Nat → Nat}
    (hsel : ∀ n b a s r f, Dequant.SlotCounts L g n b a s r f →
      n (.arrive (MbarRow.loc L g (fam b))) = sel a s r f)
    (hfull : ∀ R, sel (Dequant.uses j R) (Dequant.uses j R) (Dequant.uses j R)
      (Dequant.uses j R) = Dequant.uses j R)
    (hc : g / L.block = c) (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ringUses 2 j.val (blocksOf P L c) ≤ arrivals (mbarLoc L c (fam j)) (X.tr g) := by
  subst hc
  have h3 := (hsel _ _ _ _ _ _ (exit_full hp hX hFw hw hx j)).trans (hfull _)
  have hle : arrivals (MbarRow.loc L g (fam j)) ((X.tr g).take k) ≤
      arrivals (MbarRow.loc L g (fam j)) (X.tr g) := (List.take_sublist k _).countP_le
  rw [wg2_arrivals hp hX hFw hw k] at hle
  simp only [MbarRow.loc, ringUses, Dequant.uses, pc'] at h3 hle ⊢
  have := j.isLt
  omega

omit hub hg in
/-- **A dequant lane that exited has made all its uses of `dequantReady j`.** -/
theorem deq_drExit {c k pc : Nat} {j : Fin 2} (hc : g / L.block = c)
    (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ringUses 2 j.val (blocksOf P L c) ≤ arrivals (mbarLoc L c (.dequantReady j)) (X.tr g) :=
  arr_exit hp hX hFw hw (sel := fun _ _ r _ => r) (fun _ _ _ _ _ _ ⟨_, _, h, _⟩ => h)
    (fun _ => rfl) hc hx

omit hub hg in
/-- **A dequant lane that exited has made all its uses of `rawFree j`.** -/
theorem deq_rfExit {c k pc : Nat} {j : Fin 2} (hc : g / L.block = c)
    (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ringUses 2 j.val (blocksOf P L c) ≤ arrivals (mbarLoc L c (.rawFree j)) (X.tr g) :=
  arr_exit hp hX hFw hw (sel := fun _ _ _ f => f) (fun _ _ _ _ _ _ ⟨_, _, _, h⟩ => h)
    (fun _ => rfl) hc hx

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The proxy fence before a raw release

A dequant lane's arrival on `rawFree s` (site `arrF`, pc 3599) is its event two after its proxy
fence `fence.proxy.async.shared::cta` (site `fpx`, pc 3595), with its arrival on `dequantReady`
(site `arrD`) between (`dequant_freeFence`): the state before an `arrF` state is an `arrD` state
and the one before an `arrD` state an `fpx` state (`succ_site`), and a warpgroup-2 state past the
set-up follows a warpgroup-2 state (`deq_pred`: the startup enters the role at its first site).
The raw ring's reuse order (`Protocol/Shared/Raw.lean`) takes the fence between a lane's raw
reads of a block and its release of the block's slot. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- No load or store steps to an arrival. -/
private theorem next_ne :
    (∀ r s, Dequant.Control.rawNext r s ≠ .arrF ∧ Dequant.Control.rawNext r s ≠ .arrD) ∧
    ∀ r s, Dequant.Control.storeNext r s ≠ .arrF ∧ Dequant.Control.storeNext r s ≠ .arrD := by
  decide

/-- The sites before `arrF` and `arrD`. -/
private theorem succ_site {d' d : Dequant.Control.D} {f : Event}
    (h : Dequant.Control.succ P L g d' f = some (some d)) :
    (d.site = .arrF → d'.site = .arrD) ∧ (d.site = .arrD → d'.site = .fpx) := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d'
  have key : d.site ≠ .arrF ∧ d.site ≠ .arrD →
      (d.site = .arrF → site = .arrD) ∧ (d.site = .arrD → site = .fpx) :=
    fun ⟨h1, h2⟩ => ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  cases site
  case fpx => simp only [Dequant.Control.succ, Option.some.injEq] at h; subst h; simp
  case arrD => simp only [Dequant.Control.succ, Option.some.injEq] at h; subst h; simp
  all_goals
    apply key
    simp only [Dequant.Control.succ, Dequant.Control.poll, Dequant.Control.dataRd,
      Dequant.Control.afterSmr, Dequant.Control.afterA, Dequant.Control.loopEntry,
      Dequant.Control.advance, Dequant.Control.scaleNext, ncWordNext] at h
    repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst h
    all_goals first | exact next_ne.1 _ _ | exact next_ne.2 _ _ | (constructor <;> simp)

/-- **The fence before a raw release**: a dequant lane's arrival on `rawFree s` at index `ia` is
two events after its proxy fence `fence.proxy.async.shared::cta`, with an arrival between. -/
theorem dequant_freeFence (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {ia pc tx cnt c : Nat} {s : Fin 2} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, ia) = some ⟨pc, .arrive (mbarLoc L c (.rawFree s)) tx cnt rel sc⟩) :
    ∃ jf, ia = jf + 2 ∧ X.IsProxyFence (g, jf) (.async (some (.shared .cta))) none ∧
      ∃ pc' l' tx' cnt' rel' sc',
        X.get (g, jf + 1) = some ⟨pc', .arrive l' tx' cnt' rel' sc'⟩ := by
  have hg := V5.Frame.lt_of_get hX he
  have hin := wg2_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  simp only [Dequant.inRole, decide_eq_true_eq] at hin
  have hub : ∀ fl, Kind.arrive (mbarLoc L c (.rawFree s)) tx cnt rel sc ≠ .ub fl :=
    fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc
    ⟨hin.1, Nat.lt_succ_of_le hin.2⟩
  have hsF : d.site = .arrF := by
    obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
    cases site with
    | arrF => rfl
    | arrD =>
      simp only [Dequant.EvK, Kind.arrive.injEq] at hk
      have h1 := hk.1.trans (Dequant.ready_loc hp sb)
      simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff] at h1
      cases MbarFam.off_inj h1.2.2
    | lenA | lenB | wq | wraw | wsv | scale _ | raw _ _ | store _ _ =>
      simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk
    | smr | fpx | bar | exit => simp [Dequant.EvK] at hk
  obtain ⟨i, rfl⟩ := deq_pred_index hσ
  obtain ⟨f1, hf1, -⟩ := deq_earlier_ev hX he (Nat.lt_succ_self i)
  obtain ⟨d1, n1, hs1, hn1⟩ := deq_pred hFw hg hf1 hσ (by rw [hsF]; decide)
  have hsD := (succ_site hn1).1 hsF
  obtain ⟨jf, rfl⟩ := deq_pred_index hs1
  obtain ⟨f2, hf2, hub2⟩ := deq_earlier_ev hX he (by omega : jf < jf + 1 + 1)
  obtain ⟨d2, n2, hs2, hn2⟩ := deq_pred hFw hg hf2 hs1 (by rw [hsD]; decide)
  have hsP := (succ_site hn2).2 hsD
  obtain ⟨f1', hf1', hub1⟩ := deq_earlier_ev hX he (Nat.lt_succ_self (jf + 1))
  rw [hf1] at hf1'
  cases hf1'
  obtain ⟨-, hk1⟩ := deq_ev hp hX hFw hf1 hub1 hs1
  obtain ⟨-, hk2⟩ := deq_ev hp hX hFw hf2 hub2 hs2
  obtain ⟨site1, el1, ac1, l01, l11, c1, sb1, pb1⟩ := d1
  obtain ⟨site2, el2, ac2, l02, l12, c2, sb2, pb2⟩ := d2
  simp only at hsD hsP
  subst hsD hsP
  simp only [Dequant.EvK] at hk1 hk2
  obtain ⟨pc1, k1⟩ := f1
  obtain ⟨pc2, k2⟩ := f2
  simp only at hk1 hk2
  subst hk1 hk2
  exact ⟨jf, rfl, ⟨pc2, hf2⟩, pc1, _, _, _, _, _, hf1⟩

/-- **The fence before a dequantized-ready release**: a dequant lane's arrival on
`dequantReady s` at index `ia` is the event after its proxy fence
`fence.proxy.async.shared::cta`. -/
theorem dequant_readyFence (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {ia pc tx cnt c : Nat} {s : Fin 2} {rel : Bool} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, ia) = some ⟨pc, .arrive (mbarLoc L c (.dequantReady s)) tx cnt rel sc⟩) :
    ∃ jf, ia = jf + 1 ∧ X.IsProxyFence (g, jf) (.async (some (.shared .cta))) none := by
  have hg := V5.Frame.lt_of_get hX he
  have hin := wg2_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  simp only [Dequant.inRole, decide_eq_true_eq] at hin
  have hub : ∀ fl, Kind.arrive (mbarLoc L c (.dequantReady s)) tx cnt rel sc ≠ .ub fl :=
    fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc
    ⟨hin.1, Nat.lt_succ_of_le hin.2⟩
  have hsD : d.site = .arrD := by
    obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
    cases site with
    | arrD => rfl
    | arrF =>
      simp only [Dequant.EvK, Kind.arrive.injEq] at hk
      have h1 := hk.1.trans (Dequant.free_loc hp sb)
      simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff] at h1
      cases MbarFam.off_inj h1.2.2
    | lenA | lenB | wq | wraw | wsv | scale _ | raw _ _ | store _ _ =>
      simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk
    | smr | fpx | bar | exit => simp [Dequant.EvK] at hk
  obtain ⟨i, rfl⟩ := deq_pred_index hσ
  obtain ⟨f1, hf1, hub1⟩ := deq_earlier_ev hX he (Nat.lt_succ_self i)
  obtain ⟨d1, n1, hs1, hn1⟩ := deq_pred hFw hg hf1 hσ (by rw [hsD]; decide)
  have hsP := (succ_site hn1).2 hsD
  obtain ⟨-, hk1⟩ := deq_ev hp hX hFw hf1 hub1 hs1
  obtain ⟨site1, el1, ac1, l01, l11, c1, sb1, pb1⟩ := d1
  simp only at hsP
  subst hsP
  simp only [Dequant.EvK] at hk1
  obtain ⟨pc1, k1⟩ := f1
  simp only at hk1
  subst hk1
  exact ⟨i, rfl, ⟨pc1, hf1⟩⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from WrSite.lean
/-! # A dequantizer lane's write is its chunk store `(r, s)`

A write of a lane of warps 8-11 at a pc of its code is at the pc `dqStorePc r s` of a chunk store
`(r, s)` and writes the 16 bytes at `dqChunk (g % 128) r s` of a dequantized tile of its CTA
(`dequant_wrSite`): the pc of the event is the site's, and the site's location is
`Dequant.store_loc`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow Dequant.Data

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A dequant lane's write is a chunk store**: its pc and its chunk. -/
theorem dequant_wrSite (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.DequantAt L g pc) :
    ∃ (b : Fin 2) (r : Fin 4) (s : Fin 8), pc = dqStorePc r s ∧
      MemRow.WsAcc L (g / L.block) ((Region.dequant b).lo + MemRow.dqChunk (g % 128) r s) 16 a := by
  obtain ⟨hw1, hw2, hlo, hhi⟩ := hat
  have hub : ∀ f, Kind.wr a bs ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc ⟨hlo, hhi⟩
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | store r s =>
    rcases hk with ⟨a', bs', hk, hl, hs⟩ | ⟨f, hk⟩
    · simp only [Kind.wr.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.store_loc hp] at hl
      refine ⟨Dequant.slotF sb, r, s, ?_, hl, hs⟩
      exact hpc.trans (Dequant.Data.store_pc r s)
    · cases hk
  | lenA | lenB => rcases hk with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | scale r => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | raw r s => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | wq | wraw | wsv => rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | smr => obtain ⟨_, hk⟩ := hk; cases hk
  | fpx | arrD | arrF | bar | exit => cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Value.lean
/-! # The chunk a dequantizer lane stores

`dq_store_value`: on valid data (`DqValid`), the bytes a lane of warps 8–11 stores at chunk
`(r, s)` (pc `dqStorePc r s`) are those of `dequantChunk x b`, where `x` is the raw word its last
load at `dqRawPc r s` read and `b` is byte `2 s + [lane % 8 ≥ 4]` of the sixteen scale bytes its
last four loads at `dqScalePc r` read, all rebuilt from the bytes read (`Iface/Coord.lean`).

The proof runs the data thread machine `threadD` privately: on valid data it follows the lane
wherever the control machine does (`followD`, by induction from `Follow`: the control state at
each prefix is the erased data state, `control_of_data`, and the data step exists by
`dataNext_ok`), and its words are the trace's last loads (`Dequant.Data.InvD`). At the store, the
source register holds the chunk of the data facts (`dF`), and the store writes its bytes
by evaluating the weak store template. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Dequant
open Dequant.Data

/-- The store's instruction: a one-source weak shared store of the chunk register. -/
private def StoreOk (a : MemAccess) (src : Nat) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.srcs = [.reg src] ∧ a.elem.width = 128

private theorem stc {pc src : Nat} {a : MemAccess} (h : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hk : StoreOk a src := by exact ⟨rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩) :
    ∃ a, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧ StoreOk a src := ⟨a, h, hk⟩

private theorem store_code (r : Fin 4) (s : Fin 8) :
    ∃ a, kernel.code[dqStorePc r s]? = some ⟨none, .mem a⟩ ∧ StoreOk a (chunkReg r s) := by
  fin_cases r <;> fin_cases s
  exacts [
    stc Shard5.code_store_51, stc Shard5.code_store_52,
    stc Shard5.code_store_53, stc Shard5.code_store_54,
    stc Shard5.code_store_55, stc Shard5.code_store_56,
    stc Shard5.code_store_57, stc Shard5.code_store_58,
    stc Shard5.code_store_59, stc Shard5.code_store_60,
    stc Shard5.code_store_61, stc Shard5.code_store_62,
    stc Shard6.code_store_63, stc Shard6.code_store_64,
    stc Shard6.code_store_65, stc Shard6.code_store_66,
    stc Shard6.code_store_67, stc Shard6.code_store_68,
    stc Shard6.code_store_69, stc Shard6.code_store_70,
    stc Shard6.code_store_71, stc Shard6.code_store_72,
    stc Shard6.code_store_73, stc Shard6.code_store_74,
    stc Shard6.code_store_75, stc Shard6.code_store_76,
    stc Shard6.code_store_77, stc Shard6.code_store_78,
    stc Shard6.code_store_79, stc Shard6.code_store_80,
    stc Shard6.code_store_81, stc Shard7.code_store_82]

private theorem hiSel_tab : ∀ t < 384,
    Word.scmpi .gt .u (Word.andi (BitVec.ofNat 64 t) 7) 3 = !decide (t % 8 < 4) := by
  decide +kernel

private theorem selByte_eq (hp : Pre P L m) (sc s : Nat) :
    selByte L g sc s = byteAt sc (2 * s + if g % 8 < 4 then 0 else 1) := by
  have h := hiSel_tab (g % 384) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 384)] at h
  have he : hiSel L g = !decide (g % 8 < 4) := by
    rw [← h, hiSel, Control.r55W, tw, tidOf_eq hp]
  unfold selByte
  rw [he]
  by_cases h4 : g % 8 < 4 <;> simp [h4]

private theorem site_store {x : Site} {r s : Nat} (hr : r < 4) (hs : s < 8)
    (h : x.pc = dqStorePc r s) : x = .store ⟨r, hr⟩ ⟨s, hs⟩ := by
  cases x with
  | store r' s' =>
    have := r'.isLt; have := s'.isLt
    rw [Dequant.Data.store_pc] at h
    unfold dqStorePc at h
    obtain ⟨h1, h2⟩ : r'.val = r ∧ s'.val = s := by split_ifs at h <;> omega
    subst h1 h2; rfl
  | raw r' s' =>
    exact absurd (by rw [Dequant.Data.store_pc, ← h, raw_pc]) (store_ne_raw ⟨r, hr⟩ r' ⟨s, hs⟩ s')
  | scale r' =>
    exact absurd (by rw [Dequant.Data.store_pc, ← h, scale_pc]) (store_ne_scale ⟨r, hr⟩ r' ⟨s, hs⟩)
  | _ => simp only [Site.pc, dqStorePc] at h; split_ifs at h <;> omega

end Dequant

open Dequant Dequant.Data in
/-- **The chunk a dequantizer lane stores** (valid data): the bytes of chunk `(r, s)` are those
of `dequantChunk x b`, with `x` the raw word the lane's last load at `dqRawPc r s` read and `b`
byte `2 s + [lane % 8 ≥ 4]` of the scale bytes its last four loads at `dqScalePc r` read. -/
theorem dq_store_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) {r s : Nat} (hr : r < 4) (hs : s < 8)
    (hpc : e.pc = dqStorePc r s) (hv : DqValid X g k) :
    ∀ a bs, e.kind = .wr a bs → bs = (dequantChunk (rawWordOf (lastAt X g k (dqRawPc r s) 1))
      (byteAt (scaleWordOf (lastAt X g k (dqScalePc r) 4))
        (2 * s + if g % 8 < 4 then 0 else 1))).toBytes := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨st, hst, hI, -⟩ := followD hp hX hFw hw he (by
    obtain ⟨σk, hσk, -⟩ := ev_at hp hX hFw he hub
    exact ⟨σk, hσk⟩) hv k le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
  obtain ⟨q, n⟩ := st
  rcases deq_slot hFw hw hg hst with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q = .inl b := hb
    obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
    rw [control_of_data hst] at hσ
    cases hσ
    have hrange : 2606 ≤ e.pc ∧ e.pc < 3611 := by rw [hpc]; unfold dqStorePc; split_ifs <;> omega
    obtain ⟨d, n', h, -⟩ := dequant_state hp hJ hi hev hpcσ hrange
    cases h
  obtain rfl : q = .inr ⟨.inl .dequant, d⟩ := hd
  have hsite : d.c.site = .store ⟨r, hr⟩ ⟨s, hs⟩ := site_store hr hs (hpc'.symm.trans hpc)
  obtain ⟨-, hsub, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L g d) at hF
  have hF' := ((holds_append _ _ _).mp hF).2
  simp only [dF, hsite, holds_append] at hF'
  obtain ⟨-, hreg, -⟩ := hF'
  have hel : d.c.el = 0 := by
    have h1 : d.c.el < Control.elems d.c.site := hinv
    rw [hsite] at h1; simpa [Control.elems] using h1
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b, w, hb'⟩, hk', hsem', hsrc', hw'⟩ :=
    store_code ⟨r, hr⟩ ⟨s, hs⟩
  change kernel.code[d.c.site.pc]? = _ at hcode
  rw [hsite, Dequant.Data.store_pc, hc'] at hcode
  cases hcode
  have hwidth : (chunkVal L g d s).bytes = a'.elem.width / 8 := by
    rw [hw']
    exact dequantChunk_width _ _
  rw [eventTmpl, memTmpl_direct_weakStore hr' hs' hb' hk' hsem'] at hf
  simp only [storeTmpl, hsrc', hsub.trans hel] at hf
  split at hf
  · rename_i f _
    exact (hub f (congrArg Event.kind hf.1)).elim
  · simp only [List.getElem?_cons_zero, readValue, readReg, hreg, bind, Except.bind, pure,
      Except.pure, storeValue_of_bytes hwidth, Fires] at hf
    rw [hf.1] at hk
    cases hk
    rw [chunkVal, selByte_eq hp, hI d rfl |>.ws ⟨r, hr⟩ ⟨s, hs⟩ (by rw [hsite]; simp [Done]),
      hI d rfl |>.sc ⟨r, hr⟩ (by rw [hsite]; simp [InRow])]
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Chunks.lean
/-! # A dequant lane's arrival on `dequantReady` follows its 32 chunk stores

A lane's block is `wraw`, `wsv`, the four rows (a scale load, then per row the eight raw loads and
the eight chunk stores, interleaved), the proxy fence `fpx`, the arrival `arrD` on `dequantReady`
and the arrival `arrF` on `rawFree`. The number of stores a site has passed in its block is
`doneN`; a state with `n` stores passed follows the stores `0 .. n - 1` of the block, in the
order `8 r + s`, in the lane's trace (`chunk_walk`, the walk of `deq_pred` backwards as in
`Dequant/Export/QPoll.lean`), and no arrival on any object lies between them and the state.
So (`dequant_chunks`) an arrival on `dequantReady s` is preceded by the lane's chunk store `(r, q)`
into `dequant s`, with no arrival on `dequantReady s` between: the store's count of arrivals before
it is the arrival's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The chunk stores a site has passed in its block. -/
private def doneN : Dequant.Site → Nat
  | .scale r => 8 * r.val
  | .raw r s => 8 * r.val + (s.val - 1)
  | .store r s => 8 * r.val + s.val
  | .fpx => 32
  | .arrD => 32
  | _ => 0

/-- A site is a store site (1) or not (0). -/
private def isSt : Dequant.Site → Nat
  | .store _ _ => 1
  | _ => 0

private theorem rawNext_done :
    ∀ (r : Fin 4) (s : Fin 8), doneN (Dequant.Control.rawNext r s) = doneN (.raw r s) := by
  decide

private theorem storeNext_done :
    ∀ (r : Fin 4) (s : Fin 8), doneN (Dequant.Control.storeNext r s) = doneN (.store r s) + 1 := by
  decide

/-- The stores passed after a step, the slot kept, and the step not an arrival of the block. -/
private theorem succ_done {d' d : Dequant.Control.D} {f : Event}
    (h : Dequant.Control.succ P L g d' f = some (some d)) (hpos : 0 < doneN d.site) :
    d'.site ≠ .arrD ∧ d'.site ≠ .arrF ∧ d.sb = d'.sb ∧
      doneN d.site = doneN d'.site + isSt d'.site := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d'
  cases site
  case arrD =>
    simp only [Dequant.Control.succ, Option.some.injEq] at h
    subst h
    simp [doneN] at hpos
  all_goals
    simp only [Dequant.Control.succ, Dequant.Control.poll, Dequant.Control.dataRd,
      Dequant.Control.afterSmr, Dequant.Control.afterA, Dequant.Control.loopEntry,
      Dequant.Control.advance, Dequant.Control.scaleNext, ncWordNext] at h
    repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst h
    all_goals
      try simp only [rawNext_done, storeNext_done] at hpos ⊢
      simp [doneN, isSt] at hpos ⊢

/-- Outside the arrivals' sites, an event is in no arrival class. -/
private theorem no_arrive {d : Dequant.Control.D} {f : Event} (hk : Dequant.EvK L g d f)
    (h1 : d.site ≠ .arrD) (h2 : d.site ≠ .arrF) (l : Loc) :
    Dequant.cls (.arrive l) f = false := by
  obtain ⟨pc, kd⟩ := f
  have hna : ∀ m tx n rel sc, kd ≠ .arrive m tx n rel sc := by
    intro m tx n rel sc hkd
    subst hkd
    obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
    cases site <;>
      simp_all [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv]
  cases kd with
  | arrive m tx n rel sc => exact absurd rfl (hna m tx n rel sc)
  | wait m par ok acq sc => cases ok <;> simp [Dequant.cls, Dequant.kindOf]
  | _ => simp [Dequant.cls, Dequant.kindOf]

/-- The chunk store at a store site: a 16-byte write of the chunk in the slot's tile. -/
private theorem store_ev (hp : Pre P L m) {r : Fin 4} {s : Fin 8} {d : Dequant.Control.D}
    {f : Event} (hs : d.site = .store r s) (hk : Dequant.EvK L g d f)
    (hub : ∀ fl, f.kind ≠ .ub fl) :
    ∃ ac bs, f.kind = .wr ac bs ∧ MemRow.WsAcc L (g / L.block)
      ((Region.dequant (Dequant.slotF d.sb)).lo + MemRow.dqChunk (g % 128) r s) 16 ac := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  simp only at hs
  subst hs
  simp only [Dequant.EvK, Dequant.StoreEv] at hk
  rcases hk with ⟨a, bs, hk, hl, hz⟩ | ⟨fl, hk⟩
  · rw [PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.store_loc hp] at hl
    exact ⟨a, bs, hk, hl, hz⟩
  · exact (hub fl hk).elim

/-- **The walk**: a state at index `i ≤ k` of a lane with an event at `k`, with `n` stores passed
in its block, follows the block's stores `(r, q)`, `8 r + q < n`, in the slot's tile, with no
arrival between them and the state. -/
private theorem chunk_walk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    ∀ i, i ≤ k → ∀ (d : Dequant.Control.D) (n : Cls → Nat),
      threadStateAt P L X g i = some (some (.inr ⟨.inl .dequant, d⟩, n)) →
      ∀ (r : Fin 4) (q : Fin 8), 8 * r.val + q.val < doneN d.site →
      ∃ j < i, ∃ pcw ac bs, X.get (g, j) = some ⟨pcw, .wr ac bs⟩ ∧
        2606 ≤ pcw ∧ pcw < 3611 ∧ MemRow.WsAcc L (g / L.block)
          ((Region.dequant (Dequant.slotF d.sb)).lo + MemRow.dqChunk (g % 128) r q) 16 ac ∧
        ∀ l, ((X.tr g).take j).countP (Dequant.cls (.arrive l)) =
          ((X.tr g).take i).countP (Dequant.cls (.arrive l)) := by
  intro i
  induction i with
  | zero =>
    intro _ d n hs
    obtain ⟨i', hi'⟩ := deq_pred_index hs
    omega
  | succ i ih =>
    intro hik d n hs r q hlt
    have hpos : 0 < doneN d.site := by omega
    obtain ⟨f, hf, hub⟩ := deq_earlier_ev hX he (by omega : i < k)
    have hsite : d.site ≠ .smr := by
      intro h
      rw [h] at hpos
      simp [doneN] at hpos
    obtain ⟨d', n', hs', hsucc⟩ := deq_pred hFw hg hf hs hsite
    obtain ⟨hD, hF, hsb, hdone⟩ := succ_done hsucc hpos
    obtain ⟨hpc, hk⟩ := deq_ev hp hX hFw hf hub hs'
    have hcnt : ∀ l, ((X.tr g).take (i + 1)).countP (Dequant.cls (.arrive l)) =
        ((X.tr g).take i).countP (Dequant.cls (.arrive l)) :=
      fun l => by
        have hget : (X.tr g)[i]? = some f := hf
        rw [List.take_add_one, hget, Option.toList_some, List.countP_append]
        simp [no_arrive hk hD hF l]
    by_cases hold : 8 * r.val + q.val < doneN d'.site
    · obtain ⟨j, hj, pcw, ac, bs, hget, h1, h2, hw, hc⟩ := ih (by omega) d' n' hs' r q hold
      exact ⟨j, by omega, pcw, ac, bs, hget, h1, h2, by rw [hsb]; exact hw,
        fun l => (hc l).trans (hcnt l).symm⟩
    · obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d'
      simp only at hold hdone hsb hk hpc hD hF
      generalize doneN d.site = N at hpos hlt hdone
      cases site <;> simp only [isSt, doneN] at hdone hold <;> try omega
      rename_i r' s'
      have hr : r = r' := Fin.ext (by have := r'.isLt; have := q.isLt; have := s'.isLt; omega)
      have hq : q = s' := Fin.ext (by have := r'.isLt; have := q.isLt; have := s'.isLt; omega)
      subst hr hq
      obtain ⟨a, bs, hkind, hw⟩ := store_ev hp (g := g) rfl hk hub
      obtain ⟨pcf, kf⟩ := f
      simp only at hkind hpc
      subst hkind
      refine ⟨i, by omega, pcf, a, bs, hf, ?_, ?_, by rw [hsb]; exact hw, fun l => (hcnt l).symm⟩
      · rw [hpc]
        simp only [Dequant.Site.pc, Dequant.rowBase]
        split_ifs <;> omega
      · rw [hpc]
        have := r.isLt
        have := q.isLt
        simp only [Dequant.Site.pc, Dequant.rowBase]
        split_ifs <;> omega

/-- **A dequant lane's arrival on `dequantReady s` follows each of its 32 chunk stores**: the
store `(r, q)` of the block into the tile `dequant s` of the lane's CTA, with the arrivals on
`dequantReady s` before the store as many as before the arrival. -/
theorem dequant_chunks (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {ia pc c : Nat} {s : Fin 2} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, ia) = some ⟨pc, .arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc⟩)
    (r : Fin 4) (q : Fin 8) :
    ∃ j < ia, ∃ pcw ac bs, X.get (g, j) = some ⟨pcw, .wr ac bs⟩ ∧ DequantAt L g pcw ∧
      MemRow.WsAcc L (g / L.block) ((Region.dequant s).lo + MemRow.dqChunk (g % 128) r q) 16 ac ∧
      arrivals (mbarLoc L c (.dequantReady s)) ((X.tr g).take j) =
        arrivals (mbarLoc L c (.dequantReady s)) ((X.tr g).take ia) := by
  have hg := V5.Frame.lt_of_get hX he
  have hin := wg2_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  simp only [Dequant.inRole, decide_eq_true_eq] at hin
  have hub : ∀ fl, Kind.arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc ≠ .ub fl :=
    fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc
    ⟨hin.1, Nat.lt_succ_of_le hin.2⟩
  obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
  cases site
  case arrD =>
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    have h1 := hk.1.trans (Dequant.ready_loc hp sb)
    simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h1
    have hs := MbarFam.dequantReady.inj (MbarFam.off_inj h1.2)
    obtain ⟨j, hj, pcw, a, bs, hget, hl, hh, hw', hc⟩ :=
      chunk_walk hp hX hFw hg he ia le_rfl _ _ hσ r q (by simp [doneN]; omega)
    refine ⟨j, hj, pcw, a, bs, hget, ⟨hw.1, hw.2, hl, hh⟩, ?_, ?_⟩
    · simp only at hw'
      rw [hs]
      exact hw'
    · rw [wg2_arrivals hp hX hFw hw, wg2_arrivals hp hX hFw hw]
      exact hc _
  case arrF =>
    exfalso
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    have h1 := hk.1.trans (Dequant.free_loc hp sb)
    simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff] at h1
    cases MbarFam.off_inj h1.2.2
  all_goals
    exfalso
    simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

end

end
