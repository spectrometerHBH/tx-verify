-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Kernels.TmlFa4Fwd.Proof.Iface.Values
public import Lemmas.Hw.Tcgen05.TcDataCell
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Tc
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # The correction role's site events in detail (`Ref/TraceCorrSite.lean`)

State-level refinements of `Correction.Control.shape` (no traces): at a state of the correction
control machine (`Control.AtD`), the event the site fires, with its addresses; at a state of the
data machine (`Data.AtD`), also its payload.

* `ev_stat`: the statistics reads (`rscale`, `fsum`, `fmax`) are `Iface.statRd` of their word;
* `ev_rld`, `ev_fld`, `ev_rst` (`cell_rld`, `cell_fld`): the Tensor Memory loads and stores of
  the rescale and final chunks, at the chunk's columns `256 + 128 st + …` of the lane's row;
  `ev_rst_data`: the rescale store's values are the scale times the loaded words;
* `ev_fst`, `ev_fst_data`: a final store element is the staging word `Iface.stageLoc` of column
  `8 j + 4 h + k`, carrying the loaded word over the row sum (`fRecip`);
* `ev_lse`, `ev_lse_data`: the LSE writes at `lseAddr`, carrying `lseSel`;
* `ev_scan`: the scheduler and request reads, at `scanAddr`.

Imports only the correction role's definition and control proof (design risk 7), so that
`Ref/TraceCorr.lean` and `Ref/ValuesCorr.lean` can use it cheaply. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceCorrSite
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert Cert.Shard6

noncomputable section
set_option maxRecDepth 4096

variable {p : Params} {L : Launch} {m : Mem0}

theorem tid_toNat (hp : Pre p L m) (g : Nat) : (tidW L g).toNat = g % 512 := by
  have hb := hp.block
  rw [tidW, Launch.oneDim_tidOf hp.cluster.2.2]
  have : g % L.block < 512 := hb ▸ Nat.mod_lt g (by omega)
  simp only [Dim3.get, truncBits, BitVec.toNat_ofNat, hb] at this ⊢
  omega

theorem row_toNat (hp : Pre p L m) (g : Nat) : (rowW L g).toNat = g % 512 % 128 := by
  have h := tid_toNat hp g
  simp only [rowW, andi, r32, i32, truncBits, BitVec.toNat_and, BitVec.toNat_ofNat] at h ⊢
  rw [h]
  have : (BitVec.ofInt 64 127).toNat % 2 ^ 32 = 127 := by decide
  rw [show g % 512 % 2 ^ 32 = g % 512 by omega]
  rw [this]
  rw [show g % 512 % 2 ^ 64 = g % 512 by omega, show (127 : Nat) % 2 ^ 64 = 2 ^ 7 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]


/-- A non-UB weak scalar shared 32-bit load at sub-step 0 from a 32-bit word register `b`. -/
theorem fires_shared_load {g pc b bw : Nat} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hw : a.elem.width = 32) (hd : a.regs.length = 1) (hsub : t.sub = 0)
    (hx : t.regs b = some (.bits 32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ bs, e.kind = .rd { loc := ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat⟩, size := 4 } bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  have heff : effAddr L g t .shared b a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat⟩ := by
    simp [effAddr, sharedEffAddr, readReg, hx, readBits, bind, Except.bind, pure, Except.pure]
  rw [heff] at hf
  simp only [hw, hd, hsub] at hf
  generalize hA : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat = A at hf ⊢
  by_cases hal : A % 4 = 0
  · have ha : elemAcc ⟨.shared, g / L.block, A⟩ (32 / 8) 1 0 =
        .ok { loc := ⟨.shared, g / L.block, A⟩, size := 4 } := by
      simp [elemAcc, hal, Loc.at, pure, Except.pure]
    simp only [ha, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨bs, by rw [he]⟩
  · have ha : elemAcc ⟨.shared, g / L.block, A⟩ (32 / 8) 1 0 = .error .misaligned := by
      simp [elemAcc, hal, throw, throwThe, MonadExceptOf.throw]
    simp only [ha, Fires] at hf
    exact (hub _ (congrArg Event.kind hf.1)).elim

/-- The statistics word address. -/
theorem statW_addr (hp : Pre p L m) (g : Nat) (off : Nat) (ho : off < 4096) :
    (truncBits 32 (truncBits 32 (statW L g) + BitVec.ofInt 64 (off : Int))).toNat =
      L.sharedBase + off + 4 * (g % 512 % 128) := by
  have hr := row_toNat hp g
  have hs := hp.shared.2.1
  have hrl : g % 512 % 128 < 128 := Nat.mod_lt _ (by decide)
  show (truncBits 32 (truncBits 32 (add32 (sbW L) (shl (rowW L g) 2)) +
    BitVec.ofInt 64 (off : Int))).toNat = _
  generalize rowW L g = R at hr ⊢
  simp only [add32, shl, r32, i32, sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, hr]
  norm_num
  omega

private theorem statRegs {d : Control.D} {t : TState}
    (h : TileRegs p L g d.v t) : t.regs 1627 = some (.bits 32 (statW L g)) := by
  have h' := h.2.2.2.2.2.1
  rwa [show dstRegAt 7936 = 1627 by kernel_rfl] at h'

/-- The statistics read sites: the word (`n = 0`: factor or row sum; `n = 1`: row maximum) the
site reads. -/
@[expose] def statN : Site → Nat
  | .fmax _ => 1
  | _ => 0

private theorem stat_loc (hp : Pre p L m) (g st n : Nat) (hst : st < 2) (hn : n < 2) (off : Int)
    (hoff : off = ((368 + 512 * st + 1024 * n : Nat) : Int)) :
    (⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 (statW L g) + BitVec.ofInt 64 off)).toNat⟩ : Loc) =
      Iface.statLoc L (Iface.cta L g) st (Iface.row L g) n := by
  rw [hoff, statW_addr hp g _ (by omega)]
  simp only [Iface.statLoc, Iface.cta, Iface.row, hp.block, Loc.mk.injEq, true_and]
  omega

/-- **A statistics read** (`rscale`, `fsum`, `fmax` of stage `st`) reads the stage's word of the
lane's row: `Iface.statRd`. -/
theorem ev_stat (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2}
    (hs : d.site = .rscale st ∨ d.site = .fsum st ∨ d.site = .fmax st) :
    ∃ bs, e.kind = Iface.statRd L g st.val (statN d.site) bs := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub
  have hk : k = 0 := by
    rcases hinv with h | h
    · exact h
    · rcases hs with rfl | rfl | rfl <;> exact h.elim
  subst hk
  have hsub0 : t.sub = 0 := hsub
  rcases hs with rfl | rfl | rfl <;> fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
    obtain ⟨bs, he⟩ := fires_shared_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0
      (statRegs hsr.2.1) hf hub
    refine ⟨bs, he.trans ?_⟩
    simp only [Iface.statRd, statN, Kind.rd.injEq, and_true]
    rw [← stat_loc hp g 0 0 (by decide) (by decide) 368 (by norm_num)]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
    obtain ⟨bs, he⟩ := fires_shared_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0
      (statRegs hsr.2.1) hf hub
    refine ⟨bs, he.trans ?_⟩
    simp only [Iface.statRd, statN, Kind.rd.injEq, and_true]
    rw [← stat_loc hp g 1 0 (by decide) (by decide) 880 (by norm_num)]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
    obtain ⟨bs, he⟩ := fires_shared_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0
      (statRegs hsr.2.1) hf hub
    refine ⟨bs, he.trans ?_⟩
    simp only [Iface.statRd, statN, Kind.rd.injEq, and_true]
    rw [← stat_loc hp g 0 0 (by decide) (by decide) 368 (by norm_num)]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
    obtain ⟨bs, he⟩ := fires_shared_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0
      (statRegs hsr.2.1) hf hub
    refine ⟨bs, he.trans ?_⟩
    simp only [Iface.statRd, statN, Kind.rd.injEq, and_true]
    rw [← stat_loc hp g 1 0 (by decide) (by decide) 880 (by norm_num)]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
    obtain ⟨bs, he⟩ := fires_shared_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0
      (statRegs hsr.2.1) hf hub
    refine ⟨bs, he.trans ?_⟩
    simp only [Iface.statRd, statN, Kind.rd.injEq, and_true]
    rw [← stat_loc hp g 0 1 (by decide) (by decide) 1392 (by norm_num)]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
    obtain ⟨bs, he⟩ := fires_shared_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0
      (statRegs hsr.2.1) hf hub
    refine ⟨bs, he.trans ?_⟩
    simp only [Iface.statRd, statN, Kind.rd.injEq, and_true]
    rw [← stat_loc hp g 1 1 (by decide) (by decide) 1904 (by norm_num)]

theorem readBits_w32 {g r : Nat} {t : TState} {x : BitVec 64}
    (hr : t.regs r = some (.bits 32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

/-- A non-UB `tcgen05.ld.32x32b` at sub-step 0 with the implicit wait: its address is the
register's low 32 bits. -/
theorem fires_tcLd_wait0 {g pc ta : Nat} {ds : List Nat} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hs : t.sub = 0)
    (hr : t.regs ta = some (.bits 32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ vals, vals.length = ds.length ∧
      e.kind = .tc (.ld (truncBits 32 x).toNat vals .s32x32b) := by
  rw [tc_ld_load_tmpl hw hs, tcTmpl_tcLd_none (by intro s h; cases h)] at hf
  simp only [ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf
  split_ifs at hf <;> simp only [Tmpl.thenWaitLd, Fires] at hf
  all_goals first
    | exact (hub _ (congrArg Event.kind hf.1)).elim
    | (obtain ⟨vals, hl, he, -⟩ := hf; exact ⟨vals, hl, by rw [he]⟩)

/-- A non-UB `tcgen05.ld.32x32b` without the implicit wait. -/
theorem fires_tcLd_noWait {g pc ta : Nat} {ds : List Nat} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false)
    (hr : t.regs ta = some (.bits 32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ vals, vals.length = ds.length ∧
      e.kind = .tc (.ld (truncBits 32 x).toNat vals .s32x32b) := by
  rw [eventTmpl_tcLd_noWait hw, tcTmpl_tcLd_none (by intro s h; cases h)] at hf
  simp only [ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf
  split_ifs at hf <;> simp only [Fires] at hf
  all_goals first
    | exact (hub _ (congrArg Event.kind hf.1)).elim
    | (obtain ⟨vals, hl, he, -⟩ := hf; exact ⟨vals, hl, by rw [he]⟩)

/-- The register holding the TMEM address of rescale chunk `c` of stage `st`. -/
@[expose] def rldReg (st : Fin 2) (c : Fin 8) : Nat :=
  if c.val = 0 then (if st.val = 0 then 1629 else 1633) else 1636 + 7 * st.val + c.val

/-- The TMEM address word of rescale chunk `c` of stage `st` (columns `256 + 128 st + 16 c`). -/
@[expose] def rldAddrW (L : Launch) (g : Nat) (st : Fin 2) (c : Fin 8) : BitVec 64 :=
  if c.val = 0 then (if st.val = 0 then tm0 L g else tm1 L g)
  else addi (tm0 L g) (128 * st.val + 16 * c.val)

private theorem rld_reg_val {g : Nat} {v : Control.V} {trip : BitVec 64} {t : TState}
    (hT : TileRegs p L g v t) (hR : RoundRegs L g trip t) (st : Fin 2) (c : Fin 8) :
    t.regs (rldReg st c) = some (.bits 32 (rldAddrW L g st c)) := by
  fin_cases st <;> fin_cases c
  · have h := hT.2.2.2.2.2.2.2.1
    rw [show dstRegAt 7940 = 1629 by kernel_rfl] at h
    exact h
  · have h := hR.1
    rw [show dstRegAt 7991 = 1637 by kernel_rfl] at h
    exact h
  · have h := hR.2.1
    rw [show dstRegAt 7992 = 1638 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.1
    rw [show dstRegAt 7993 = 1639 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.1
    rw [show dstRegAt 7994 = 1640 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.1
    rw [show dstRegAt 7995 = 1641 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.1
    rw [show dstRegAt 7996 = 1642 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.1
    rw [show dstRegAt 7997 = 1643 by kernel_rfl] at h
    exact h
  · have h := hT.2.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 7949 = 1633 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.1
    rw [show dstRegAt 7998 = 1644 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 7999 = 1645 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 8000 = 1646 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 8001 = 1647 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 8002 = 1648 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 8003 = 1649 by kernel_rfl] at h
    exact h
  · have h := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 8004 = 1650 by kernel_rfl] at h
    exact h

private def sAt (pc : Nat) : Option Instr := shardInstr Shard6.shardCode Shard6.basePc pc

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins :=
  shard_code Shard6.shardCode_ok h

private def rldCheck (st : Fin 2) (c : Fin 8) : Bool :=
  match sAt (Site.rld st c).pc with
  | some ⟨none, .tcLd ds ta .s32x32b none⟩ =>
    Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) && ds.length == 16 && ta == rldReg st c
  | _ => false

private theorem rldCheck_all : ∀ (st : Fin 2) (c : Fin 8), rldCheck st c = true := by
  decide +kernel

private theorem rld_code (st : Fin 2) (c : Fin 8) :
    ∃ ds, kernel.code[(Site.rld st c).pc]? = some ⟨none, .tcLd ds (rldReg st c) .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) = true ∧ ds.length = 16 := by
  have hck := rldCheck_all st c
  unfold rldCheck at hck
  split at hck
  · next ds ta h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨hw, hl⟩, rfl⟩ := hck
    exact ⟨ds, sAt_kernel h, hw, hl⟩
  · cases hck

theorem quarter_eq (hp : Pre p L m) (g : Nat) :
    quarter L g = BitVec.ofNat 64 (g % 512 % 128 / 32) := by
  have hr := row_toNat hp g
  apply BitVec.eq_of_toNat_eq
  show (shru (rowW L g) 5).toNat = _
  generalize rowW L g = R at hr ⊢
  have hlt : g % 512 % 128 < 128 := Nat.mod_lt _ (by decide)
  simp only [shru, r32, i32, truncBits, BitVec.toNat_ofNat, hr]
  norm_num
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem q_cases (q : Nat) (hq : q < 4) :
    ori (shl (BitVec.ofNat 64 q) 21) 256 = BitVec.ofNat 64 (2 ^ 21 * q + 256) ∧
      ori (shl (BitVec.ofNat 64 q) 21) 384 = BitVec.ofNat 64 (2 ^ 21 * q + 384) := by
  interval_cases q <;> decide

theorem tm0_eq (hp : Pre p L m) (g : Nat) :
    tm0 L g = BitVec.ofNat 64 (2 ^ 21 * (g % 512 % 128 / 32) + 256) := by
  show ori (shl (quarter L g) 21) 256 = _
  rw [quarter_eq hp]
  exact (q_cases _ (by omega)).1

theorem tm1_eq (hp : Pre p L m) (g : Nat) :
    tm1 L g = BitVec.ofNat 64 (2 ^ 21 * (g % 512 % 128 / 32) + 384) := by
  show ori (shl (quarter L g) 21) 384 = _
  rw [quarter_eq hp]
  exact (q_cases _ (by omega)).2

/-- The TMEM address of rescale chunk `c` of stage `st`: lane field `32 (row / 32)` (bits 16 to
31), column `256 + 128 st + 16 c`. -/
theorem rldAddr_toNat (hp : Pre p L m) (g : Nat) (st : Fin 2) (c : Fin 8) :
    (truncBits 32 (rldAddrW L g st c)).toNat =
      2 ^ 21 * (g % 512 % 128 / 32) + 256 + 128 * st.val + 16 * c.val := by
  have hq : g % 512 % 128 / 32 < 4 := by omega
  unfold rldAddrW
  split_ifs with h0 h1
  · rw [tm0_eq hp]; simp only [truncBits, BitVec.toNat_ofNat]; omega
  · rw [tm1_eq hp]; simp only [truncBits, BitVec.toNat_ofNat]; omega
  · rw [tm0_eq hp]
    simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt]
    have : ((((128 * st.val + 16 * c.val : Nat) : Int)) % ((2 ^ 64 : Nat) : Int)).toNat =
        128 * st.val + 16 * c.val := by omega
    push_cast at this ⊢
    omega

/-- The TMEM address of rescale chunk `c` of stage `st` of thread `g`. -/
@[expose] def rldAddr (g : Nat) (st : Fin 2) (c : Fin 8) : Nat :=
  2 ^ 21 * (g % 512 % 128 / 32) + 256 + 128 * st.val + 16 * c.val

/-- **A rescale load** (`rld st c`, sub-step 0) is a `tcgen05.ld.32x32b` of 16 words at the
chunk's TMEM address. -/
theorem ev_rld (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2} {c : Fin 8} (hs : d.site = .rld st c) :
    ∃ vals, vals.length = 16 ∧ e.kind = .tc (.ld (rldAddr g st c) vals .s32x32b) := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub hpc
  subst hs
  have hk : k = 0 := hinv.elim id False.elim
  subst hk
  obtain ⟨ds, hcode, hw, hl⟩ := rld_code st c
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨vals, hvl, he⟩ := fires_tcLd_wait0 (hpc ▸ hw) hsub
    (rld_reg_val hsr.2.1 hsr.2.2.1 st c) hf hub
  refine ⟨vals, hvl.trans hl, ?_⟩
  rw [he, rldAddr_toNat hp]
  rfl

/-- The `.32x32b` cell of register `j` of an access at a correction address with column field
`col` is the lane's row and column `col + j`. -/
theorem cell_corr (hp : Pre p L m) (g q col j : Nat) (hcol : col < 2 ^ 16) :
    tcDataCell32 L g (2 ^ 21 * q + col) j = ⟨Iface.cta L g, Iface.row L g, col + j⟩ := by
  simp only [tcDataCell32, Iface.cta, Iface.row, laneBase, laneOf, hp.block, TcMma.Cell.mk.injEq,
    true_and]
  omega

theorem cell_rld (hp : Pre p L m) (g : Nat) (st : Fin 2) (c : Fin 8) (j : Nat) :
    tcDataCell32 L g (rldAddr g st c) j =
      ⟨Iface.cta L g, Iface.row L g, 256 + 128 * st.val + 16 * c.val + j⟩ := by
  have h := cell_corr hp g (g % 512 % 128 / 32) (256 + 128 * st.val + 16 * c.val) j
    (by omega)
  rw [← h, rldAddr]
  congr 1
  omega

/-- A non-UB `tcgen05.st.32x32b` without a wait hook: its address is the register's low 32 bits
and its values are the operands' values. -/
theorem fires_tcSt {g pc ta : Nat} {ss : List Opnd} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false)
    (hr : t.regs ta = some (.bits 32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ vals, ss.mapM (readValue L g t 32) = .ok vals ∧
      e.kind = .tc (.st (truncBits 32 x).toNat vals .s32x32b) := by
  rw [eventTmpl_tcSt_noWait hw] at hf
  simp only [tcTmpl, ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw] at hf
  split_ifs at hf <;> try (simp only [Fires] at hf; exact (hub _ (congrArg Event.kind hf.1)).elim)
  cases hvs : ss.mapM (readValue L g t 32) with
  | error f => simp only [hvs, Fires] at hf; exact (hub _ (congrArg Event.kind hf.1)).elim
  | ok vs =>
    simp only [hvs] at hf
    split_ifs at hf
    · simp only [Fires] at hf
      exact ⟨vs, rfl, congrArg Event.kind hf.1⟩
    · simp only [Fires] at hf; exact (hub _ (congrArg Event.kind hf.1)).elim

theorem mapM_regs {g n : Nat} {t : TState} (f : Nat → Nat) (vs : Nat → Value)
    (h : ∀ i < n, t.regs (f i) = some (vs i)) :
    ((List.range n).map (fun i => Opnd.reg (f i))).mapM (readValue L g t 32) =
      .ok ((List.range n).map vs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.mapM_append,
      ih (fun i hi => h i (by omega))]
    have hn : readValue L g t 32 (.reg (f n)) = .ok (vs n) := by
      simp [readValue, readReg, h n (by omega), pure, Except.pure]
    simp [hn, bind, Except.bind, pure, Except.pure]

theorem mapM_length {g : Nat} {t : TState} {ss : List Opnd} {vals : List Value}
    (h : ss.mapM (readValue L g t 32) = .ok vals) : vals.length = ss.length := by
  induction ss generalizing vals with
  | nil => simp [pure, Except.pure] at h; subst h; rfl
  | cons s ss ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases h1 : readValue L g t 32 s with
    | error f => simp [h1] at h
    | ok v =>
      cases h2 : ss.mapM (readValue L g t 32) with
      | error f => simp [h1, h2] at h
      | ok vs => simp [h1, h2] at h; subst h; simp [ih h2]

private def rstCheck (st : Fin 2) (c : Fin 8) : Bool :=
  match sAt (Site.rst st c).pc with
  | some ⟨none, .tcSt ta ss .s32x32b⟩ =>
    !(Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc)) && ta == rldReg st c &&
      ss == (List.range 16).map (fun i => Opnd.reg (tcSrcRegAt (rstPc st c) i))
  | _ => false

private theorem rstCheck_all : ∀ (st : Fin 2) (c : Fin 8), rstCheck st c = true := by
  decide +kernel

private theorem rst_code (st : Fin 2) (c : Fin 8) :
    kernel.code[(Site.rst st c).pc]? = some ⟨none, .tcSt (rldReg st c)
      ((List.range 16).map (fun i => Opnd.reg (tcSrcRegAt (rstPc st c) i))) .s32x32b⟩ ∧
      Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc) = false := by
  have hck := rstCheck_all st c
  unfold rstCheck at hck
  split at hck
  · next ta ss h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hck
    obtain ⟨⟨hw, rfl⟩, rfl⟩ := hck
    exact ⟨sAt_kernel h, hw⟩
  · cases hck

/-- **A rescale store** (`rst st c`) is a `tcgen05.st.32x32b` of 16 words at the chunk's TMEM
address (the rescale load's), whose values are the 16 source registers'. -/
theorem ev_rst (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2} {c : Fin 8} (hs : d.site = .rst st c) :
    ∃ vals, ((List.range 16).map (fun i => Opnd.reg (tcSrcRegAt (rstPc st c) i))).mapM
        (readValue L g t 32) = .ok vals ∧ vals.length = 16 ∧
      e.kind = .tc (.st (rldAddr g st c) vals .s32x32b) := by
  obtain ⟨hpc, -, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hpc
  subst hs
  obtain ⟨hcode, hw⟩ := rst_code st c
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨vals, hm, he⟩ := fires_tcSt (hpc ▸ hw) (rld_reg_val hsr.2.1 hsr.2.2.1 st c) hf hub
  refine ⟨vals, hm, by rw [mapM_length hm]; simp, ?_⟩
  rw [he, rldAddr_toNat hp]
  rfl

/-- The 16 values a rescale store writes, on the data machine: the scale times the loaded
words, `(sOf v st).mul (xs i)` for `i < 16`. -/
theorem ev_rst_data (hp : Pre p L m) {g : Nat} {d : Correction.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Data.AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2} {c : Fin 8} (hs : d.site = .rst st c) :
    e.kind = .tc (.st (rldAddr g st c)
      ((List.range 16).map (fun i => fv ((sOf d.v st).mul (d.v.xs i)))) .s32x32b) := by
  obtain ⟨hctl, hdat⟩ := hat
  obtain ⟨vals, hm, -, he⟩ := ev_rst hp (d := Control.erase d) hctl hc hf hub hs
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  have hregs : ∀ i < 16, t.regs (tcSrcRegAt (rstPc st c) i) =
      some (fv ((sOf v st).mul (v.xs i))) := by
    intro i hi
    obtain ⟨-, -, hrs⟩ := hdat
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have := (hrs ⟨j, by omega⟩).1
      simpa [two_mul] using this
    · exact (hrs ⟨j, by omega⟩).2
  rw [mapM_regs (L := L) (g := g) _ _ hregs] at hm
  obtain rfl := (Except.ok.inj hm).symm
  exact he

/-- The register holding the TMEM address of final chunk `j` of stage `st`. -/
@[expose] def fldReg (st : Fin 2) (j : Fin 16) : Nat :=
  if j.val = 0 then (if st.val = 0 then 1629 else 1633) else tcAddrRegAt (fldPc st j)

private def fldCheck (st : Fin 2) (j : Fin 16) : Bool :=
  match sAt (Site.fld st j).pc with
  | some ⟨none, .tcLd ds ta .s32x32b none⟩ =>
    !(Assumptions.all.any (·.tcLdWait (Site.fld st j).pc)) && ds.length == 8 &&
      ta == fldReg st j
  | _ => false

private theorem fldCheck_all : ∀ (st : Fin 2) (j : Fin 16), fldCheck st j = true := by
  decide +kernel

private theorem fld_code (st : Fin 2) (j : Fin 16) :
    ∃ ds, kernel.code[(Site.fld st j).pc]? = some ⟨none, .tcLd ds (fldReg st j) .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.fld st j).pc) = false ∧ ds.length = 8 := by
  have hck := fldCheck_all st j
  unfold fldCheck at hck
  split at hck
  · next ds ta h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hck
    obtain ⟨⟨hw, hl⟩, rfl⟩ := hck
    exact ⟨ds, sAt_kernel h, hw, hl⟩
  · cases hck

/-- The TMEM address word of final chunk `j` of stage `st` (columns `256 + 128 st + 8 j`). -/
@[expose] def fldAddrW (L : Launch) (g : Nat) (st : Fin 2) (j : Fin 16) : BitVec 64 :=
  if j.val = 0 then (if st.val = 0 then tm0 L g else tm1 L g)
  else addi (tm0 L g) (128 * st.val + 8 * j.val)

private theorem fld_reg_val {g : Nat} {v : Control.V} {t : TState} {st : Fin 2} {j : Fin 16}
    {b : Bool} (hT : TileRegs p L g v t) (hF : FinalChunkAddrs L g st j b t) :
    t.regs (fldReg st j) = some (.bits 32 (fldAddrW L g st j)) := by
  unfold fldReg fldAddrW
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    have h1 := hT.2.2.2.2.2.2.2.1
    have h2 := hT.2.2.2.2.2.2.2.2.2.2.2.1
    rw [show dstRegAt 7940 = 1629 by kernel_rfl] at h1
    rw [show dstRegAt 7949 = 1633 by kernel_rfl] at h2
    split_ifs
    · exact h1
    · exact h2
  · simp only [h0, ↓reduceIte]
    have h := hF.1 (by omega)
    fin_cases st
    · simpa using h
    · simpa using h

theorem fldAddr_toNat (hp : Pre p L m) (g : Nat) (st : Fin 2) (j : Fin 16) :
    (truncBits 32 (fldAddrW L g st j)).toNat =
      2 ^ 21 * (g % 512 % 128 / 32) + 256 + 128 * st.val + 8 * j.val := by
  have hq : g % 512 % 128 / 32 < 4 := by omega
  unfold fldAddrW
  split_ifs with h0 h1
  · rw [tm0_eq hp]; simp only [truncBits, BitVec.toNat_ofNat]; omega
  · rw [tm1_eq hp]; simp only [truncBits, BitVec.toNat_ofNat]; omega
  · rw [tm0_eq hp]
    simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt]
    have : ((((128 * st.val + 8 * j.val : Nat) : Int)) % ((2 ^ 64 : Nat) : Int)).toNat =
        128 * st.val + 8 * j.val := by omega
    push_cast at this ⊢
    omega

/-- The TMEM address of final chunk `j` of stage `st` of thread `g`. -/
@[expose] def fldAddr (g : Nat) (st : Fin 2) (j : Fin 16) : Nat :=
  2 ^ 21 * (g % 512 % 128 / 32) + 256 + 128 * st.val + 8 * j.val

/-- **A final load** (`fld st j`) is a `tcgen05.ld.32x32b` of 8 words at the chunk's TMEM
address. -/
theorem ev_fld (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2} {j : Fin 16} (hs : d.site = .fld st j) :
    ∃ vals, vals.length = 8 ∧ e.kind = .tc (.ld (fldAddr g st j) vals .s32x32b) := by
  obtain ⟨hpc, -, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hpc
  subst hs
  obtain ⟨ds, hcode, hw, hl⟩ := fld_code st j
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨vals, hvl, he⟩ := fires_tcLd_noWait (hpc ▸ hw)
    (fld_reg_val hsr.2.1 hsr.2.2.2.2.2.2.2) hf hub
  refine ⟨vals, hvl.trans hl, ?_⟩
  rw [he, fldAddr_toNat hp]
  rfl

theorem cell_fld (hp : Pre p L m) (g : Nat) (st : Fin 2) (j : Fin 16) (i : Nat) :
    tcDataCell32 L g (fldAddr g st j) i =
      ⟨Iface.cta L g, Iface.row L g, 256 + 128 * st.val + 8 * j.val + i⟩ := by
  have h := cell_corr hp g (g % 512 % 128 / 32) (256 + 128 * st.val + 8 * j.val) i
    (by omega)
  rw [← h, fldAddr]
  congr 1
  omega

private theorem and_disj (q u : Nat) (hu : u < 32) : (4096 * q) &&& (128 * u) = 0 := by
  have h1 : ((4096 * q) &&& (128 * u)) % 2 ^ 12 = 0 := by
    rw [Nat.and_mod_two_pow]
    simp [Nat.mul_mod_right]
  have h2 : ((4096 * q) &&& (128 * u)) / 2 ^ 12 = 0 := by
    rw [Nat.and_div_two_pow]
    have : 128 * u / 2 ^ 12 = 0 := by omega
    rw [this, Nat.and_zero]
  omega

private theorem and_3968 (T : Nat) : (128 * T) &&& 3968 = 128 * (T % 32) := by
  have h := Nat.shiftLeft_and_distrib (a := T) (b := 31) (i := 7)
  rw [show (31 : Nat) = 2 ^ 5 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod] at h
  simp only [Nat.shiftLeft_eq] at h
  norm_num at h
  rw [Nat.mul_comm 128 T, ← h, Nat.mul_comm]

/-- The lane's staging row offset: `sb + 128 row`. -/
theorem stg0_toNat (hp : Pre p L m) (g : Nat) :
    (stg0 L g).toNat = L.sharedBase + 128 * (g % 512 % 128) := by
  have hs := hp.shared.2.1
  have hq := quarter_eq hp g
  have ht : tidW L g = W (g % 512) := by rw [eq_W (tidW L g), tid_toNat hp]
  have hT : g % 512 < 512 := Nat.mod_lt _ (by decide)
  show (add32 (sbW L) (r32 (shl (quarter L g) 12) ||| r32 (andi (shl (tidW L g) 7) 3968))).toNat
    = _
  have e1 : shl (quarter L g) 12 = W (g % 512 % 128 / 32 * 2 ^ 12) := by
    rw [hq]; exact shl_W (k := 12) (by norm_num) (by omega)
  have e2 : shl (tidW L g) 7 = W (g % 512 * 2 ^ 7) := by
    rw [ht]; exact shl_W (k := 7) (by norm_num) (by omega)
  rw [e1, e2]
  have h3968 : (i32 3968).toNat = 3968 := by decide
  simp only [add32, andi, r32, sbW, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_or, BitVec.toNat_and]
  rw [show (BitVec.ofInt 64 3968).toNat % 2 ^ 32 = 3968 by decide]
  have hA : g % 512 % 128 / 32 * 2 ^ 12 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 =
      4096 * (g % 512 % 128 / 32) := by omega
  have hB : g % 512 * 2 ^ 7 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = 128 * (g % 512) := by omega
  rw [hA, hB, show (3968 : Nat) % 2 ^ 64 = 3968 by norm_num, and_3968]
  have hor := nat_or_add_and (4096 * (g % 512 % 128 / 32)) (128 * (g % 512 % 32))
  rw [and_disj _ _ (by omega)] at hor
  rw [show 128 * (g % 512 % 32) % 2 ^ 32 % 2 ^ 64 = 128 * (g % 512 % 32) by omega]
  generalize (4096 * (g % 512 % 128 / 32) ||| 128 * (g % 512 % 32)) = Z at hor ⊢
  omega

private theorem and_pow (T s : Nat) : T &&& 2 ^ s = 2 ^ s * (T / 2 ^ s % 2) := by
  have h1 : (T &&& 2 ^ s) % 2 ^ s = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (T &&& 2 ^ s) / 2 ^ s = T / 2 ^ s % 2 := by
    rw [Nat.and_div_two_pow, Nat.div_self (Nat.two_pow_pos s), Nat.and_one_is_mod]
  have := Nat.div_add_mod (T &&& 2 ^ s) (2 ^ s)
  rw [h1, h2] at this
  omega

/-- Bit `s` of the thread index, as the code tests it. -/
theorem tid_bit (hp : Pre p L m) (g s : Nat) (hs : s < 3) :
    scmpi .eq .b (andi (tidW L g) ((2 ^ s : Nat) : Int)) 0 =
      decide (g % 512 % 128 / 2 ^ s % 2 = 0) := by
  have ht : tidW L g = W (g % 512) := by rw [eq_W (tidW L g), tid_toNat hp]
  have hT : g % 512 < 512 := Nat.mod_lt _ (by decide)
  have h2s : 2 ^ s ≤ 4 := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> norm_num
  have hm : 2 ^ s * (g % 512 / 2 ^ s % 2) ≤ 4 * 1 :=
    Nat.mul_le_mul h2s (by have := Nat.mod_lt (g % 512 / 2 ^ s) (show 0 < 2 by decide); omega)
  have he : andi (tidW L g) ((2 ^ s : Nat) : Int) = W (2 ^ s * (g % 512 / 2 ^ s % 2)) := by
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [andi, BitVec.toNat_and, toNat_r32, toNat_i32 (2 ^ s) (by omega),
      toNat_W (show g % 512 < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (show g % 512 < 2 ^ 32 by omega), and_pow,
      toNat_W (by omega)]
  rw [he, scmpi_eq_b_W (by omega)
    (le_refl _) (by norm_num)]
  have hb : g % 512 % 128 / 2 ^ s % 2 = g % 512 / 2 ^ s % 2 := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> norm_num <;> omega
  rw [hb]
  simp only [Int.toNat_zero, Nat.mul_eq_zero, Nat.pow_eq_zero, OfNat.ofNat_ne_zero,
    ne_eq, false_and, false_or]

/-- The 128-byte line of stage `st`'s staging row of thread `g` (from the shared base). -/
@[expose] def stageLine (L : Launch) (g : Nat) (st : Fin 2) : Nat :=
  (L.sharedBase + 3072 + 65536 * st.val) / 128 + g % 512 % 128

private theorem stageLine_mul (hp : Pre p L m) (g : Nat) (st : Fin 2) :
    128 * stageLine L g st = L.sharedBase + 3072 + 65536 * st.val + 128 * (g % 512 % 128) := by
  have := hp.shared.1
  unfold stageLine; omega

theorem fsb_col (hp : Pre p L m) (g : Nat) (st : Fin 2) :
    Col (128 * stageLine L g st) (g % 512 % 128) 0 (FinalStageBase L g st) := by
  have hs := hp.shared
  have h0 := stg0_toNat hp g
  have hrow : g % 512 % 128 < 128 := Nat.mod_lt _ (by decide)
  have hn : stageLine L g st % 8 = g % 512 % 128 % 8 := by unfold stageLine; omega
  fin_cases st
  · show Col _ _ 0 (xor32 (andi (shru (stg1 L g) 3) 112) (stg1 L g))
    refine col_swz ?_ (by rw [stageLine_mul hp]; omega) hn
    show (addi (stg0 L g) 3072).toNat = _
    generalize stg0 L g = S at h0 ⊢
    simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt, h0, stageLine_mul hp]
    norm_num
    omega
  · show Col _ _ 0 (xor32 (andi (shru (addi (stg0 L g) 68608) 3) 112) (addi (stg0 L g) 68608))
    refine col_swz ?_ (by rw [stageLine_mul hp]; simp; omega) hn
    generalize stg0 L g = S at h0 ⊢
    simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt, h0, stageLine_mul hp]
    norm_num
    omega

private theorem mv (hp : Pre p L m) {g a k : Nat} {x : BitVec 64} (s : Nat) (hs : s < 3)
    (h : Col a (g % 512 % 128) k x) (hk : k < 8) (hb : k / 2 ^ s % 2 = 0)
    (ha : a + 128 < 2 ^ 32) :
    Col a (g % 512 % 128) (k ^^^ 2 ^ s) (add32 x (sel
      (scmpi .eq .b (andi (tidW L g) ((2 ^ s : Nat) : Int)) 0)
      (i32 ((16 * 2 ^ s : Nat) : Int)) (i32 (-((16 * 2 ^ s : Nat) : Int))))) := by
  rw [tid_bit hp g s hs]
  exact col_move h hk hs hb ha rfl

/-- A non-UB weak 32-bit store: element `t.sub` of its sources, at the effective address plus
`4 t.sub`. -/
theorem fires_store {g pc b bw : Nat} {sp : Space} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {loc : Loc}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hw : a.elem.width = 32) (hloc : effAddr L g t sp b a.addr.off = .ok loc)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ op v, a.srcs[t.sub]? = some op ∧ (readValue L g t 32 op >>= storeValue 32) = .ok v ∧
      e.kind = .wr { loc := loc.at (4 * t.sub), size := 4, elem := t.sub } v.toBytes := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakStore hr hs hb hk hsem] at hf
  simp only [storeTmpl, hloc, hw, bind, Except.bind] at hf
  by_cases hal : loc.addr % (4 * a.srcs.length) = 0
  · have ha : elemAcc loc (32 / 8) a.srcs.length t.sub =
        .ok { loc := loc.at (4 * t.sub), size := 4, elem := t.sub } := by
      have h4 : (32 / 8 : Nat) = 4 := rfl
      simp only [elemAcc, h4, hal, OfNat.ofNat_ne_zero, ne_eq, not_true_eq_false, or_self,
        ↓reduceIte, pure, Except.pure]
    simp only [ha] at hf
    cases hsrc : a.srcs[t.sub]? with
    | none => simp only [hsrc, Fires] at hf; exact (hub _ (congrArg Event.kind hf.1)).elim
    | some op =>
      simp only [hsrc] at hf
      cases hv : (readValue L g t 32 op >>= storeValue 32) with
      | error f =>
        simp only [bind, Except.bind] at hv
        simp only [hv, Fires] at hf; exact (hub _ (congrArg Event.kind hf.1)).elim
      | ok v =>
        simp only [bind, Except.bind] at hv
        simp only [hv, Fires] at hf
        exact ⟨op, v, rfl, hv, congrArg Event.kind hf.1⟩
  · have ha : elemAcc loc (32 / 8) a.srcs.length t.sub = .error .misaligned := by
      have h4 : (32 / 8 : Nat) = 4 := rfl
      simp [elemAcc, h4, hal, throw, throwThe, MonadExceptOf.throw]
    simp only [ha, Fires] at hf
    exact (hub _ (congrArg Event.kind hf.1)).elim

/-- **An LSE write** (`lse h`) writes the 4-byte word at the row's LSE address `lseAddr`, plus
`512 h` (stage `h`'s row is 128 rows further). -/
theorem ev_lse {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {h : Fin 2} (hs : d.site = .lse h) :
    ∃ bs, e.kind = .wr ⟨⟨.global, 0,
      (lseAddr p L g d.v.scheduler + BitVec.ofInt 64 (512 * h.val : Nat)).toNat⟩,
      4, false, false, .cta, 0, false⟩ bs := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub hpc
  subst hs
  have hk : k = 0 := hinv.elim id False.elim
  subst hk
  have hsub0 : t.sub = 0 := hsub
  have hreg := hsr.2.2.2.1
  rw [show dstRegAt 9071 = 7491 by kernel_rfl] at hreg
  have hrb : readBits L g t 64 (.reg 7491) = .ok (lseAddr p L g v.scheduler) := by
    simp only [readBits, readReg, hreg, bind, Except.bind, pure, Except.pure, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have := BitVec.isLt (lseAddr p L g v.scheduler)
    omega
  fin_cases h
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
    have hloc : effAddr L g t .global 7491 0 = .ok ⟨.global, 0,
        (lseAddr p L g v.scheduler + BitVec.ofInt 64 0).toNat⟩ := by
      simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
    obtain ⟨op, w, -, -, he⟩ := fires_store (hf := hf) rfl rfl rfl rfl rfl rfl hloc hub
    refine ⟨w.toBytes, ?_⟩
    rw [he, hsub0]
    simp [Loc.at]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_81)
    have hloc : effAddr L g t .global 7491 512 = .ok ⟨.global, 0,
        (lseAddr p L g v.scheduler + BitVec.ofInt 64 512).toNat⟩ := by
      simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
    obtain ⟨op, w, -, -, he⟩ := fires_store (hf := hf) rfl rfl rfl rfl rfl rfl hloc hub
    refine ⟨w.toBytes, ?_⟩
    rw [he, hsub0]
    simp [Loc.at]

theorem lseSel_bytes (p : Params) (rs : ℝ) (rm : Mx) : (lseSel p rs rm).bytes = 4 := by
  unfold lseSel Assumption.erealValue
  split_ifs <;> rfl

/-- On the data machine, an LSE write's bytes are `lseSel` of stage `h`'s row sum and maximum. -/
theorem ev_lse_data {g : Nat} {d : Correction.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Data.AtD p L g d t)
    (hinv : (Data.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {h : Fin 2} (hs : d.site = .lse h) :
    e.kind = .wr { loc := ⟨.global, 0,
      (lseAddr p L g d.v + BitVec.ofInt 64 (512 * h.val : Nat)).toNat⟩, size := 4 }
      (lseSel p (rsOf d.v h) (rmOf d.v h)).toBytes := by
  obtain ⟨hctl, hdat⟩ := hat
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hctl
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub hpc
  subst hs
  have hk : k = 0 := hinv.elim id False.elim
  subst hk
  have hsub0 : t.sub = 0 := hsub
  have hreg := hsr.2.2.2.1
  rw [show dstRegAt 9071 = 7491 by kernel_rfl,
    show lseAddr p L g (Control.erase ⟨.lse h, v, 0⟩).v.scheduler = lseAddr p L g v from rfl]
    at hreg
  have hrb : readBits L g t 64 (.reg 7491) = .ok (lseAddr p L g v) := by
    simp only [readBits, readReg, hreg, bind, Except.bind, pure, Except.pure, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have := BitVec.isLt (lseAddr p L g v)
    omega
  fin_cases h
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
    have hloc : effAddr L g t .global 7491 0 = .ok ⟨.global, 0,
        (lseAddr p L g v + BitVec.ofInt 64 0).toNat⟩ := by
      simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
    obtain ⟨op, w, hop, hw, he⟩ := fires_store (hf := hf) rfl rfl rfl rfl rfl rfl hloc hub
    rw [hsub0] at hop he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
    subst hop
    have hd := hdat.1
    rw [show dstRegAt 9064 = 1655 by kernel_rfl] at hd
    have hsv : ∀ a b, storeValue 32 (lseSel p a b) = .ok (lseSel p a b) :=
      fun a b => storeValue_of_bytes (by rw [lseSel_bytes])
    simp only [readValue, readReg, hd, bind, Except.bind, pure, Except.pure, hsv] at hw
    rw [he, ← Except.ok.inj hw]
    simp [Loc.at, rsOf, rmOf]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_81)
    have hloc : effAddr L g t .global 7491 512 = .ok ⟨.global, 0,
        (lseAddr p L g v + BitVec.ofInt 64 512).toNat⟩ := by
      simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
    obtain ⟨op, w, hop, hw, he⟩ := fires_store (hf := hf) rfl rfl rfl rfl rfl rfl hloc hub
    rw [hsub0] at hop he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
    subst hop
    have hd : t.regs (dstRegAt 9078) = some (lseSel p v.rs1 v.rm1) := hdat
    rw [show dstRegAt 9078 = 1656 by kernel_rfl] at hd
    have hsv : ∀ a b, storeValue 32 (lseSel p a b) = .ok (lseSel p a b) :=
      fun a b => storeValue_of_bytes (by rw [lseSel_bytes])
    simp only [readValue, readReg, hd, bind, Except.bind, pure, Except.pure, hsv] at hw
    rw [he, ← Except.ok.inj hw]
    simp [Loc.at, rsOf, rmOf]

/-- The base register of final store `(j, h)` of stage `st`: the stage's swizzled row base for
the first store of a 4-chunk group, else the chunk's own address register. -/
@[expose] def fstBaseReg (st : Fin 2) (j : Fin 16) (h : Fin 2) : Nat :=
  if j.val % 4 = 0 ∧ h.val = 0 then (if st.val = 0 then dstRegAt 8462 else dstRegAt 8459)
  else memAddrRegAt (Site.pc (.fst st ⟨j.val % 4, by omega⟩ h))

private def fstCheck (st : Fin 2) (j : Fin 16) (h : Fin 2) : Bool :=
  match sAt (Site.fst st j h).pc with
  | some ⟨none, .mem a⟩ =>
    decide (a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧ a.kind = .store ∧
      a.sem = .weak ∧ a.elem.width = 32) &&
      a.addr.base == .reg (fstBaseReg st j h) 32 &&
      a.addr.off == ((16384 * (j.val / 4) : Nat) : Int) &&
      a.srcs == (List.range 4).map (fun i => Opnd.reg (memSrcRegAt (Site.fst st j h).pc i))
  | _ => false

private theorem fstCheck_all : ∀ (st : Fin 2) (j : Fin 16) (h : Fin 2), fstCheck st j h = true := by
  decide +kernel

private theorem fst_code (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    ∃ a : MemAccess, kernel.code[(Site.fst st j h).pc]? = some ⟨none, .mem a⟩ ∧
      a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧ a.kind = .store ∧
      a.sem = .weak ∧ a.elem.width = 32 ∧ a.addr.base = .reg (fstBaseReg st j h) 32 ∧
      a.addr.off = ((16384 * (j.val / 4) : Nat) : Int) ∧
      a.srcs = (List.range 4).map (fun i => Opnd.reg (memSrcRegAt (Site.fst st j h).pc i)) := by
  have hck := fstCheck_all st j h
  unfold fstCheck at hck
  split at hck
  · next a hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩ := hck
    exact ⟨a, sAt_kernel hc, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · cases hck

private theorem col_xor (a i k k' : Nat) {x : BitVec 64} (h : Col a i k x) (hk : k = k') :
    Col a i k' x := hk ▸ h

/-- The base register of final store `(j, h)` holds the address of column
`2 (j mod 4) + h` (xor the row's line) of the stage's staging line. -/
theorem fst_base (hp : Pre p L m) {g : Nat} {t : TState} {st : Fin 2} {j : Fin 16} {h : Fin 2}
    (hFC : FinalControlRegs p L g t) (hF : FinalChunkAddrs L g st j (decide (h.val = 1)) t) :
    ∃ x, t.regs (fstBaseReg st j h) = some (.bits 32 x) ∧
      Col (128 * stageLine L g st) (g % 512 % 128) (2 * (j.val % 4) + h.val) x := by
  have hA : 128 * stageLine L g st + 128 < 2 ^ 32 := by
    have := hp.shared.2.1; rw [stageLine_mul hp]; have := st.isLt; omega
  have c0 := fsb_col hp g st
  have c1 := col_xor _ _ _ 1 (mv hp 0 (by decide) c0 (by decide) (by decide) hA) (by decide)
  have c2 := col_xor _ _ _ 2 (mv hp 1 (by decide) c0 (by decide) (by decide) hA) (by decide)
  have c4 := col_xor _ _ _ 4 (mv hp 2 (by decide) c0 (by decide) (by decide) hA) (by decide)
  have c3 := col_xor _ _ _ 3 (mv hp 0 (by decide) c2 (by decide) (by decide) hA) (by decide)
  have c5 := col_xor _ _ _ 5 (mv hp 0 (by decide) c4 (by decide) (by decide) hA) (by decide)
  have c6 := col_xor _ _ _ 6 (mv hp 1 (by decide) c4 (by decide) (by decide) hA) (by decide)
  have c7 := col_xor _ _ _ 7 (mv hp 0 (by decide) c6 (by decide) (by decide) hA) (by decide)
  obtain ⟨-, hF2, hF3, hF4, hF5, hF6, hF7, hF8⟩ := hF
  have hj := j.isLt
  have f2 : ∀ q : 2 < 16, (⟨2, q⟩ : Fin 16) = 2 := fun _ => rfl
  have f3 : ∀ q : 3 < 16, (⟨3, q⟩ : Fin 16) = 3 := fun _ => rfl
  rcases (by omega : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3)
    with hr | hr | hr | hr <;>
    fin_cases h <;> fin_cases st <;>
    simp (config := {decide := true}) only [fstBaseReg, hr, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, and_true, and_false, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
      Nat.reduceMul, Nat.reduceAdd, f2, f3] at hF2 hF3 hF4 hF5 hF6 hF7 hF8 ⊢
  · exact ⟨_, hFC.2.2.2.2.2.1, c0⟩
  · exact ⟨_, hFC.2.2.2.2.1, c0⟩
  · exact ⟨_, hF5 (by omega), c1⟩
  · exact ⟨_, hF5 (by omega), c1⟩
  · exact ⟨_, hF2 (by omega), c2⟩
  · exact ⟨_, hF2 (by omega), c2⟩
  · exact ⟨_, hF6 (by omega), c3⟩
  · exact ⟨_, hF6 (by omega), c3⟩
  · exact ⟨_, hF3 (by omega), c4⟩
  · exact ⟨_, hF3 (by omega), c4⟩
  · exact ⟨_, hF7 (by omega), c5⟩
  · exact ⟨_, hF7 (by omega), c5⟩
  · exact ⟨_, hF4 (by omega), c6⟩
  · exact ⟨_, hF4 (by omega), c6⟩
  · exact ⟨_, hF8 (by omega), c7⟩
  · exact ⟨_, hF8 (by omega), c7⟩

private theorem eff_shared_reg {g b : Nat} {t : TState} {x : BitVec 64} (off : Int)
    (hx : t.regs b = some (.bits 32 x)) :
    effAddr L g t .shared b off =
      .ok ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ := by
  simp [effAddr, sharedEffAddr, readReg, hx, readBits, bind, Except.bind, pure, Except.pure]

private theorem fst_addr (hp : Pre p L m) (g : Nat) (st : Fin 2) (j : Fin 16) (h : Fin 2) (k : Nat)
    (hk : k < 4) {x : BitVec 64}
    (hc : Col (128 * stageLine L g st) (g % 512 % 128) (2 * (j.val % 4) + h.val) x) :
    (⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x +
      BitVec.ofInt 64 ((16384 * (j.val / 4) : Nat) : Int))).toNat⟩ : Loc).at (4 * k) =
      Iface.stageLoc L (Iface.cta L g) st.val (Iface.row L g) (8 * j.val + 4 * h.val + k) 0 := by
  have hs := hp.shared.2.1
  have hl := stageLine_mul hp g st
  have hj := j.isLt
  have hh := h.isLt
  have hx8 := col_xor_lt (g % 512 % 128 % 8) (by omega) (2 * (j.val % 4) + h.val) (by omega)
  unfold Col at hc
  have hst := st.isLt
  have hd1 : (8 * j.val + 4 * h.val + k) / 32 = j.val / 4 := by omega
  have hd2 : (8 * j.val + 4 * h.val + k) % 32 / 4 = 2 * (j.val % 4) + h.val := by omega
  have hd3 : (8 * j.val + 4 * h.val + k) % 4 = k := by omega
  simp only [Iface.stageLoc, Iface.cta, Iface.row, Loc.at, hp.block, hd1, hd2, hd3,
    Loc.mk.injEq, true_and]
  rw [Nat.xor_comm]
  have hbase : Iface.Sh.base (.staging ⟨st.val % 2, Nat.mod_lt _ (by decide)⟩) =
      3072 + 65536 * st.val := by
    simp only [Iface.Sh.base]; omega
  rw [hbase]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  push_cast
  omega

/-- **A final store** (`fst st j h`, element `d.k`) writes the 4-byte word of column
`8 j + 4 h + d.k` of stage `st`'s staging row (`Iface.stageLoc`, swizzled). -/
theorem ev_fst (hp : Pre p L m) {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2} {j : Fin 16} {h : Fin 2}
    (hs : d.site = .fst st j h) :
    ∃ bs, e.kind = .wr { loc := (Iface.stageLoc L (Iface.cta L g) st.val (Iface.row L g)
      (8 * j.val + 4 * h.val + d.k.val) 0), size := 4, elem := d.k.val } bs := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub hpc ⊢
  subst hs
  obtain ⟨a, hcode, h1, h2, h3, h4, h5, h6, h7, -⟩ := fst_code st j h
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨x, hx, hcol⟩ := fst_base hp hsr.2.2.1 hsr.2.2.2.2.2.2.2
  have hloc := eff_shared_reg (L := L) (g := g) a.addr.off hx
  obtain ⟨op, w, -, -, he⟩ := fires_store h1 h2 h6 h3 h4 h5 hloc hf hub
  refine ⟨w.toBytes, ?_⟩
  rw [he, hsub, h7, fst_addr hp g st j h k.val k.isLt hcol]

private theorem fst_srcs {g : Nat} {v : V} {t : TState} {st : Fin 2} {j : Fin 16} {h : Fin 2}
    {k : Fin 4} (hd : DataAt p L g ⟨.fst st j h, v, k⟩ t) (i : Nat) (hi : i < 4) :
    t.regs (memSrcRegAt (Site.fst st j h).pc i) =
      some (fv (v.ys (4 * h.val + i) * fRecip (rsOf v st))) := by
  fin_cases st <;> fin_cases h
  · obtain ⟨-, -, -, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨-, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨-, -, -, -, -, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨-, -, -, -, -, -, h0, h1, h2, h3⟩ := hd
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- On the data machine, a final store's bytes are the loaded word `4 h + d.k` of the chunk times
the guarded reciprocal of the stage's row sum. -/
theorem ev_fst_data (hp : Pre p L m) {g : Nat} {d : Correction.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Data.AtD p L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {st : Fin 2} {j : Fin 16} {h : Fin 2}
    (hs : d.site = .fst st j h) :
    e.kind = .wr { loc := (Iface.stageLoc L (Iface.cta L g) st.val (Iface.row L g)
      (8 * j.val + 4 * h.val + d.k.val) 0), size := 4, elem := d.k.val }
      (fv (d.v.ys (4 * h.val + d.k.val) * fRecip (rsOf d.v st))).toBytes := by
  obtain ⟨hctl, hdat⟩ := hat
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hctl
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub hpc ⊢
  subst hs
  obtain ⟨a, hcode, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fst_code st j h
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨x, hx, hcol⟩ := fst_base hp hsr.2.2.1 hsr.2.2.2.2.2.2.2
  have hloc := eff_shared_reg (L := L) (g := g) a.addr.off hx
  obtain ⟨op, w, hop, hw, he⟩ := fires_store h1 h2 h6 h3 h4 h5 hloc hf hub
  have hsub' : t.sub = k.val := hsub
  rw [hsub', h8, List.getElem?_map, List.getElem?_range k.isLt, Option.map_some,
    Option.some.injEq] at hop
  subst hop
  have hr := fst_srcs hdat k.val k.isLt
  have hsv : storeValue 32 (fv (v.ys (4 * h.val + k.val) * fRecip (rsOf v st))) =
      .ok (fv (v.ys (4 * h.val + k.val) * fRecip (rsOf v st))) := storeValue_of_bytes rfl
  simp only [readValue, readReg, hr, bind, Except.bind, pure, Except.pure, hsv] at hw
  rw [he, hsub', h7, fst_addr hp g st j h k.val k.isLt hcol, ← Except.ok.inj hw]

/-- A non-UB weak scalar global 32-bit load at sub-step 0 from a 64-bit address register. -/
theorem fires_global_load {g pc b bw : Nat} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {y : BitVec 64}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .global)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hw : a.elem.width = 32) (hd : a.regs.length = 1) (hsub : t.sub = 0)
    (hx : t.regs b = some (.bits 64 y))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ bs, e.kind = .rd
      { loc := (⟨.global, 0, (y + BitVec.ofInt 64 a.addr.off).toNat⟩ : Loc), size := 4 } bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  have hrb : readBits L g t 64 (.reg b) = .ok y := by
    simp only [readBits, readReg, hx, bind, Except.bind, pure, Except.pure, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have := BitVec.isLt y
    omega
  have heff : effAddr L g t .global b a.addr.off =
      .ok ⟨.global, 0, (y + BitVec.ofInt 64 a.addr.off).toNat⟩ := by
    simp only [effAddr, hrb, bind, Except.bind, pure, Except.pure]
  rw [heff] at hf
  simp only [hw, hd, hsub] at hf
  generalize (y + BitVec.ofInt 64 a.addr.off).toNat = A at hf ⊢
  by_cases hal : A % 4 = 0
  · have ha : elemAcc ⟨.global, 0, A⟩ (32 / 8) 1 0 =
        .ok { loc := ⟨.global, 0, A⟩, size := 4 } := by
      simp [elemAcc, hal, Loc.at, pure, Except.pure]
    simp only [ha, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨bs, by rw [he]⟩
  · have ha : elemAcc ⟨.global, 0, A⟩ (32 / 8) 1 0 = .error .misaligned := by
      simp [elemAcc, hal, throw, throwThe, MonadExceptOf.throw]
    simp only [ha, Fires] at hf
    exact (hub _ (congrArg Event.kind hf.1)).elim

/-- The 64-bit address a value names (`0` for a value of another kind). -/
@[expose] def vb64 : Value → BitVec 64
  | .bits _ x => x
  | _ => 0

/-- The global word a scheduler or request read site reads: the lane's `cu_seqlens_q` word,
the loop round's, or the chosen request's `cu_seqlens_q` pair and used-K length. -/
@[expose] def scanAddr (p : Params) (L : Launch) (g : Nat) (d : Control.D) : Nat :=
  match d.site with
  | .word .first | .word .second => (vb64 (addrU p.cuQBase (laneW L g))).toNat
  | .word _ => (vb64 (addrS p.cuQBase (reqOf L g d.v.sc.grp))).toNat
  | .q0 => (vb64 (addrS p.cuQBase (chosen d.v.sc))).toNat
  | .q1 => (vb64 (addrS p.cuQBase (chosen d.v.sc)) + BitVec.ofInt 64 4).toNat
  | .uk => (vb64 (addrS p.usedKBase (chosen d.v.sc))).toNat
  | _ => 0

/-- **A scheduler or request read** (`word k`, `q0`, `q1`, `uk`) reads the 4-byte global word at
`scanAddr`. -/
theorem ev_scan {g : Nat} {d : Control.D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    ∃ bs, e.kind = .rd { loc := ⟨.global, 0, scanAddr p L g d⟩, size := 4 } bs := by
  obtain ⟨hpc, hsub, -, -, -, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  simp only at hs hsub
  have hk : k = 0 := by
    rcases hinv with h | h
    · exact h
    · rcases hs with ⟨_, rfl⟩ | rfl | rfl | rfl <;> exact h.elim
  subst hk
  have hsub0 : t.sub = 0 := hsub
  rcases hs with ⟨sc, rfl⟩ | rfl | rfl | rfl
  · cases sc
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_87)
      have hx := hsr.2.2
      rw [show dstRegAt 7760 = 8988 by kernel_rfl] at hx
      obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
      exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_88)
      have hx := hsr.2.2.2.2.2.2.2.2.2
      rw [show dstRegAt 7820 = 8990 by kernel_rfl] at hx
      obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
      exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_98)
      have hx := hsr.2.2.2.2.2
      rw [show dstRegAt 9088 = 9531 by kernel_rfl] at hx
      obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
      exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_99)
      have hx := hsr.2.2.2.2.2.2.2.2.2
      rw [show dstRegAt 9143 = 9533 by kernel_rfl] at hx
      obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
      exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_89)
    have hx := hsr.2.2.2
    rw [show dstRegAt 7954 = 8992 by kernel_rfl] at hx
    obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
    exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_90)
    have hx := hsr.2.2.2.1
    rw [show dstRegAt 7954 = 8992 by kernel_rfl] at hx
    obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
    exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_91)
    have hx := hsr.2.2.2.2
    rw [show dstRegAt 7958 = 8993 by kernel_rfl] at hx
    obtain ⟨bs, he⟩ := fires_global_load rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx hf hub
    exact ⟨bs, by rw [he]; simp [scanAddr, vb64]⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceCorrSite
