-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
public import Kernels.TmlFa4Fwd.Data.Shard1Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert
noncomputable section
set_option maxRecDepth 4096
local macro "pcc_loader" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, w64, decide_true, decide_false, $ts,*]))
/-! ### 7.1 Zero-instruction & uniform packet sites (`commit`, `xl`, `lw`, `cp`, `xh`) -/

private theorem commit_next_pc_chk : (List.finRange 6).all (fun k =>
    commitPc k.val + 1 == arrivePc k.val) = true := by decide +kernel

theorem stepAt_commit {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.commit per half, v, k⟩ := by
  have hok := List.all_eq_true.mp commit_chk (pkFin per half) (List.mem_finRange _)
  have hpc1 := List.all_eq_true.mp commit_next_pc_chk (pkFin per half) (List.mem_finRange _)
  simp only [beq_iff_eq] at hpc1
  split at hok
  · rename_i hcm
    have hck : kernel.code[(Site.commit per half).pc]? = some ⟨none, .cpAsyncCommit⟩ :=
      s01_code hcm
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    simp only [eventTmpl, cpAsyncTmpl, Fires] at hf
    obtain ⟨he, hu⟩ := hf
    obtain rfl := Option.some.inj hu
    refine PostS.here (d' := D.mk' (.arrive per half) v) ?_ ?_ (.inl rfl)
    · simp [code, succ]
    · exact ⟨by simpa [PTX.next, hat.1, Site.pc, pkFin] using hpc1, hat.2.1,
        by rw [PTX.next]; simp [hat.2.2.1, hk0], by rw [PTX.next]; simpa [hk0] using hat.2.2.2.1,
        hat.2.2.2.2.1, hat.2.2.2.2.2⟩
  · contradiction

private theorem xl_fresh_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i =>
    let k := pkf.val
    let h : Fin 2 := ⟨i.val / 8, by omega⟩
    let d := dstRegAt (xlPc k i)
    let szK := if k % 2 = 1 then k - 1 else k
    (!packetFixedRegs.contains d) &&
    (d != dstRegAt (lwPc k h)) && (d != dst1RegAt (lwPc k h)) &&
    (d != srcRegAt (xlPc k 1 + 3) 1) &&
    (d != cpAsyncDstAt (cpPc k 0)) && (d != cpAsyncDstAt (cpPc k 1)) &&
    (if k ≥ 2 ∧ i.val = 1 then d != srcRegAt (xlPc k 1 + 4) 1 else true) &&
    (if k % 2 = 0 then d != srcRegAt (cpPc k i - 1) 2 else true) &&
    ((List.finRange 16).all (fun j => d != cpAsyncSzAt (cpPc szK j))))) = true := by decide +kernel


theorem stepAt_xl {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xl per half i, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) i
  have hfr := fin2_all xl_fresh_chk (pkFin per half) i
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ d0 s0 lane0 _ _ _ hl hx0 _
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, hl0⟩, -⟩ := hok
    have hck : kernel.code[(Site.xl per half i).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d0], [.reg s0, .imm lane0, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx0
    have hd0 : dstRegAt (xlPc (pk per half) i) = d0 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) i]? = _ from hck]
    have hs0 : dstRegAt (lwPc (pk per half) ⟨i.val / 8, by omega⟩) = s0 := by
      unfold dstRegAt
      rw [show kernel.code[lwPc (pk per half) ⟨i.val / 8, by omega⟩]? = _ from s01_code hl]
      simp [hm]
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hr0 : t.regs s0 = some (w32 v.l0) := by
      rw [← hs0]; exact hat.2.2.2.2.2.2.1
    have hlane : readBits L g t 32 (.imm lane0) = .ok (BitVec.ofNat 64 (i.val % 8)) := by
      have hl0' : lane0 = ((i.val % 8 : Nat) : Int) := by omega
      rw [hl0']
      have h8 : i.val % 8 = 0 ∨ i.val % 8 = 1 ∨ i.val % 8 = 2 ∨ i.val % 8 = 3 ∨
          i.val % 8 = 4 ∨ i.val % 8 = 5 ∨ i.val % 8 = 6 ∨ i.val % 8 = 7 := by omega
      rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] <;>
        pcc_close [readBits, truncBits, pure, Except.pure]
    have ha : readValue L g t 32 (.reg s0) = .ok (w32 v.l0) := by
      simp [readValue, readReg, hr0, pure, Except.pure]
    have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ :=
      site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
        (readBits_imm (n := 6175) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, pkFin, hd0] at hfr
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfix, hlw0⟩, hlw1⟩, hoff⟩, hdst0⟩, hdst1⟩, hroff⟩, hpr⟩, hszf⟩ := hfr
        have hfix' : d0 ∉ packetFixedRegs := not_mem_of_contains_false hfix
        have hne_fix : ∀ r ∈ packetFixedRegs, (PTX.next (setReg t d0 (.bits 32 x))).regs r =
            t.regs r := fun r hr => setReg_regs_ne (fun heq => hfix' (heq ▸ hr))
        have hne_sz : ∀ j : Fin 16, j.val < (if half then 16 else i.val) →
            (PTX.next (setReg t d0 (.bits 32 x))).regs
              (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) =
            t.regs (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) := by
          intro j _
          have h := List.all_eq_true.mp hszf j (List.mem_finRange _)
          simp only [bne_iff_ne] at h
          cases per <;> cases half <;> exact setReg_regs_ne h.symm
        refine PostS.here (d' := D.mk' (.xh per half i) { v with x0 := x })
          (by simp [code, succ, he, word32]) ?_ (.inl rfl)
        refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1,
          by simp [PTX.next, setReg, hat.2.2.1, hk0],
          by simp [PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
          packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
        obtain ⟨r1, r2, r3, r4, r5, r5', r6, -, -⟩ := hat.2.2.2.2.2.2
        refine ⟨by rw [next_regs, setReg_regs_ne hlw0.symm]; exact r1,
          by rw [next_regs, setReg_regs_ne hlw1.symm]; exact r2,
          fun hi => by
            rcases hi with hge | h2
            · rw [next_regs, setReg_regs_ne hoff.symm]; exact r3 (.inl hge)
            · omega,
          fun hi => by
            rcases hi with hge | h2
            · rw [next_regs, setReg_regs_ne hdst0.symm]; exact r4 (.inl hge)
            · omega,
          fun hi => by
            rcases hi with hge | ⟨-, h2⟩
            · rw [next_regs, setReg_regs_ne hdst1.symm]; exact r5 (.inl hge)
            · omega,
          fun hnp hi => by
            rcases hi with ⟨-, h2⟩ | ⟨hi1, -⟩
            · omega
            · have hk2 : pk per half ≥ 2 := by cases per <;> cases half <;> simp_all [pk]
              simp only [hk2, hi1, and_self, ↓reduceIte, bne_iff_ne] at hroff
              rw [next_regs, setReg_regs_ne hroff.symm]; exact r5' hnp (.inr ⟨hi1, by decide⟩),
          fun hnh _ => by
            have hk0' : pk per half % 2 = 0 := by cases per <;> cases half <;> simp_all [pk]
            simp only [hk0', ↓reduceIte, bne_iff_ne] at hpr
            rw [next_regs, setReg_regs_ne hpr.symm]; exact r6 hnh (by decide),
          fun _ => by rw [next_regs, hd0, setReg_regs_eq],
          fun h2 => by omega⟩
      · exact PostS.stop (by simp [code, succ, he, word32, hbw])
    | _ => exact PostS.stop (by simp [code, succ, he, word32])
  · contradiction

private theorem lw_fresh_chk : (List.finRange 6).all (fun pkf => (List.finRange 2).all (fun h =>
    let k := pkf.val
    let i0 : Fin 16 := ⟨8 * h.val, by omega⟩
    let d0 := dstRegAt (lwPc k h)
    let d1 := dst1RegAt (lwPc k h)
    let szK := if k % 2 = 1 then k - 1 else k
    (lwPc k h + 1 == xlPc k i0) && (d0 != d1) &&
    ([d0, d1].all (fun d =>
      (!packetFixedRegs.contains d) &&
      (d != srcRegAt (xlPc k 1 + 3) 1) &&
      (d != cpAsyncDstAt (cpPc k 0)) && (d != cpAsyncDstAt (cpPc k 1)) &&
      (if k % 2 = 0 then d != srcRegAt (cpPc k i0 - 1) 2 else true) &&
      ((List.finRange 16).all (fun j => d != cpAsyncSzAt (cpPc szK j))))))) = true := by
  decide +kernel

private theorem lw_regs_chk : (List.finRange 6).all (fun pkf => (List.finRange 2).all (fun h =>
    match s01Instr (lwPc pkf.val h) with
    | some ⟨none, .mem a⟩ =>
      (a.regs == [dstRegAt (lwPc pkf.val h), dst1RegAt (lwPc pkf.val h)]) && (a.ext == .same)
    | _ => false)) = true := by decide +kernel

theorem stepAt_lw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {h : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.lw per half h, v, k⟩ := by
  have hok := fin2_all lw_chk (pkFin per half) h
  have hfr := fin2_all lw_fresh_chk (pkFin per half) h
  have hrg := fin2_all lw_regs_chk (pkFin per half) h
  dsimp only at hok
  split at hok
  · rename_i a hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hck : kernel.code[(Site.lw per half h).pc]? = some ⟨none, .mem a⟩ := s01_code hcode
    rw [hcode] at hrg
    simp only [Bool.and_eq_true, beq_iff_eq] at hrg
    obtain ⟨haregs, haext⟩ := hrg
    refine sAt_of_post (hcode := hck)
      (by simp [Op.isLocal, hok.1.1.1.1.1.1.1.2]) rfl fun {t e u} hat _ hf => ?_
    have hlb : t.regs (if pk per half = 2 ∨ pk per half = 4 then 7293 else 7292) =
        some (b64 (L.localBase + if pk per half = 2 ∨ pk per half = 4 then 32 else 0)) := by
      by_cases h24 : pk per half = 2 ∨ pk per half = 4
      · simp only [h24, ↓reduceIte]
        have hr := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
        simp only [rStart_eq] at hr; exact hr
      · simp only [h24, ↓reduceIte]
        have hr := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.1
        simp only [rStart_eq] at hr; exact hr
    have hloc : accessLoc L g t a = .ok ⟨.local, g, wrapAddr 64
        (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
        (if h.val = 0 then 0 else 8)⟩ := by
      have htr : wrapAddr 64 (truncBits 64
          (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0))
          (if h.val = 0 then 0 else 8) =
          wrapAddr 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
          (if h.val = 0 then 0 else 8) := by simp [wrapAddr, truncBits]
      simp only [accessLoc, hok.1.1.1.1.1.1.1.2, hok.1.2, hok.2, pkFin, Bool.or_eq_true,
        beq_iff_eq, bind, Except.bind, pure, Except.pure]
      have hrb : readBits L g t 64 (.reg
          (if pk per half = 2 ∨ pk per half = 4 then 7293 else 7292)) =
          .ok (truncBits 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)) := by
        split_ifs at hlb ⊢ <;> simpa [lb, b64] using readBits_of_reg hlb
      rw [hrb]; simp [wrapAddr, truncBits]
    have hal : wrapAddr 64 (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0)
        (if h.val = 0 then 0 else 8) % (a.elem.width / 8 * 2) = 0 := by
      rw [hok.1.1.2]
      have h32 := hp.localMemory.1
      split_ifs with h24 hh0
      · rw [lb, wrap64_zero_ofNat]; exact localBase_mod8 h32 32
      · rw [lb, wrap64_eight_ofNat]; exact localBase_mod8 h32 40
      · rw [lb, wrap64_zero_ofNat]; exact localBase_mod8 h32 0
      · rw [lb, wrap64_eight_ofNat]; exact localBase_mod8 h32 8
    have hgo : a.hints.globalOnly = false := by rw [hok.1.1.1.1.2]; rfl
    have hnc : a.nc = false := by simpa using hok.1.1.1.1.1.2
    have htmpl := tmpl_load_local_v2 (A := Assumptions.all) hck hck
      hok.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.1.1.2
      hok.1.1.1.1.1.1.2 hnc hgo hok.1.1.1.2 haregs hloc hat.2.2.1
      (by simp [hok.1.1.2]) hal
    rw [htmpl] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    simp only [afterAccessLoad, haext, hok.1.1.2] at hu
    cases hrb : rebuild 3 bs with
    | error _ =>
      simp only [hrb, bind, Except.bind, Option.some.injEq] at hu
      subst hu
      have hnext : (code p L g w).next ⟨.lw per half h, v, k⟩ e = none := by
        fin_cases k <;> simp [code, succ, he, hrb]
      exact PostS.fault hnext rfl
    | ok val =>
      simp only [hrb, Option.some.injEq] at hu
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hacc0 := hat.2.2.2.1
          fin_cases k
          · -- k = 0 -> k = 1
            have hnext : (code p L g w).next ⟨.lw per half h, v, 0⟩ e =
                some (some ⟨.lw per half h, { v with l0 := x }, 1⟩) := by
              simp [code, succ, he, hrb, word32]
            have hsub0 : t.sub = 0 := hat.2.2.1
            have hacc_nil : t.acc = [] := hacc0
            simp only [hsub0, hacc_nil, bind, Except.bind, extendLoaded,
              pure, Except.pure, List.length_cons, List.length_nil,
              show (0 + 1 < 2) = true by decide, ↓reduceIte, List.nil_append] at hu
            subst hu
            refine PostS.here hnext ?_ (.inr trivial)
            exact ⟨hat.1, hat.2.1, rfl, rfl, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
          · -- k = 1 -> xl (8*h)
            have hnext : (code p L g w).next ⟨.lw per half h, v, 1⟩ e =
                some (some (D.mk' (.xl per half ⟨8 * h.val, by omega⟩) { v with l1 := x })) := by
              simp [code, succ, he, hrb, word32]
            have hsub1 : t.sub = 1 := hat.2.2.1
            have hacc_one : t.acc = [.bits 32 v.l0] := hacc0
            simp only [hsub1, hacc_one, bind, Except.bind, extendLoaded,
              pure, Except.pure, List.length_cons, List.length_nil,
              show ¬ (1 + 1 < 2) by decide, ↓reduceIte, List.cons_append, List.nil_append,
              setRegs, pkFin] at hu
            subst hu
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_cons, List.all_nil,
              Bool.and_true, Bool.not_eq_true', pkFin] at hfr
            obtain ⟨⟨hpc1, hd01⟩, ⟨hfr0, hfr1⟩⟩ := hfr
            obtain ⟨⟨⟨⟨⟨hfix0, hoff0⟩, hdst00⟩, hdst10⟩, hpr0⟩, hsz0⟩ := hfr0
            obtain ⟨⟨⟨⟨⟨hfix1, hoff1⟩, hdst01⟩, hdst11⟩, hpr1⟩, hsz1⟩ := hfr1
            have hfix0' := not_mem_of_contains_false hfix0
            have hfix1' := not_mem_of_contains_false hfix1
            let d0 := dstRegAt (lwPc (pk per half) h)
            let d1 := dst1RegAt (lwPc (pk per half) h)
            have hwr : ∀ r, r ≠ d0 → r ≠ d1 →
                (setReg (setReg t d0 (Value.bits 32 v.l0)) d1 (Value.bits 32 x)).regs r =
                t.regs r := by
              intro r hr0 hr1
              rw [setReg_regs_ne hr1, setReg_regs_ne hr0]
            have hne_fix : ∀ r ∈ packetFixedRegs,
                (setReg (setReg t d0 (Value.bits 32 v.l0)) d1 (Value.bits 32 x)).regs r =
                t.regs r :=
              fun r hr => hwr r (fun heq => hfix0' (by
                dsimp only [d0] at heq; rw [← heq]; exact hr))
                (fun heq => hfix1' (by dsimp only [d1] at heq; rw [← heq]; exact hr))
            have hne_sz : ∀ j : Fin 16, j.val < (if half then 16 else 8 * h.val) →
                (setReg (setReg t d0 (Value.bits 32 v.l0)) d1 (Value.bits 32 x)).regs
                  (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) =
                t.regs (cpAsyncSzAt (cpPc (if half then pk per half - 1 else pk per half) j)) := by
              intro j _
              have h0 := List.all_eq_true.mp hsz0 j (List.mem_finRange _)
              have h1 := List.all_eq_true.mp hsz1 j (List.mem_finRange _)
              simp only [bne_iff_ne] at h0 h1
              cases per <;> cases half <;> exact hwr _ h0.symm h1.symm
            refine PostS.here hnext ?_ (.inl rfl)
            refine ⟨by simpa [hat.1, Site.pc] using hpc1, hat.2.1, rfl, rfl,
              startRegs_frame hat.2.2.2.2.1 (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
              packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
            have hdiv : (⟨8 * h.val, by omega⟩ : Fin 16).val / 8 = h.val := by simp
            have hfin : (⟨(⟨8 * h.val, by omega⟩ : Fin 16).val / 8, by omega⟩ : Fin 2) = h :=
              Fin.ext hdiv
            refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h01 => by rcases h01 with ⟨-, h2⟩ | ⟨h1, -⟩ <;>
              (simp at *), ?_, fun h1 => by omega, fun h2 => by omega⟩
            · rw [hfin]; change (setReg (setReg t d0 _) d1 _).regs d0 = _
              rw [setReg_regs_ne hd01, setReg_regs_eq]
            · rw [hfin]; change (setReg (setReg t d0 _) d1 _).regs d1 = _
              rw [setReg_regs_eq]
            · intro hge
              rcases hge with hge | h2
              · have hh1 : h.val = 1 := by simp at hge; omega
                exact (hwr _ hoff0.symm hoff1.symm).trans (hat.2.2.2.2.2.2.2 hh1).1
              · omega
            · intro hge
              rcases hge with hge | h2
              · have hh1 : h.val = 1 := by simp at hge; omega
                exact (hwr _ hdst00.symm hdst01.symm).trans (hat.2.2.2.2.2.2.2 hh1).2.1
              · omega
            · intro hge
              rcases hge with hge | ⟨-, h2⟩
              · have hh1 : h.val = 1 := by simp at hge; omega
                exact (hwr _ hdst10.symm hdst11.symm).trans (hat.2.2.2.2.2.2.2 hh1).2.2
              · omega
            · intro hnh _
              have hk0' : pk per half % 2 = 0 := by cases per <;> cases half <;> simp_all [pk]
              simp only [hk0', ↓reduceIte, bne_iff_ne] at hpr0 hpr1
              exact (hwr _ hpr0.symm hpr1.symm).trans (hat.2.2.2.2.2.2.1 hnh)
        · exact PostS.stop (by fin_cases k <;> simp [code, succ, he, hrb, word32, hbw])
      | _ =>
        exact PostS.stop (by fin_cases k <;> simp [code, succ, he, hrb, word32])
  · contradiction

private theorem cp_step_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i =>
    (List.finRange 2).all (fun c =>
    match s01Instr (cpPc pkf.val i + c.val) with
    | some ⟨none, .cpAsync db _ sb _ 16 (.size (.reg _)) none⟩ =>
      (db == cpAsyncDstAt (cpPc pkf.val (if i.val % 2 = 0 then 0 else 1))) &&
      (sb == cpAsyncSrcAt (cpPc pkf.val i))
    | _ => false))) = true := by decide +kernel

private theorem cp_next_chk : (List.finRange 6).all (fun pkf => (List.finRange 16).all (fun i =>
    let k := pkf.val
    if h15 : i.val = 15 then cpPc k i + 2 == commitPc k
    else
      let i1 : Fin 16 := ⟨i.val + 1, by omega⟩
      let nextPc := if i.val = 7 then lwPc k 1 else xlPc k i1
      if k % 2 = 1 then cpPc k i + 2 == nextPc
      else
        let setpPc := cpPc k i + 2
        let lenReg := if k = 0 then dstRegAt 541 else if k = 2 then dstRegAt 1001 else dstRegAt 1467
        let h1 : Fin 2 := ⟨i1.val / 8, by omega⟩
        match s01Instr setpPc with
        | some ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some p],
            [.reg lr, .imm imm]⟩⟩ =>
          (setpPc + 1 == nextPc) && (setpPc < 1907) &&
          (lr == lenReg) && (imm == (8 * i1.val : Int)) &&
          (p == srcRegAt (cpPc k i1 - 1) 2) &&
          (!packetFixedRegs.contains p) &&
          (p != dstRegAt (lwPc k h1)) && (p != dst1RegAt (lwPc k h1)) &&
          (p != srcRegAt (xlPc k 1 + 3) 1) &&
          (p != cpAsyncDstAt (cpPc k 0)) && (p != cpAsyncDstAt (cpPc k 1)) &&
          (if k ≥ 2 ∧ i.val = 0 then p != srcRegAt (xlPc k 1 + 4) 1 else true) &&
          ((List.finRange 16).all (fun j => p != cpAsyncSzAt (cpPc k j)))
        | _ => false)) = true := by decide +kernel

private theorem execLocal_setp_gt_s32 {L : Launch} {g pr lr : Nat} {imm : Int} {t : TState}
    {x : BitVec 64} (h : t.regs lr = some (w32 x)) :
    execLocal L g t (.int ⟨.setp .gt none, .int .s 32, false, [some pr], [.reg lr, .imm imm]⟩) =
      .ok (PTX.next (setReg t pr (.pred (scmpi .gt .s x imm)))) := by
  have hrb : readBits L g t 32 (.reg lr) = .ok (truncBits 32 x) := readBits_of_reg h
  have him : readBits L g t 32 (.imm imm) = .ok (truncBits 32 (BitVec.ofInt 64 imm)) := by
    simp [readBits, pure, Except.pure]
  have hrule : (Op.int ⟨.setp .gt none, .int .s 32, false, [some pr],
      [.reg lr, .imm imm]⟩).rule = some .threadInt := rfl
  simp only [execLocal, hrule, execInt, hrb, him, DType.width, DType.kind?,
    Option.getD, bind, Except.bind, pure, Except.pure, scmpi, i32, r32, setReg, PTX.next]

theorem stepAt_cp {p : Params} {L : Launch} {g w : Nat}
    {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.cp per half i c, v, k⟩ := by
  have hok := fin3_all cp_step_chk (pkFin per half) i c
  split at hok
  · rename_i db doff sb soff srcSz hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hck : kernel.code[(Site.cp per half i c).pc]? =
        some ⟨none, .cpAsync db doff sb soff 16 (.size (.reg srcSz)) none⟩ := s01_code hcode
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hdb : t.regs db = some (w32 (if i.val % 2 = 0 then cpDstWord L g v per half
        else cpDstWordOdd L g v per half)) := by
      rw [hok.1]
      by_cases hev : i.val % 2 = 0
      · simp only [hev, ↓reduceIte]; exact hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
      · simp only [hev, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · exact hat.2.2.2.2.2.2.2.2.2.2.1 (.inr ⟨hi1, rfl⟩)
        · exact hat.2.2.2.2.2.2.2.2.2.2.1 (.inl (by omega))
    have hsb : t.regs sb = some (w64 (add64 (v.x0 ||| v.x1 <<< 32)
        (if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
         else wideU2 (andi (shl (tidW L g) 3) 56)))) := by
      rw [hok.2]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
    rcases fires_cpAsync_or_ub hdb hsb hf with ⟨n, he, hu⟩ | ⟨f, -, hu⟩
    · obtain rfl := Option.some.inj hu
      fin_cases c
      · -- c = 0 -> c = 1 (Post.here)
        refine PostS.here (d' := D.mk' (.cp per half i 1) v)
          (by simp [code, succ]) ?_ (.inl rfl)
        exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1,
          by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
          hat.2.2.2.2.1, hat.2.2.2.2.2⟩
      · -- c = 1 -> next (xl (i+1), lw 1, or commit)
        have hnx := fin2_all cp_next_chk (pkFin per half) i
        by_cases h15 : i.val = 15
        · -- i = 15 -> commit (Post.here)
          simp only [pkFin, h15, ↓reduceDIte, beq_iff_eq] at hnx
          refine PostS.here (d' := D.mk' (.commit per half) v)
            (by simp [code, succ, h15]) ?_ (.inl rfl)
          have hpk16 : PacketRegs p L g w v per half 16 t := by
            simpa [h15] using hat.2.2.2.2.2.1
          exact ⟨by simpa [PTX.next, hat.1, Site.pc, Nat.add_assoc] using hnx, hat.2.1,
            by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
            hat.2.2.2.2.1, hpk16⟩
        · simp only [pkFin, h15, ↓reduceDIte] at hnx
          by_cases hhalf : half = true
          · -- V packet, i < 15 -> lw 1 (if i = 7) or xl (i+1) (Post.here)
            subst hhalf
            have hcond : pk per true % 2 = 1 := by cases per <;> rfl
            simp only [hcond, ↓reduceIte, beq_iff_eq] at hnx
            by_cases h7 : i.val = 7
            · simp only [h7, ↓reduceIte] at hnx
              refine PostS.here (d' := D.mk' (.lw per true 1) v)
                (by simp [code, succ, h7]) ?_ (.inl rfl)
              refine ⟨by simpa [PTX.next, hat.1, Site.pc, Nat.add_assoc] using hnx, hat.2.1,
                by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
                hat.2.2.2.2.1, ?_⟩
              have hpk8 : PacketRegs p L g w v per true 8 (PTX.next t) := by
                simpa [h7] using packetRegs_frame (t' := PTX.next t) hat.2.2.2.2.2.1
                  (fun _ _ => rfl) (fun _ _ => rfl)
              refine ⟨hpk8, fun hnh => (hnh rfl).elim,
                fun _ => ⟨hat.2.2.2.2.2.2.2.2.1 (.inr rfl),
                  hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl),
                  hat.2.2.2.2.2.2.2.2.2.2.1 (.inl (by omega))⟩⟩
            · simp only [h7, ↓reduceIte] at hnx
              let i1 : Fin 16 := ⟨i.val + 1, by omega⟩
              have hi_add : i + 1 = i1 := Fin.ext (by simp [i1, Fin.val_add]; omega)
              refine PostS.here (d' := D.mk' (.xl per true i1) v)
                (by simp [code, succ, h15, h7, hi_add]) ?_ (.inl rfl)
              have hdiv : i1.val / 8 = i.val / 8 := by dsimp only [i1]; omega
              have hfin : (⟨i1.val / 8, by omega⟩ : Fin 2) = ⟨i.val / 8, by omega⟩ := Fin.ext hdiv
              refine ⟨by simpa [PTX.next, hat.1, Site.pc, Nat.add_assoc, i1] using hnx, hat.2.1,
                by simp [PTX.next, hat.2.2.1, hk0], by simpa [PTX.next, hk0] using hat.2.2.2.1,
                hat.2.2.2.2.1, hat.2.2.2.2.2.1, ?_⟩
              obtain ⟨r1, r2, r3, r4, r5, r5', -, -, -⟩ := hat.2.2.2.2.2.2
              refine ⟨by rwa [hfin], by rwa [hfin], fun _ => r3 (.inr rfl),
                fun _ => r4 (.inr rfl),
                fun hge => r5 (by
                  rcases hge with hge | ⟨-, h0⟩
                  · by_cases hi1 : i.val = 1
                    · exact .inr ⟨hi1, rfl⟩
                    · exact .inl (by dsimp only [i1] at hge; omega)
                  · omega),
                fun hnp h01 => by
                  rcases h01 with ⟨-, h2⟩ | ⟨hi1, -⟩
                  · omega
                  · exact r5' hnp (.inl ⟨by dsimp only [i1] at hi1; omega, rfl⟩),
                fun hnh _ => (hnh rfl).elim, fun h1 => by omega, fun h2 => by omega⟩
          · -- K packet (half = false), i < 15 -> 1 setp.gt.s32 instr to lw 1 or xl (i+1)
            have hhf : half = false := Bool.eq_false_iff.mpr hhalf
            subst hhf
            have hcond : ¬ (pk per false % 2 = 1) := by cases per <;> simp [pk]
            simp only [hcond, ↓reduceIte] at hnx
            split at hnx
            · rename_i pr lr imm hsp
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hnx
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnpc, hlt1907⟩, hlr⟩, himm⟩, hpr⟩, hfix⟩, hlw0⟩, hlw1⟩, hoff⟩,
                hdst0⟩, hdst1⟩, hroff⟩, hszf⟩ := hnx
              let i1 : Fin 16 := ⟨i.val + 1, by omega⟩
              let insS : Instr := ⟨none, .int ⟨.setp .gt none, .int .s 32, false, [some pr],
                [.reg lr, .imm imm]⟩⟩
              have htbl : checkCodeTable kernel [(cpPc (pk per false) i + 2, insS)] :=
                checkCodeTable_cons (s01_code hsp) checkCodeTable_nil
              have hlen :
                  t.regs lr = some (w32 (if per = .prime then lenPrime L g v else v.len)) := by
                rw [hlr]; cases per
                · exact hat.2.2.2.2.2.1.2.2.1
                · exact hat.2.2.2.2.2.1.2.2.2.2.2.2
                · exact hat.2.2.2.2.2.1.2.2.2.2.1
              have heval : execLocal L g (PTX.next t) insS.op =
                  .ok (PTX.next (setReg (PTX.next t) pr
                    (.pred (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
                      (8 * i1.val))))) := by
                have himm' : imm = (8 * i1.val : Int) := himm
                simpa only [insS, himm'] using execLocal_setp_gt_s32 (L := L) (g := g)
                  (pr := pr) (t := PTX.next t) (imm := (8 * i1.val : Int)) hlen
              have hpc_next : (PTX.next t).pc = cpPc (pk per false) i + 2 := by
                simp only [PTX.next, hat.1, Site.pc]
              have hlt' : cpPc (pk per false) i + 2 < 1907 := of_decide_eq_true hlt1907
              have hexec := execPath_one_local hpc_next hat.2.1 rfl rfl hlt' heval
              let t' := PTX.next (setReg (PTX.next t) pr
                (.pred (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
                  (8 * i1.val))))
              have hfix' : pr ∉ packetFixedRegs := not_mem_of_contains_false hfix
              have hne_fix : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r :=
                fun r hr => setReg_regs_ne (fun heq => hfix' (heq ▸ hr))
              have hne_sz : ∀ j : Fin 16, j.val < i1.val →
                  t'.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
                  t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
                intro j _
                have h := List.all_eq_true.mp hszf j (List.mem_finRange _)
                simp only [bne_iff_ne] at h
                exact setReg_regs_ne h.symm
              by_cases h7 : i.val = 7
              · simp only [h7, ↓reduceIte] at hnpc
                refine PostS.lands (d' := D.mk' (.lw per false 1) v)
                  (by simp [code, succ, h7]) htbl ⟨t', hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t', PTX.next, setReg, Site.pc] at hpc_next ⊢; omega, hat.2.1,
                  by simp [t', PTX.next, setReg, hat.2.2.1, hk0],
                  by simpa [t', PTX.next, setReg, hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  ?_, ?_, ?_⟩
                · simpa [h7] using packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz
                · intro _
                  have hi1_8 : i1 = ⟨8 * (1 : Fin 2).val,
                      by omega⟩ := Fin.ext (by dsimp only [i1]; omega)
                  rw [← hi1_8, ← hpr]
                  simpa [t', next_regs, i1, h7] using (setReg_regs_eq (t := PTX.next t) (d := pr)
                    (val := .pred (scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
                      (8 * i1.val))))
                · intro _
                  exact ⟨by rw [next_regs,
                      setReg_regs_ne hoff.symm]; exact hat.2.2.2.2.2.2.2.2.1 (.inr rfl),
                    by rw [next_regs,
                        setReg_regs_ne hdst0.symm]; exact hat.2.2.2.2.2.2.2.2.2.1 (.inr rfl),
                    by rw [next_regs, setReg_regs_ne hdst1.symm]
                       exact hat.2.2.2.2.2.2.2.2.2.2.1 (.inl (by omega))⟩
              · simp only [h7, ↓reduceIte] at hnpc
                have hi_add : i + 1 = i1 := Fin.ext (by simp [i1, Fin.val_add]; omega)
                refine PostS.lands (d' := D.mk' (.xl per false i1) v)
                  (by simp [code, succ, h15, h7, hi_add]) htbl ⟨t', hexec, ?_, .inl rfl⟩
                have hdiv : i1.val / 8 = i.val / 8 := by dsimp only [i1]; omega
                have hfin : (⟨i1.val / 8, by omega⟩ : Fin 2) = ⟨i.val / 8, by omega⟩ := Fin.ext hdiv
                refine ⟨by simp only [t', PTX.next, setReg, Site.pc, i1] at hpc_next ⊢; omega,
                    hat.2.1,
                  by simp [t', PTX.next, setReg, hat.2.2.1, hk0],
                  by simpa [t', PTX.next, setReg, hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
                obtain ⟨r1, r2, r3, r4, r5, r5', -, -, -⟩ := hat.2.2.2.2.2.2
                refine ⟨by rw [next_regs, setReg_regs_ne hlw0.symm]; rwa [hfin],
                  by rw [next_regs, setReg_regs_ne hlw1.symm]; rwa [hfin],
                  fun _ => by rw [next_regs, setReg_regs_ne hoff.symm]; exact r3 (.inr rfl),
                  fun _ => by rw [next_regs, setReg_regs_ne hdst0.symm]; exact r4 (.inr rfl),
                  fun hge => by
                    rw [next_regs, setReg_regs_ne hdst1.symm]
                    rcases hge with hge | ⟨-, h0⟩
                    · by_cases hi1 : i.val = 1
                      · exact r5 (.inr ⟨hi1, rfl⟩)
                      · exact r5 (.inl (by dsimp only [i1] at hge; omega))
                    · omega,
                  fun hnp h01 => by
                    rcases h01 with ⟨-, h2⟩ | ⟨hi1, -⟩
                    · omega
                    · have hi0 : i.val = 0 := by dsimp only [i1] at hi1; omega
                      have hk2 : pk per false ≥ 2 := by cases per <;> simp_all [pk]
                      simp only [hk2, hi0, and_self, ↓reduceIte, bne_iff_ne] at hroff
                      rw [next_regs, setReg_regs_ne hroff.symm]
                      exact r5' hnp (.inl ⟨hi0, rfl⟩),
                  fun _ _ => by rw [← hpr]; exact setReg_regs_eq,
                  fun h1 => by omega, fun h2 => by omega⟩
            · contradiction
    · cases hu
  · contradiction

private theorem execLocal_pack_b64 {L : Launch} {g d a b : Nat} {t : TState} {x0 x1 : BitVec 64}
    (ha : t.regs a = some (w32 x0)) (hb : t.regs b = some (w32 x1)) :
    execLocal L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w64 (x0 ||| x1 <<< 32)))) := by
  have hrule : (Op.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩).rule =
      some .threadMove := rfl
  have hra : readValue L g t 32 (.reg a) = .ok (w32 x0) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hrb : readValue L g t 32 (.reg b) = .ok (w32 x1) := by
    simp [readValue, readReg, hb, pure, Except.pure]
  simp only [execLocal, hrule, execMove, DType.width, hra, hrb, Value.bytes, bind, Except.bind,
    pure, Except.pure, joinValue, w32, w64, setReg, PTX.next]
  rfl

private theorem execLocal_add_s64 {L : Launch} {g d a b : Nat} {t : TState} {xa xb : BitVec 64}
    (ha : t.regs a = some (w64 xa)) (hb : t.regs b = some (w64 xb)) :
    execLocal L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w64 (add64 xa xb)))) := by
  have hrule : (Op.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hva : readValue L g t 64 (.reg a) = .ok (w64 xa) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hvb : readValue L g t 64 (.reg b) = .ok (w64 xb) := by
    simp [readValue, readReg, hb, pure, Except.pure]
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbb : readBits L g t 64 (.reg b) = .ok (truncBits 64 xb) := readBits_of_reg hb
  simp only [execLocal, hrule, execInt, DType.width, hva, hvb, hba, hbb, bind, Except.bind,
    pure, Except.pure, add64, r64, w64, setReg, PTX.next]

private theorem execLocal_selp_b32 {L : Launch} {g d p : Nat} {t : TState} {b : Bool}
    (hp : t.regs p = some (.pred b)) :
    execLocal L g t (.int ⟨.selp, .int .b 32, false, [some d], [.imm 16, .imm 0, .reg p]⟩) =
      .ok (PTX.next (setReg t d (w32 (sel b (i32 16) (i32 0))))) := by
  have hrule : (Op.int ⟨.selp, .int .b 32, false, [some d],
      [.imm 16, .imm 0, .reg p]⟩).rule = some .threadMove := rfl
  have h16 : readValue L g t 32 (.imm 16) = .ok (w32 (i32 16)) := by
    pcc_close [readValue, readBits, truncBits, pure, Except.pure, w32, i32]
  have h0 : readValue L g t 32 (.imm 0) = .ok (w32 (i32 0)) := by
    pcc_close [readValue, readBits, truncBits, pure, Except.pure, w32, i32]
  cases b <;> simp only [execLocal, hrule, execMove, DType.width, readReg, hp, h16, h0,
    Value.bytes, bind, Except.bind, pure, Except.pure, sel, setReg, PTX.next, ↓reduceIte,
    Bool.false_eq_true]

private def xhGe2RowOk (pkf : Fin 6) (i : Fin 16) : Bool :=
  if i.val < 2 then true
  else
    let k := pkf.val
    let xpc := xlPc k i
    let h : Fin 2 := ⟨i.val / 8, by omega⟩
    let szK := if k % 2 = 1 then k - 1 else k
    let d1 := dstRegAt (xpc + 1)
    let rOff := srcRegAt (xlPc k 1 + 3) 1
    match s01Instr (xpc + 2), s01Instr (xpc + 3) with
    | some ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩,
      some ⟨none, .int ⟨.add, .int .s 64, false, [some rS], [.reg rP', .reg rO]⟩⟩ =>
      let baseOk :=
        (rX0 == dstRegAt xpc) && (rX1 == d1) && (rP' == rP) && (rO == rOff) &&
        (rS == cpAsyncSrcAt (cpPc k i)) && (xpc + 4 < 1907) &&
        (d1 != rX0) && (rP != rO) &&
        ([d1, rP, rS].all (fun r =>
          (!packetFixedRegs.contains r) &&
          (r != dstRegAt (lwPc k h)) && (r != dst1RegAt (lwPc k h)) &&
          (r != rOff) && (r != cpAsyncDstAt (cpPc k 0)) && (r != cpAsyncDstAt (cpPc k 1)) &&
          ((List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc szK j)))))
      if k % 2 = 1 then
        baseOk && (xpc + 4 == cpPc k i)
      else
        match s01Instr (xpc + 4) with
        | some ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
            [.imm 16, .imm 0, .reg rPr]⟩⟩ =>
          baseOk && (xpc + 5 == cpPc k i) && (xpc + 5 < 1907) &&
          (rPr == srcRegAt (cpPc k i - 1) 2) && (rZ == cpAsyncSzAt (cpPc k i)) &&
          (d1 != rPr) && (rP != rPr) && (rS != rPr) && (rZ != rS) &&
          (!packetFixedRegs.contains rZ) &&
          (rZ != dstRegAt (lwPc k h)) && (rZ != dst1RegAt (lwPc k h)) &&
          (rZ != rOff) && (rZ != cpAsyncDstAt (cpPc k 0)) && (rZ != cpAsyncDstAt (cpPc k 1)) &&
          ((List.finRange 16).all (fun j => if j.val < i.val then rZ != cpAsyncSzAt (cpPc k j)
            else true))
        | _ => false
    | _, _ => false

private theorem xh_ge2_chk0 : (List.finRange 16).all (xhGe2RowOk 0) = true := by decide +kernel
private theorem xh_ge2_chk1 : (List.finRange 16).all (xhGe2RowOk 1) = true := by decide +kernel
private theorem xh_ge2_chk2 : (List.finRange 16).all (xhGe2RowOk 2) = true := by decide +kernel
private theorem xh_ge2_chk3 : (List.finRange 16).all (xhGe2RowOk 3) = true := by decide +kernel
private theorem xh_ge2_chk4 : (List.finRange 16).all (xhGe2RowOk 4) = true := by decide +kernel
private theorem xh_ge2_chk5 : (List.finRange 16).all (xhGe2RowOk 5) = true := by decide +kernel

private theorem xh_ge2_chk (pkf : Fin 6) (i : Fin 16) : xhGe2RowOk pkf i = true := by
  fin_cases pkf
  · exact List.all_eq_true.mp xh_ge2_chk0 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk1 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk2 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk3 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk4 i (List.mem_finRange _)
  · exact List.all_eq_true.mp xh_ge2_chk5 i (List.mem_finRange _)

private theorem stepAt_xh_ge2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} (hge2 : 2 ≤ i.val) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half i, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) i
  have hge := xh_ge2_chk (pkFin per half) i
  unfold xhGe2RowOk at hge
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ _ _ _ d1 s1 lane1 hl _ hx1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, -⟩, hl1⟩ := hok
    have hck : kernel.code[(Site.xh per half i).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d1], [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx1
    have hd1 : dstRegAt (xlPc (pk per half) i + 1) = d1 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) i + 1]? = _ from hck]
    have hs1 : dst1RegAt (lwPc (pk per half) ⟨i.val / 8, by omega⟩) = s1 := by
      unfold dst1RegAt
      rw [show kernel.code[lwPc (pk per half) ⟨i.val / 8, by omega⟩]? = _ from s01_code hl]
      simp [hm]
    have hnotlt : ¬ (i.val < 2) := by omega
    simp only [hnotlt, ↓reduceIte, pkFin] at hge
    split at hge
    · rename_i rP rX0 rX1 rS rP' rO hpack hadd
      refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
      have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
      have hr1 : t.regs s1 = some (w32 v.l1) := by rw [← hs1]; exact hat.2.2.2.2.2.2.2.1
      have hlane : readBits L g t 32 (.imm lane1) = .ok (BitVec.ofNat 64 (i.val % 8)) := by
        have hl1' : lane1 = ((i.val % 8 : Nat) : Int) := by omega
        rw [hl1']
        have h8 : i.val % 8 = 0 ∨ i.val % 8 = 1 ∨ i.val % 8 = 2 ∨ i.val % 8 = 3 ∨
            i.val % 8 = 4 ∨ i.val % 8 = 5 ∨ i.val % 8 = 6 ∨ i.val % 8 = 7 := by omega
        rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] <;>
          pcc_close [readBits, truncBits, pure, Except.pure]
      have ha : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
        simp [readValue, readReg, hr1, pure, Except.pure]
      have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
        pcc_close [readBits, truncBits, pure, Except.pure]
      obtain ⟨recv, ok, he, hu⟩ :=
        site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
          (readBits_imm (n := 6175) (by decide)) hf
      obtain rfl := Option.some.inj hu
      cases recv with
      | bits bw x1 =>
        by_cases hbw : bw = 32
        · subst hbw
          let t0 := PTX.next (setReg t d1 (w32 x1))
          let pair := v.x0 ||| x1 <<< 32
          let off := if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
            else wideU2 (andi (shl (tidW L g) 3) 56)
          let t1 := PTX.next (setReg t0 rP (w64 pair))
          let t2 := PTX.next (setReg t1 rS (w64 (add64 pair off)))
          let insP : Instr := ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩
          let insA : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some rS],
            [.reg rP', .reg rO]⟩⟩
          by_cases hhalf : half = true
          · -- V packet: 2 instructions (pack, add)
            subst hhalf
            have hmod : pk per true % 2 = 1 := by cases per <;> rfl
            simp only [hmod, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
              Bool.not_eq_true', List.all_cons, List.all_nil, Bool.and_true, hd1] at hge
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt4⟩, hd1X0⟩, hrPO⟩,
              ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc4⟩ := hge
            have hlt' : xlPc (pk per true) i + 4 < 1907 := of_decide_eq_true hlt4
            have htbl : checkCodeTable kernel
                [(xlPc (pk per true) i + 2, insP), (xlPc (pk per true) i + 3, insA)] :=
              checkCodeTable_cons (s01_code hpack)
                (checkCodeTable_cons (s01_code hadd) checkCodeTable_nil)
            have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
              rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
              exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
            have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
              rw [hrX1, next_regs, setReg_regs_eq]
            have ht1_p : t1.regs rP' = some (w64 pair) := by
              rw [hrP', next_regs, setReg_regs_eq]
            have ht1_o : t1.regs rO = some (w64 off) := by
              rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
              exact hat.2.2.2.2.2.2.2.2.1 (.inl (by omega))
            have hexec : execPath Assumptions.all L g
                [(xlPc (pk per true) i + 2, insP), (xlPc (pk per true) i + 3, insA)] t0 =
                some t2 :=
              execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
                rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc])
                  hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o))
            have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → t2.regs r = t.regs r := by
              intro r h1 h2 h3
              simp only [t2, t1, t0, next_regs, setReg_regs_ne h3, setReg_regs_ne h2,
                setReg_regs_ne h1]
            have hne_fix : ∀ r ∈ packetFixedRegs, t2.regs r = t.regs r := fun r hr =>
              hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
            have hne_sz : ∀ j : Fin 16, j.val < 16 →
                t2.regs (cpAsyncSzAt (cpPc (pk per true - 1) j)) =
                t.regs (cpAsyncSzAt (cpPc (pk per true - 1) j)) := by
              intro j _
              have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
              have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
              have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
              simp only [bne_iff_ne] at h1 h2 h3
              exact hwr _ h1.symm h2.symm h3.symm
            refine PostS.lands (d' := D.mk' (.cp per true i 0) { v with x1 := x1 })
              (by simp [code, succ, he, word32]) htbl ⟨t2, hexec, ?_, .inl rfl⟩
            refine ⟨by simp only [t2, t1, t0, PTX.next, setReg, hat.1, Site.pc]; omega,
              hat.2.1, by simp [t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
              by simp [t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
              startRegs_frame hat.2.2.2.2.1
                (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
              packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
            obtain ⟨r1, r2, r3, r4, r5, -, -, -, -⟩ := hat.2.2.2.2.2.2
            refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                hfr_rS.1.1.1.1.1.2.symm).trans r1,
              (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                hfr_rS.1.1.1.1.2.symm).trans r2,
              fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                hfr_rS.1.1.1.2.symm).trans (r3 (.inl (by omega))),
              fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                hfr_rS.1.1.2.symm).trans (r4 (.inl (by omega))),
              fun _ => (hwr _ hfr_d1.1.2.symm hfr_rP.1.2.symm
                hfr_rS.1.2.symm).trans (r5 (.inl (by omega))),
              fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega,
              fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
              fun _ => by rw [← hrS]; exact setReg_regs_eq⟩
          · -- K packet: 3 instructions (pack, add, selp)
            have hhf : half = false := Bool.eq_false_iff.mpr hhalf
            subst hhf
            have hmod : ¬ (pk per false % 2 = 1) := by cases per <;> simp [pk]
            simp only [hmod, ↓reduceIte] at hge
            split at hge
            · rename_i rZ rPr hselp
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                List.all_cons, List.all_nil, Bool.and_true, hd1] at hge
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt4⟩, hd1X0⟩, hrPO⟩,
                ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc5⟩, hlt5⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩,
                hrZS⟩, hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hdst1Z⟩, hszZ⟩ := hge
              have hlt5' : xlPc (pk per false) i + 5 < 1907 := of_decide_eq_true hlt5
              let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                [.imm 16, .imm 0, .reg rPr]⟩⟩
              have htbl : checkCodeTable kernel
                  [(xlPc (pk per false) i + 2, insP), (xlPc (pk per false) i + 3, insA),
                   (xlPc (pk per false) i + 4, insZ)] :=
                checkCodeTable_cons (s01_code hpack)
                  (checkCodeTable_cons (s01_code hadd)
                    (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil))
              have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
              have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                rw [hrX1, next_regs, setReg_regs_eq]
              have ht1_p : t1.regs rP' = some (w64 pair) := by
                rw [hrP', next_regs, setReg_regs_eq]
              have ht1_o : t1.regs rO = some (w64 off) := by
                rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                  setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                exact hat.2.2.2.2.2.2.2.2.1 (.inl (by omega))
              let len := if per = .prime then lenPrime L g v else v.len
              have ht2_pr : t2.regs rPr = some (.pred (scmpi .gt .s len (8 * i.val))) := by
                rw [next_regs, setReg_regs_ne hrSPr.symm, next_regs, setReg_regs_ne hrPPr.symm,
                  next_regs, setReg_regs_ne hd1Pr.symm, hrPr]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
              let t3 := PTX.next (setReg t2 rZ (w32 (sel (scmpi .gt .s len (8 * i.val))
                (i32 16) (i32 0))))
              have hexec : execPath Assumptions.all L g
                  [(xlPc (pk per false) i + 2, insP), (xlPc (pk per false) i + 3, insA),
                   (xlPc (pk per false) i + 4, insZ)] t0 = some t3 :=
                execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
                  rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                  (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc])
                    hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                    (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc])
                      hat.2.1 rfl rfl (by omega) (execLocal_selp_b32 ht2_pr)))
              have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rZ → t3.regs r = t.regs r := by
                intro r h1 h2 h3 h4
                simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                  setReg_regs_ne h2, setReg_regs_ne h1]
              have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
              have hsz_prev : SzReady (pk per false) len i.val t3 := by
                refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                intro j hj
                have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                have h4 := List.all_eq_true.mp hszZ j (List.mem_finRange _)
                simp only [hj, ↓reduceIte, bne_iff_ne] at h1 h2 h3 h4
                exact hwr _ h1.symm h2.symm h3.symm h4.symm
              have hsz_ext : SzReady (pk per false) len (i.val + 1) t3 :=
                szReady_extend hsz_prev (fun _ _ => rfl) (by rw [← hrZ]; exact setReg_regs_eq)
              have hpk_next : PacketRegs p L g w { v with x1 := x1 } per false (i.val + 1) t3 := by
                have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                  simp only [Bool.false_eq_true, ↓reduceIte] at hj
                  have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                  have h4 := List.all_eq_true.mp hszZ j (List.mem_finRange _)
                  simp only [hj, ↓reduceIte, bne_iff_ne] at h1 h2 h3 h4
                  exact hwr _ h1.symm h2.symm h3.symm h4.symm)
                exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
              refine PostS.lands (d' := D.mk' (.cp per false i 0) { v with x1 := x1 })
                (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
              refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc]; omega,
                hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                startRegs_frame hat.2.2.2.2.1
                  (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                hpk_next, ?_⟩
              obtain ⟨r1, r2, r3, r4, r5, -, -, -, -⟩ := hat.2.2.2.2.2.2
              refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.1.2.symm hlw0Z.symm).trans r1,
                (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.2.symm hlw1Z.symm).trans r2,
                fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                  hfr_rS.1.1.1.2.symm hoffZ.symm).trans (r3 (.inl (by omega))),
                fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                  hfr_rS.1.1.2.symm hdst0Z.symm).trans (r4 (.inl (by omega))),
                fun _ => (hwr _ hfr_d1.1.2.symm hfr_rP.1.2.symm
                  hfr_rS.1.2.symm hdst1Z.symm).trans (r5 (.inl (by omega))),
                fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega,
                fun _ hlt2 => by omega, fun h1 => by omega,
                fun _ => by
                  rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs, setReg_regs_eq]⟩
            · contradiction
        · exact PostS.stop (by simp [code, succ, he, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, word32])
    · contradiction
  · contradiction

private theorem execLocal_add_s32 {L : Launch} {g d a b : Nat} {t : TState} {xa xb : BitVec 64}
    (ha : t.regs a = some (w32 xa)) (hb : t.regs b = some (w32 xb)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w32 (add32 xa xb)))) := by
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hva : readValue L g t 32 (.reg a) = .ok (w32 xa) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hvb : readValue L g t 32 (.reg b) = .ok (w32 xb) := by
    simp [readValue, readReg, hb, pure, Except.pure]
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  have hbb : readBits L g t 32 (.reg b) = .ok (truncBits 32 xb) := readBits_of_reg hb
  simp only [execLocal, hrule, execInt, DType.width, hva, hvb, hba, hbb, bind, Except.bind,
    pure, Except.pure, add32, r32, w32, setReg, PTX.next]

private theorem execLocal_shl_b32 {L : Launch} {g d a : Nat} {n : Nat} {t : TState} {xa : BitVec 64}
    (_hn : n < 32) (ha : t.regs a = some (w32 xa)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm (n : Int)]⟩) =
      .ok (PTX.next (setReg t d (w32 (shl xa n)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm (n : Int)]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  have hbn : readBits L g t 32 (.imm (n : Int)) = .ok (i32 (n : Int)) := by
    simp [readBits, pure, Except.pure, i32]
  simp only [execLocal, hrule, execInt, DType.width, hba, hbn, bind, Except.bind,
    pure, Except.pure, shl, r32, w32, setReg, PTX.next]
  rfl

private theorem execLocal_mul_wide_u32_2 {L : Launch} {g d a : Nat} {t : TState} {xa : BitVec 64}
    (ha : t.regs a = some (w32 xa)) :
    execLocal L g t (.int ⟨.mul .wide, .int .u 32, false, [some d], [.reg a, .imm 2]⟩) =
      .ok (PTX.next (setReg t d (w64 (wideU2 xa)))) := by
  have hrule : (Op.int ⟨.mul .wide, .int .u 32, false, [some d], [.reg a, .imm 2]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  have hb2 : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [execLocal, hrule, execInt, DType.width, DType.kind?, hba, hb2, bind, Except.bind,
    pure, Except.pure, wideU2, mulWide, w64, setReg, PTX.next]
  rfl

private theorem execLocal_cvt_u64_u32 {L : Launch} {g d a : Nat} {t : TState} {xa : BitVec 64}
    (ha : t.regs a = some (w32 xa)) :
    execLocal L g t (.cvt ⟨.int .u 64, .int .u 32, none, false, false, false, false, false,
      false, false, d, .same, [.reg a]⟩) =
      .ok (PTX.next (setReg t d (w64 (zext xa)))) := by
  have hrule : (Op.cvt ⟨.int .u 64, .int .u 32, none, false, false, false, false, false,
      false, false, d, .same, [.reg a]⟩).rule = some .threadCvt := rfl
  have hva : readValue L g t 32 (.reg a) = .ok (w32 xa) := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hba : readBits L g t 32 (.reg a) = .ok (truncBits 32 xa) := readBits_of_reg ha
  simp only [execLocal, hrule, execCvt, hva, hba, bind, Except.bind, pure, Except.pure,
    zext, r32, w64, setReg, PTX.next]

private theorem execLocal_and_b64_imm {L : Launch} {g d a : Nat} {n : Int} {t : TState}
    {xa : BitVec 64} (ha : t.regs a = some (w64 xa)) :
    execLocal L g t (.int ⟨.and, .int .b 64, false, [some d], [.reg a, .imm n]⟩) =
      .ok (PTX.next (setReg t d (w64 (and64 xa n)))) := by
  have hrule : (Op.int ⟨.and, .int .b 64, false, [some d], [.reg a, .imm n]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbn : readBits L g t 64 (.imm n) = .ok (truncBits 64 (BitVec.ofInt 64 n)) := by
    simp [readBits, pure, Except.pure]
  simp only [execLocal, hrule, execInt, DType.width, hba, hbn, bind, Except.bind,
    pure, Except.pure, and64, r64, w64, setReg, PTX.next]
  rfl

private def xhRow1Ok (pkf : Fin 6) : Bool :=
  let k := pkf.val
  let xpc := xlPc k 1
  let d1 := dstRegAt (xpc + 1)
  let rOff := srcRegAt (xpc + 3) 1
  let szK := if k % 2 = 1 then k - 1 else k
  match s01Instr (xpc + 2), s01Instr (xpc + 3) with
  | some ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩,
    some ⟨none, .int ⟨.add, .int .s 64, false, [some rS], [.reg rP', .reg rO]⟩⟩ =>
    let baseOk :=
      (rX0 == dstRegAt xpc) && (rX1 == d1) && (rP' == rP) && (rO == rOff) &&
      (rS == cpAsyncSrcAt (cpPc k 1)) && (xpc + 6 < 1907) &&
      (d1 != rX0) && (rP != rO) &&
      ([d1, rP, rS].all (fun r =>
        (!packetFixedRegs.contains r) &&
        (r != dstRegAt (lwPc k 0)) && (r != dst1RegAt (lwPc k 0)) &&
        (r != rOff) && (r != cpAsyncDstAt (cpPc k 0)) &&
        (r != cpAsyncDstAt (cpPc k 1)) &&
        ((List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc szK j)))))
    if k < 2 then
      if k = 1 then baseOk && (xpc + 4 == cpPc k 1)
      else match s01Instr (xpc + 4) with
        | some ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
            [.imm 16, .imm 0, .reg rPr]⟩⟩ =>
          baseOk && (xpc + 5 == cpPc k 1) &&
          (rPr == srcRegAt (cpPc k 1 - 1) 2) && (rZ == cpAsyncSzAt (cpPc k 1)) &&
          (d1 != rPr) && (rP != rPr) && (rS != rPr) && (rZ != rS) &&
          (!packetFixedRegs.contains rZ) && (rZ != dstRegAt (lwPc k 0)) &&
          (rZ != dst1RegAt (lwPc k 0)) && (rZ != rOff) &&
          (rZ != cpAsyncDstAt (cpPc k 0)) && (rZ != cpAsyncDstAt (cpPc k 1)) &&
          (rZ != cpAsyncSzAt (cpPc k 0))
        | _ => false
    else
      let swzOdd := match k with
        | 2 => dstRegAt 991 | 3 => dstRegAt 1233 | _ => dstRegAt 1459
      let rRoff := srcRegAt (xpc + 4) 1
      match s01Instr (xpc + 4) with
      | some ⟨none, .int ⟨.add, .int .s 32, false, [some rD1], [.reg rSw, .reg rRo]⟩⟩ =>
        let d1Ok := baseOk && (rSw == swzOdd) && (rRo == rRoff) &&
          (rD1 == cpAsyncDstAt (cpPc k 1)) &&
          (d1 != rRoff) && (rP != rRoff) && (rS != rRoff) &&
          (rD1 != rS) && (!packetFixedRegs.contains rD1) &&
          (rD1 != dstRegAt (lwPc k 0)) && (rD1 != dst1RegAt (lwPc k 0)) &&
          (rD1 != rOff) && (rD1 != cpAsyncDstAt (cpPc k 0)) &&
          ((List.finRange 16).all (fun j => rD1 != cpAsyncSzAt (cpPc szK j)))
        if k % 2 = 1 then d1Ok && (xpc + 5 == cpPc k 1)
        else match s01Instr (xpc + 5) with
          | some ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
              [.imm 16, .imm 0, .reg rPr]⟩⟩ =>
            d1Ok && (xpc + 6 == cpPc k 1) &&
            (rPr == srcRegAt (cpPc k 1 - 1) 2) && (rZ == cpAsyncSzAt (cpPc k 1)) &&
            (d1 != rPr) && (rP != rPr) && (rS != rPr) && (rD1 != rPr) &&
            (rZ != rS) && (rZ != rD1) &&
            (!packetFixedRegs.contains rZ) && (rZ != dstRegAt (lwPc k 0)) &&
            (rZ != dst1RegAt (lwPc k 0)) && (rZ != rOff) &&
            (rZ != cpAsyncDstAt (cpPc k 0)) && (rZ != cpAsyncSzAt (cpPc k 0))
          | _ => false
      | _ => false
  | _, _ => false

private theorem xh_row1_chk : (List.finRange 6).all xhRow1Ok = true := by decide +kernel

private theorem stepAt_xh_row1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half 1, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) 1
  have hr1 := List.all_eq_true.mp xh_row1_chk (pkFin per half) (List.mem_finRange _)
  unfold xhRow1Ok at hr1
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ _ _ _ d1 s1 lane1 hl _ hx1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, -⟩, hl1⟩ := hok
    have hck : kernel.code[(Site.xh per half 1).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d1], [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx1
    have hd1 : dstRegAt (xlPc (pk per half) 1 + 1) = d1 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) 1 + 1]? = _ from hck]
    have hs1 : dst1RegAt (lwPc (pk per half) 0) = s1 := by
      unfold dst1RegAt
      rw [show kernel.code[lwPc (pk per half) 0]? = _ from s01_code hl]
      simp [hm]
    simp only [pkFin] at hr1
    rw [hd1] at hr1
    split at hr1
    · rename_i rP rX0 rX1 rS rP' rO hpack hadd
      refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
      have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
      have hreg_s1 : t.regs s1 = some (w32 v.l1) := by rw [← hs1]; exact hat.2.2.2.2.2.2.2.1
      have hlane : readBits L g t 32 (.imm lane1) = .ok (BitVec.ofNat 64 1) := by
        have hl1' : lane1 = 1 := by omega
        rw [hl1']; pcc_close [readBits, truncBits, pure, Except.pure]
      have ha : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
        simp [readValue, readReg, hreg_s1, pure, Except.pure]
      have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
        pcc_close [readBits, truncBits, pure, Except.pure]
      obtain ⟨recv, ok, he, hu⟩ :=
        site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
          (readBits_imm (n := 6175) (by decide)) hf
      obtain rfl := Option.some.inj hu
      cases recv with
      | bits bw x1 =>
        by_cases hbw : bw = 32
        · subst hbw
          let t0 := PTX.next (setReg t d1 (w32 x1))
          let pair := v.x0 ||| x1 <<< 32
          let off := if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
            else wideU2 (andi (shl (tidW L g) 3) 56)
          let t1 := PTX.next (setReg t0 rP (w64 pair))
          let t2 := PTX.next (setReg t1 rS (w64 (add64 pair off)))
          let insP : Instr := ⟨none, .move ⟨.pack, .int .b 64, [some rP], [.reg rX0, .reg rX1]⟩⟩
          let insA : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some rS],
            [.reg rP', .reg rO]⟩⟩
          cases per
          · -- prime (k = 0 or 1)
            cases half
            · -- prime, false (k = 0): pack, add, selp
              simp only [pk, show (0 : Nat) < 2 by decide, ↓reduceIte,
                show ¬ ((0 : Nat) = 1) by decide] at hr1
              split at hr1
              · rename_i rZ rPr hselp
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                  List.all_cons, List.all_nil, Bool.and_true] at hr1
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩, hd1X0⟩, hrPO⟩,
                  ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc5⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩, hrZS⟩,
                  hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hdst1Z⟩, hsz0Z⟩ := hr1
                have hlt6' : xlPc 0 1 + 6 < 1907 := of_decide_eq_true hlt6
                let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                  [.imm 16, .imm 0, .reg rPr]⟩⟩
                have htbl : checkCodeTable kernel
                    [(xlPc 0 1 + 2, insP), (xlPc 0 1 + 3, insA), (xlPc 0 1 + 4, insZ)] :=
                  checkCodeTable_cons (s01_code hpack)
                    (checkCodeTable_cons (s01_code hadd)
                      (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil))
                have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                  rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                  rw [hrX1, next_regs, setReg_regs_eq]
                have ht1_p : t1.regs rP' = some (w64 pair) := by
                  rw [hrP', next_regs, setReg_regs_eq]
                have ht1_o : t1.regs rO = some (w64 off) := by
                  rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                    setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                  exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                have ht2_pr : t2.regs rPr = some (.pred (scmpi .gt .s (lenPrime L g v) 8)) := by
                  rw [next_regs, setReg_regs_ne hrSPr.symm, next_regs, setReg_regs_ne hrPPr.symm,
                    next_regs, setReg_regs_ne hd1Pr.symm, hrPr]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
                let t3 := PTX.next (setReg t2 rZ (w32 (sel (scmpi .gt .s (lenPrime L g v) 8)
                  (i32 16) (i32 0))))
                have hexec : execPath Assumptions.all L g
                    [(xlPc 0 1 + 2, insP), (xlPc 0 1 + 3, insA), (xlPc 0 1 + 4, insZ)] t0 =
                    some t3 :=
                  execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                    (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                        pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                      (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_selp_b32 ht2_pr)))
                have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rZ → t3.regs r = t.regs r := by
                  intro r h1 h2 h3 h4
                  simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                    setReg_regs_ne h2, setReg_regs_ne h1]
                have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                  hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
                have hsz_prev : SzReady 0 (lenPrime L g v) 1 t3 := by
                  refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                  intro j hj
                  have hj0 : j = 0 := Fin.ext (by omega)
                  subst hj0
                  have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                  simp only [bne_iff_ne] at h1 h2 h3
                  exact hwr _ h1.symm h2.symm h3.symm hsz0Z.symm
                have hsz_ext : SzReady 0 (lenPrime L g v) 2 t3 :=
                  szReady_extend (i := 1) hsz_prev (fun _ _ => rfl)
                    (by rw [← hrZ]; exact setReg_regs_eq)
                have hpk_next : PacketRegs p L g w { v with x1 := x1 } .prime false 2 t3 := by
                  have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                    simp only [Bool.false_eq_true, ↓reduceIte] at hj
                    have hj0 : j = 0 := Fin.ext (by omega)
                    subst hj0
                    have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                    have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                    have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                    simp only [bne_iff_ne] at h1 h2 h3
                    exact hwr _ h1.symm h2.symm h3.symm hsz0Z.symm)
                  exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
                refine PostS.lands (d' := D.mk' (.cp .prime false 1 0) { v with x1 := x1 })
                  (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                  hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                  by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  hpk_next, ?_⟩
                obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                have hdst1_su : t3.regs (cpAsyncDstAt (cpPc 0 1)) =
                    some (w32 (swz (addi (rowBase L g) 69632))) := by
                  have h := hpk_next.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have heq : cpAsyncDstAt (cpPc 0 1) = dstRegAt 370 := by decide +kernel
                  rw [heq]; exact h
                refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.1.2.symm hlw0Z.symm).trans r1,
                  (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.2.symm hlw1Z.symm).trans r2,
                  fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                    hfr_rS.1.1.1.2.symm hoffZ.symm).trans (r3 (.inl (by decide))),
                  fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                    hfr_rS.1.1.2.symm hdst0Z.symm).trans (r4 (.inl (by decide))),
                  fun _ => hdst1_su, fun hnp _ => (hnp rfl).elim,
                  fun _ hlt2 => by omega, fun h1 => by omega,
                  fun _ => by
                    simp only [pk]; rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs,
                        setReg_regs_eq]⟩
              · contradiction
            · -- prime, true (k = 1): pack, add
              simp only [pk, show (1 : Nat) < 2 by decide, ↓reduceIte, Bool.and_eq_true,
                beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.all_cons, List.all_nil,
                Bool.and_true] at hr1
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩, hd1X0⟩, hrPO⟩,
                ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hpc4⟩ := hr1
              have hlt6' : xlPc 1 1 + 6 < 1907 := of_decide_eq_true hlt6
              have htbl : checkCodeTable kernel
                  [(xlPc 1 1 + 2, insP), (xlPc 1 1 + 3, insA)] :=
                checkCodeTable_cons (s01_code hpack)
                  (checkCodeTable_cons (s01_code hadd) checkCodeTable_nil)
              have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
              have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                rw [hrX1, next_regs, setReg_regs_eq]
              have ht1_p : t1.regs rP' = some (w64 pair) := by
                rw [hrP', next_regs, setReg_regs_eq]
              have ht1_o : t1.regs rO = some (w64 off) := by
                rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                  setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
              have hexec : execPath Assumptions.all L g
                  [(xlPc 1 1 + 2, insP), (xlPc 1 1 + 3, insA)] t0 = some t2 :=
                execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                  rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                  (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o))
              have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → t2.regs r = t.regs r := by
                intro r h1 h2 h3
                simp only [t2, t1, t0, next_regs, setReg_regs_ne h3, setReg_regs_ne h2,
                  setReg_regs_ne h1]
              have hne_fix : ∀ r ∈ packetFixedRegs, t2.regs r = t.regs r := fun r hr =>
                hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                  (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
              have hne_sz : ∀ j : Fin 16, j.val < 16 →
                  t2.regs (cpAsyncSzAt (cpPc 0 j)) = t.regs (cpAsyncSzAt (cpPc 0 j)) := by
                intro j _
                have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                simp only [bne_iff_ne] at h1 h2 h3
                exact hwr _ h1.symm h2.symm h3.symm
              have hpk_next := packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz
              refine PostS.lands (d' := D.mk' (.cp .prime true 1 0) { v with x1 := x1 })
                (by simp [code, succ, he, word32]) htbl ⟨t2, hexec, ?_, .inl rfl⟩
              refine ⟨by simp only [t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                hat.2.1, by simp [t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                by simp [t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                startRegs_frame hat.2.2.2.2.1
                  (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                hpk_next, ?_⟩
              obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
              have hdst1_su : t2.regs (cpAsyncDstAt (cpPc 1 1)) =
                  some (w32 (swz (addi (rowBase L g) 69632))) := by
                have h := hpk_next.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have heq : cpAsyncDstAt (cpPc 1 1) = dstRegAt 370 := by decide +kernel
                rw [heq]; exact h
              refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.1.2.symm).trans r1,
                (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                  hfr_rS.1.1.1.1.2.symm).trans r2,
                fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                  hfr_rS.1.1.1.2.symm).trans (r3 (.inl (by decide))),
                fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                  hfr_rS.1.1.2.symm).trans (r4 (.inl (by decide))),
                fun _ => hdst1_su, fun hnp _ => (hnp rfl).elim,
                fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
                fun _ => by simp only [pk]; rw [← hrS, next_regs, setReg_regs_eq]; simp [pair, off]⟩
          · -- warm or steady (k = 2, 3, 4, 5): pack, add.s64, add.s32, [selp]
            have hge2k : ¬ (pk .warm half < 2) := by cases half <;> decide
            simp only [hge2k, ↓reduceIte] at hr1
            split at hr1
            · rename_i rD1 rSw rRo hadd32
              let s := if half then nslot v.slot else v.slot
              let rOffVal := shl s 15
              let swzOddVal := if half then
                swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 69632)
                else swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)
              let b1 := add32 swzOddVal rOffVal
              let insD1 : Instr := ⟨none, .int ⟨.add, .int .s 32, false, [some rD1],
                [.reg rSw, .reg rRo]⟩⟩
              let t3 := PTX.next (setReg t2 rD1 (w32 b1))
              cases half
              · -- warm, false (k = 2): pack, add.s64, add.s32, selp
                simp only [pk, show ¬ ((2 : Nat) % 2 = 1) by decide, ↓reduceIte] at hr1
                split at hr1
                · rename_i rZ rPr hselp
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                    List.all_cons, List.all_nil, Bool.and_true] at hr1
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                    hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                    hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                    hszD1⟩, hpc6⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩, hrD1Pr⟩, hrZS⟩, hrZD1⟩,
                    hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hsz0Z⟩ := hr1
                  have hlt6' : xlPc 2 1 + 6 < 1907 := of_decide_eq_true hlt6
                  let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                    [.imm 16, .imm 0, .reg rPr]⟩⟩
                  have htbl : checkCodeTable kernel
                      [(xlPc 2 1 + 2, insP), (xlPc 2 1 + 3, insA),
                       (xlPc 2 1 + 4, insD1), (xlPc 2 1 + 5, insZ)] :=
                    checkCodeTable_cons (s01_code hpack)
                      (checkCodeTable_cons (s01_code hadd)
                        (checkCodeTable_cons (s01_code hadd32)
                          (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil)))
                  have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                    rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                  have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                    rw [hrX1, next_regs, setReg_regs_eq]
                  have ht1_p : t1.regs rP' = some (w64 pair) := by
                    rw [hrP', next_regs, setReg_regs_eq]
                  have ht1_o : t1.regs rO = some (w64 off) := by
                    rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                      setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                    exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                  have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                    have hmem : dstRegAt 991 ∈ packetFixedRegs := by simp [packetFixedRegs]
                    rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                    exact hat.2.2.2.2.2.1.2.2.2.2.1
                  have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                    rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                      setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                  have ht3_pr : t3.regs rPr = some (.pred (scmpi .gt .s v.len 8)) := by
                    rw [next_regs, setReg_regs_ne hrD1Pr.symm, next_regs, setReg_regs_ne hrSPr.symm,
                      next_regs, setReg_regs_ne hrPPr.symm, next_regs, setReg_regs_ne hd1Pr.symm,
                      hrPr]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
                  let t4 := PTX.next (setReg t3 rZ (w32 (sel (scmpi .gt .s v.len 8)
                    (i32 16) (i32 0))))
                  have hexec : execPath Assumptions.all L g
                      [(xlPc 2 1 + 2, insP), (xlPc 2 1 + 3, insA),
                       (xlPc 2 1 + 4, insD1), (xlPc 2 1 + 5, insZ)] t0 = some t4 :=
                    execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                      (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                        (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                            pk]) hat.2.1
                          rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)
                          (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk])
                            hat.2.1 rfl rfl (by omega) (execLocal_selp_b32 ht3_pr))))
                  have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → r ≠ rZ →
                      t4.regs r = t.regs r := by
                    intro r h1 h2 h3 h4 h5
                    simp only [t4, t3, t2, t1, t0, next_regs, setReg_regs_ne h5, setReg_regs_ne h4,
                      setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1]
                  have hne_fix : ∀ r ∈ packetFixedRegs, t4.regs r = t.regs r := fun r hr =>
                    hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
                  have hsz_prev : SzReady 2 v.len 1 t4 := by
                    refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                    intro j hj
                    have hj0 : j = 0 := Fin.ext (by omega)
                    subst hj0
                    have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                    have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                    have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                    have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                    simp only [bne_iff_ne] at h1 h2 h3 h4
                    exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm
                  have hsz_ext : SzReady 2 v.len 2 t4 :=
                    szReady_extend (i := 1) hsz_prev (fun _ _ => rfl)
                      (by rw [← hrZ]; exact setReg_regs_eq)
                  have hpk_next : PacketRegs p L g w { v with x1 := x1 } .warm false 2 t4 := by
                    have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                      simp only [Bool.false_eq_true, ↓reduceIte] at hj
                      have hj0 : j = 0 := Fin.ext (by omega)
                      subst hj0
                      have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                      have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                      have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                      have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                      simp only [bne_iff_ne] at h1 h2 h3 h4
                      exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm)
                    exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
                  refine PostS.lands (d' := D.mk' (.cp .warm false 1 0) { v with x1 := x1 })
                    (by simp [code, succ, he, word32]) htbl ⟨t4, hexec, ?_, .inl rfl⟩
                  refine ⟨by
                      simp only [t4, t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                    hat.2.1, by simp [t4, t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                    by simp [t4, t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                    startRegs_frame hat.2.2.2.2.1
                      (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                    hpk_next, ?_⟩
                  obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                  refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm hlw0Z.symm).trans r1,
                    (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.2.symm hlw1D1.symm hlw1Z.symm).trans r2,
                    fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                      hfr_rS.1.1.1.2.symm hoffD1.symm hoffZ.symm).trans (r3 (.inl (by decide))),
                    fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                      hfr_rS.1.1.2.symm hdst0D1.symm hdst0Z.symm).trans (r4 (.inl (by decide))),
                    fun _ => by
                      simp only [pk]
                      rw [← hrD1, next_regs, setReg_regs_ne hrZD1.symm, next_regs, setReg_regs_eq]
                      simp [b1, swzOddVal, rOffVal, s],
                    fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                    fun _ hlt2 => by omega, fun h1 => by omega,
                    fun _ => by
                      simp only [pk]
                      rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs,
                        setReg_regs_ne hrD1S.symm, next_regs, setReg_regs_eq]
                      simp [pair, off]⟩
                · contradiction
              · -- warm, true (k = 3): pack, add.s64, add.s32
                simp only [pk, show (3 : Nat) % 2 = 1 by decide, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.all_cons, List.all_nil,
                  Bool.and_true] at hr1
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                  hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                  hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                  hszD1⟩, hpc5⟩ := hr1
                have hlt6' : xlPc 3 1 + 6 < 1907 := of_decide_eq_true hlt6
                have htbl : checkCodeTable kernel
                    [(xlPc 3 1 + 2, insP), (xlPc 3 1 + 3, insA), (xlPc 3 1 + 4, insD1)] :=
                  checkCodeTable_cons (s01_code hpack)
                    (checkCodeTable_cons (s01_code hadd)
                      (checkCodeTable_cons (s01_code hadd32) checkCodeTable_nil))
                have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                  rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                  rw [hrX1, next_regs, setReg_regs_eq]
                have ht1_p : t1.regs rP' = some (w64 pair) := by
                  rw [hrP', next_regs, setReg_regs_eq]
                have ht1_o : t1.regs rO = some (w64 off) := by
                  rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                    setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                  exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                  have hmem : dstRegAt 1233 ∈ packetFixedRegs := by simp [packetFixedRegs]
                  rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                  exact hat.2.2.2.2.2.1.2.2.2.2.2.2.1
                have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                  rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                    setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                have hexec : execPath Assumptions.all L g
                    [(xlPc 3 1 + 2, insP), (xlPc 3 1 + 3, insA), (xlPc 3 1 + 4, insD1)] t0 =
                    some t3 :=
                  execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                    (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                        pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                      (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)))
                have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → t3.regs r = t.regs r := by
                  intro r h1 h2 h3 h4
                  simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                    setReg_regs_ne h2, setReg_regs_ne h1]
                have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                  hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                have hne_sz : ∀ j : Fin 16, j.val < 16 →
                    t3.regs (cpAsyncSzAt (cpPc 2 j)) = t.regs (cpAsyncSzAt (cpPc 2 j)) := by
                  intro j _
                  have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                  have h4 := List.all_eq_true.mp hszD1 j (List.mem_finRange _)
                  simp only [bne_iff_ne] at h1 h2 h3 h4
                  exact hwr _ h1.symm h2.symm h3.symm h4.symm
                refine PostS.lands (d' := D.mk' (.cp .warm true 1 0) { v with x1 := x1 })
                  (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                  hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                  by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
                obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm).trans r1,
                  (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.2.symm hlw1D1.symm).trans r2,
                  fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                    hfr_rS.1.1.1.2.symm hoffD1.symm).trans (r3 (.inl (by decide))),
                  fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                    hfr_rS.1.1.2.symm hdst0D1.symm).trans (r4 (.inl (by decide))),
                  fun _ => by simp only [pk]; rw [← hrD1, next_regs, setReg_regs_eq]; simp [b1,
                      swzOddVal, rOffVal, s],
                  fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                  fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
                  fun _ => by
                    simp only [pk]; rw [← hrS, next_regs, setReg_regs_ne hrD1S.symm, next_regs,
                        setReg_regs_eq]; simp [pair, off]⟩
            · contradiction
          · -- steady (k = 4, 5): pack, add.s64, add.s32, [selp]
            have hge2k : ¬ (pk .steady half < 2) := by cases half <;> decide
            simp only [hge2k, ↓reduceIte] at hr1
            split at hr1
            · rename_i rD1 rSw rRo hadd32
              let s := if half then nslot v.slot else v.slot
              let rOffVal := shl s 15
              let swzOddVal := swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)
              let b1 := add32 swzOddVal rOffVal
              let insD1 : Instr := ⟨none, .int ⟨.add, .int .s 32, false, [some rD1],
                [.reg rSw, .reg rRo]⟩⟩
              let t3 := PTX.next (setReg t2 rD1 (w32 b1))
              cases half
              · -- steady, false (k = 4): pack, add.s64, add.s32, selp
                simp only [pk, show ¬ ((4 : Nat) % 2 = 1) by decide, ↓reduceIte] at hr1
                split at hr1
                · rename_i rZ rPr hselp
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
                    List.all_cons, List.all_nil, Bool.and_true] at hr1
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                    hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                    hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                    hszD1⟩, hpc6⟩, hrPr⟩, hrZ⟩, hd1Pr⟩, hrPPr⟩, hrSPr⟩, hrD1Pr⟩, hrZS⟩, hrZD1⟩,
                    hfixZ⟩, hlw0Z⟩, hlw1Z⟩, hoffZ⟩, hdst0Z⟩, hsz0Z⟩ := hr1
                  have hlt6' : xlPc 4 1 + 6 < 1907 := of_decide_eq_true hlt6
                  let insZ : Instr := ⟨none, .int ⟨.selp, .int .b 32, false, [some rZ],
                    [.imm 16, .imm 0, .reg rPr]⟩⟩
                  have htbl : checkCodeTable kernel
                      [(xlPc 4 1 + 2, insP), (xlPc 4 1 + 3, insA),
                       (xlPc 4 1 + 4, insD1), (xlPc 4 1 + 5, insZ)] :=
                    checkCodeTable_cons (s01_code hpack)
                      (checkCodeTable_cons (s01_code hadd)
                        (checkCodeTable_cons (s01_code hadd32)
                          (checkCodeTable_cons (s01_code hselp) checkCodeTable_nil)))
                  have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                    rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                  have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                    rw [hrX1, next_regs, setReg_regs_eq]
                  have ht1_p : t1.regs rP' = some (w64 pair) := by
                    rw [hrP', next_regs, setReg_regs_eq]
                  have ht1_o : t1.regs rO = some (w64 off) := by
                    rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                      setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                    exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                  have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                    have hmem : dstRegAt 1459 ∈ packetFixedRegs := by simp [packetFixedRegs]
                    rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                      setReg_regs_ne (fun h => not_mem_of_contains_false
                        hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                    exact hat.2.2.2.2.2.1.2.2.2.2.2.1
                  have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                    rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                      setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                  have ht3_pr : t3.regs rPr = some (.pred (scmpi .gt .s v.len 8)) := by
                    rw [next_regs, setReg_regs_ne hrD1Pr.symm, next_regs, setReg_regs_ne hrSPr.symm,
                      next_regs, setReg_regs_ne hrPPr.symm, next_regs, setReg_regs_ne hd1Pr.symm,
                      hrPr]
                    exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
                  let t4 := PTX.next (setReg t3 rZ (w32 (sel (scmpi .gt .s v.len 8)
                    (i32 16) (i32 0))))
                  have hexec : execPath Assumptions.all L g
                      [(xlPc 4 1 + 2, insP), (xlPc 4 1 + 3, insA),
                       (xlPc 4 1 + 4, insD1), (xlPc 4 1 + 5, insZ)] t0 = some t4 :=
                    execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                      (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                        (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                            pk]) hat.2.1
                          rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)
                          (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk])
                            hat.2.1 rfl rfl (by omega) (execLocal_selp_b32 ht3_pr))))
                  have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → r ≠ rZ →
                      t4.regs r = t.regs r := by
                    intro r h1 h2 h3 h4 h5
                    simp only [t4, t3, t2, t1, t0, next_regs, setReg_regs_ne h5, setReg_regs_ne h4,
                      setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1]
                  have hne_fix : ∀ r ∈ packetFixedRegs, t4.regs r = t.regs r := fun r hr =>
                    hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                      (fun h => not_mem_of_contains_false hfixZ (h ▸ hr))
                  have hsz_prev : SzReady 4 v.len 1 t4 := by
                    refine szReady_frame hat.2.2.2.2.2.1.2.1 ?_
                    intro j hj
                    have hj0 : j = 0 := Fin.ext (by omega)
                    subst hj0
                    have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                    have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                    have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                    have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                    simp only [bne_iff_ne] at h1 h2 h3 h4
                    exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm
                  have hsz_ext : SzReady 4 v.len 2 t4 :=
                    szReady_extend (i := 1) hsz_prev (fun _ _ => rfl)
                      (by rw [← hrZ]; exact setReg_regs_eq)
                  have hpk_next : PacketRegs p L g w { v with x1 := x1 } .steady false 2 t4 := by
                    have hpk0 := packetRegs_frame hat.2.2.2.2.2.1 hne_fix (fun j hj => by
                      simp only [Bool.false_eq_true, ↓reduceIte] at hj
                      have hj0 : j = 0 := Fin.ext (by omega)
                      subst hj0
                      have h1 := List.all_eq_true.mp hfr_d1.2 0 (List.mem_finRange _)
                      have h2 := List.all_eq_true.mp hfr_rP.2 0 (List.mem_finRange _)
                      have h3 := List.all_eq_true.mp hfr_rS.2 0 (List.mem_finRange _)
                      have h4 := List.all_eq_true.mp hszD1 0 (List.mem_finRange _)
                      simp only [bne_iff_ne] at h1 h2 h3 h4
                      exact hwr _ h1.symm h2.symm h3.symm h4.symm hsz0Z.symm)
                    exact ⟨hpk0.1, hsz_ext, hpk0.2.2⟩
                  refine PostS.lands (d' := D.mk' (.cp .steady false 1 0) { v with x1 := x1 })
                    (by simp [code, succ, he, word32]) htbl ⟨t4, hexec, ?_, .inl rfl⟩
                  refine ⟨by
                      simp only [t4, t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                    hat.2.1, by simp [t4, t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                    by simp [t4, t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                    startRegs_frame hat.2.2.2.2.1
                      (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                    hpk_next, ?_⟩
                  obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                  refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm hlw0Z.symm).trans r1,
                    (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                      hfr_rS.1.1.1.1.2.symm hlw1D1.symm hlw1Z.symm).trans r2,
                    fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                      hfr_rS.1.1.1.2.symm hoffD1.symm hoffZ.symm).trans (r3 (.inl (by decide))),
                    fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                      hfr_rS.1.1.2.symm hdst0D1.symm hdst0Z.symm).trans (r4 (.inl (by decide))),
                    fun _ => by
                      simp only [pk]
                      rw [← hrD1, next_regs, setReg_regs_ne hrZD1.symm, next_regs, setReg_regs_eq],
                    fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                    fun _ hlt2 => by omega, fun h1 => by omega,
                    fun _ => by
                      simp only [pk]
                      rw [← hrS, next_regs, setReg_regs_ne hrZS.symm, next_regs,
                        setReg_regs_ne hrD1S.symm, next_regs, setReg_regs_eq]⟩
                · contradiction
              · -- steady, true (k = 5): pack, add.s64, add.s32
                simp only [pk, show (5 : Nat) % 2 = 1 by decide, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.all_cons, List.all_nil,
                  Bool.and_true] at hr1
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrX0, hrX1⟩, hrP'⟩, hrO⟩, hrS⟩, hlt6⟩,
                  hd1X0⟩, hrPO⟩, ⟨hfr_d1, hfr_rP, hfr_rS⟩⟩, hrSw⟩, hrRo⟩, hrD1⟩, hd1Ro⟩,
                  hrPRo⟩, hrSRo⟩, hrD1S⟩, hfixD1⟩, hlw0D1⟩, hlw1D1⟩, hoffD1⟩, hdst0D1⟩,
                  hszD1⟩, hpc5⟩ := hr1
                have hlt6' : xlPc 5 1 + 6 < 1907 := of_decide_eq_true hlt6
                have htbl : checkCodeTable kernel
                    [(xlPc 5 1 + 2, insP), (xlPc 5 1 + 3, insA), (xlPc 5 1 + 4, insD1)] :=
                  checkCodeTable_cons (s01_code hpack)
                    (checkCodeTable_cons (s01_code hadd)
                      (checkCodeTable_cons (s01_code hadd32) checkCodeTable_nil))
                have ht0_x0 : t0.regs rX0 = some (w32 v.x0) := by
                  rw [next_regs, setReg_regs_ne hd1X0.symm, hrX0]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                have ht0_x1 : t0.regs rX1 = some (w32 x1) := by
                  rw [hrX1, next_regs, setReg_regs_eq]
                have ht1_p : t1.regs rP' = some (w64 pair) := by
                  rw [hrP', next_regs, setReg_regs_eq]
                have ht1_o : t1.regs rO = some (w64 off) := by
                  rw [next_regs, setReg_regs_ne hrPO.symm, next_regs,
                    setReg_regs_ne (by rw [hrO]; exact hfr_d1.1.1.1.2.symm), hrO]
                  exact hat.2.2.2.2.2.2.2.2.1 (.inl (by decide))
                have ht2_sw : t2.regs rSw = some (w32 swzOddVal) := by
                  have hmem : dstRegAt 1459 ∈ packetFixedRegs := by simp [packetFixedRegs]
                  rw [hrSw, next_regs, setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rS.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_rP.1.1.1.1.1.1 (by rw [← h]; exact hmem)), next_regs,
                    setReg_regs_ne (fun h => not_mem_of_contains_false
                      hfr_d1.1.1.1.1.1.1 (by rw [← h]; exact hmem))]
                  exact hat.2.2.2.2.2.1.2.2.2.2.2.2.1
                have ht2_ro : t2.regs rRo = some (w32 rOffVal) := by
                  rw [hrRo, next_regs, setReg_regs_ne hrSRo.symm, next_regs,
                    setReg_regs_ne hrPRo.symm, next_regs, setReg_regs_ne hd1Ro.symm]
                  exact hat.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (.inr ⟨rfl, by decide⟩)
                have hexec : execPath Assumptions.all L g
                    [(xlPc 5 1 + 2, insP), (xlPc 5 1 + 3, insA), (xlPc 5 1 + 4, insD1)] t0 =
                    some t3 :=
                  execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc, pk]) hat.2.1
                    rfl rfl (by omega) (execLocal_pack_b64 ht0_x0 ht0_x1)
                    (execPath_cons_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                        pk]) hat.2.1
                      rfl rfl (by omega) (execLocal_add_s64 ht1_p ht1_o)
                      (execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc,
                          pk]) hat.2.1
                        rfl rfl (by omega) (execLocal_add_s32 ht2_sw ht2_ro)))
                have hwr : ∀ r, r ≠ d1 → r ≠ rP → r ≠ rS → r ≠ rD1 → t3.regs r = t.regs r := by
                  intro r h1 h2 h3 h4
                  simp only [t3, t2, t1, t0, next_regs, setReg_regs_ne h4, setReg_regs_ne h3,
                    setReg_regs_ne h2, setReg_regs_ne h1]
                have hne_fix : ∀ r ∈ packetFixedRegs, t3.regs r = t.regs r := fun r hr =>
                  hwr r (fun h => not_mem_of_contains_false hfr_d1.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rP.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfr_rS.1.1.1.1.1.1 (h ▸ hr))
                    (fun h => not_mem_of_contains_false hfixD1 (h ▸ hr))
                have hne_sz : ∀ j : Fin 16, j.val < 16 →
                    t3.regs (cpAsyncSzAt (cpPc 4 j)) = t.regs (cpAsyncSzAt (cpPc 4 j)) := by
                  intro j _
                  have h1 := List.all_eq_true.mp hfr_d1.2 j (List.mem_finRange _)
                  have h2 := List.all_eq_true.mp hfr_rP.2 j (List.mem_finRange _)
                  have h3 := List.all_eq_true.mp hfr_rS.2 j (List.mem_finRange _)
                  have h4 := List.all_eq_true.mp hszD1 j (List.mem_finRange _)
                  simp only [bne_iff_ne] at h1 h2 h3 h4
                  exact hwr _ h1.symm h2.symm h3.symm h4.symm
                refine PostS.lands (d' := D.mk' (.cp .steady true 1 0) { v with x1 := x1 })
                  (by simp [code, succ, he, word32]) htbl ⟨t3, hexec, ?_, .inl rfl⟩
                refine ⟨by simp only [t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc, pk]; omega,
                  hat.2.1, by simp [t3, t2, t1, t0, PTX.next, setReg, hat.2.2.1, hk0],
                  by simp [t3, t2, t1, t0, PTX.next, setReg]; simpa [hk0] using hat.2.2.2.1,
                  startRegs_frame hat.2.2.2.2.1
                    (fun r hr => hne_fix r (by simp [packetFixedRegs, hr])),
                  packetRegs_frame hat.2.2.2.2.2.1 hne_fix hne_sz, ?_⟩
                obtain ⟨r1, r2, r3, r4, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
                refine ⟨(hwr _ hfr_d1.1.1.1.1.1.2.symm hfr_rP.1.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.1.2.symm hlw0D1.symm).trans r1,
                  (hwr _ hfr_d1.1.1.1.1.2.symm hfr_rP.1.1.1.1.2.symm
                    hfr_rS.1.1.1.1.2.symm hlw1D1.symm).trans r2,
                  fun _ => (hwr _ hfr_d1.1.1.1.2.symm hfr_rP.1.1.1.2.symm
                    hfr_rS.1.1.1.2.symm hoffD1.symm).trans (r3 (.inl (by decide))),
                  fun _ => (hwr _ hfr_d1.1.1.2.symm hfr_rP.1.1.2.symm
                    hfr_rS.1.1.2.symm hdst0D1.symm).trans (r4 (.inl (by decide))),
                  fun _ => by simp only [pk]; rw [← hrD1, next_regs, setReg_regs_eq]; simp [b1,
                      swzOddVal, rOffVal, s],
                  fun _ h01 => by rcases h01 with ⟨h0, -⟩ | ⟨-, h2⟩ <;> omega,
                  fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
                  fun _ => by
                    simp only [pk]; rw [← hrS, next_regs, setReg_regs_ne hrD1S.symm, next_regs,
                        setReg_regs_eq]; simp [pair, off]⟩
            · contradiction
        · exact PostS.stop (by simp [code, succ, he, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, word32])
    · contradiction
  · contradiction

private theorem row0_regs_eq :
    dstRegAt 544 = 1855 ∧ dstRegAt 545 = 1856 ∧ dstRegAt 359 = 1082 ∧ srcRegAt 549 2 = 124 ∧
    srcRegAt 556 1 = 7547 ∧ cpAsyncSrcAt 550 = 7548 ∧ cpAsyncSzAt 550 = 1098 ∧
    cpAsyncDstAt 550 = 1083 ∧ dstRegAt 366 = 1083 ∧
    dstRegAt 805 = 1929 ∧ dstRegAt 806 = 1930 ∧ srcRegAt 815 1 = 7611 ∧ cpAsyncSrcAt 810 = 7612 ∧
    cpAsyncDstAt 810 = 1083 ∧
    dstRegAt 1004 = 2000 ∧ dstRegAt 1005 = 2001 ∧ dstRegAt 926 = 1119 ∧ dstRegAt 371 = 7179 ∧
    dstRegAt 995 = 1992 ∧ srcRegAt 1011 2 = 169 ∧ srcRegAt 1018 1 = 7666 ∧
    cpAsyncSrcAt 1012 = 7667 ∧ srcRegAt 1019 1 = 2002 ∧ cpAsyncDstAt 1012 = 2003 ∧
    cpAsyncSzAt 1012 = 1123 ∧
    dstRegAt 1239 = 2079 ∧ dstRegAt 1240 = 2080 ∧ dstRegAt 1227 = 2066 ∧ dstRegAt 1140 = 1139 ∧
    dstRegAt 1237 = 2076 ∧ srcRegAt 1252 1 = 7721 ∧ cpAsyncSrcAt 1247 = 7722 ∧
    srcRegAt 1253 1 = 2081 ∧ cpAsyncDstAt 1247 = 2082 ∧
    dstRegAt 1470 = 2158 ∧ dstRegAt 1471 = 2159 ∧ dstRegAt 1395 = 7781 ∧ dstRegAt 1463 = 1153 ∧
    srcRegAt 1476 2 = 212 ∧ srcRegAt 1483 1 = 7781 ∧ cpAsyncSrcAt 1477 = 7782 ∧
    srcRegAt 1484 1 = 2160 ∧ cpAsyncDstAt 1477 = 2161 ∧ cpAsyncSzAt 1477 = 1154 ∧
    dstRegAt 1633 = 2200 ∧ dstRegAt 1634 = 2201 ∧ dstRegAt 1389 = 1147 ∧ dstRegAt 1605 = 1170 ∧
    srcRegAt 1645 1 = 7825 ∧ cpAsyncSrcAt 1640 = 7826 ∧ srcRegAt 1646 1 = 2202 ∧
    cpAsyncDstAt 1640 = 2203 := by
  decide +kernel

private theorem row0_shfl_step {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2}
    (hpost : ∀ t e (x1 : BitVec 64) (ok : Bool),
      (code p L g w).AtD ⟨.xh per half 0, v, k⟩ t →
      (code p L g w).inv ⟨.xh per half 0, v, k⟩ →
      k = 0 →
      e = ⟨(Site.xh per half 0).pc, .shfl .idx (w32 v.l1) 0 6175 (w32 x1) ok⟩ →
      PostS (code p L g w) ⟨.xh per half 0, v, k⟩ e
        (PTX.next (setReg t (dstRegAt (xlPc (pk per half) 0 + 1)) (w32 x1)))) :
    SAt (code p L g w) ⟨.xh per half 0, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hok := fin2_all xl_xh_chk (pkFin per half) 0
  dsimp only at hok
  split at hok
  · rename_i _ _ _ _ _ _ _ d1 s1 lane1 hl _ hx1
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hm, -⟩, hl1⟩ := hok
    have hck : kernel.code[(Site.xh per half 0).pc]? = some ⟨none, .warp ⟨.shfl .idx,
        some (.int .b 32), [some d1], [.reg s1, .imm lane1, .imm 6175], some (.imm (-1))⟩⟩ :=
      s01_code hx1
    have hd1 : dstRegAt (xlPc (pk per half) 0 + 1) = d1 := by
      unfold dstRegAt; rw [show kernel.code[xlPc (pk per half) 0 + 1]? = _ from hck]
    have hs1 : dst1RegAt (lwPc (pk per half) 0) = s1 := by
      unfold dst1RegAt
      rw [show kernel.code[lwPc (pk per half) 0]? = _ from s01_code hl]
      simp [hm]
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hreg_s1 : t.regs s1 = some (w32 v.l1) := by rw [← hs1]; exact hat.2.2.2.2.2.2.2.1
    have hlane : readBits L g t 32 (.imm lane1) = .ok (BitVec.ofNat 64 0) := by
      have hl1' : lane1 = 0 := by omega
      rw [hl1']; pcc_close [readBits, truncBits, pure, Except.pure]
    have ha : readValue L g t 32 (.reg s1) = .ok (w32 v.l1) := by
      simp [readValue, readReg, hreg_s1, pure, Except.pure]
    have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    obtain ⟨recv, ok, he, hu⟩ :=
      site_shfl_idx (p := none) hck hck hmask (by decide) hb32 ha rfl hlane
        (readBits_imm (n := 6175) (by decide)) hf
    obtain rfl := Option.some.inj hu
    cases recv with
    | bits bw x1 =>
      by_cases hbw : bw = 32
      · subst hbw; rw [← hd1]
        exact hpost t e x1 ok hat hinv hk0 he
      · exact PostS.stop (by simp [code, succ, he, word32, hbw])
    | _ => exact PostS.stop (by simp [code, succ, he, word32])
  · contradiction

private theorem execPath_selp_b32 {L : Launch} {g pc d pr : Nat} {t : TState} {c : Bool}
    (hpc : t.pc = pc) (hft : t.fault = none) (hc : t.regs pr = some (.pred c)) :
    execPath [] L g [(pc, ⟨none, .int ⟨.selp, .int .b 32, false, [some d],
      [.imm 16, .imm 0, .reg pr]⟩⟩)] t =
    some (PTX.next (setReg t d (w32 (sel c (i32 16) (i32 0))))) := by
  have hloc : execLocal L g t (.int ⟨.selp, .int .b 32, false, [some d],
      [.imm 16, .imm 0, .reg pr]⟩) =
      .ok (PTX.next (setReg t d (w32 (sel c (i32 16) (i32 0))))) := execLocal_selp_b32 hc
  have hr : (Op.int ⟨.selp, .int .b 32, false, [some d], [.imm 16, .imm 0, .reg pr]⟩).isLocal =
      true := rfl
  simp only [execPath, hpc, ↓reduceIte, execInstr, hft, guardHolds, pure, Except.pure,
    hr, execLocalA, execLocalRule, List.findSome?, hloc, Option.bind]

private theorem stepAt_xh_row0_0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .prime false 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have h544 := row0_regs_eq.1; have h545 := row0_regs_eq.2.1; have h359 := row0_regs_eq.2.2.1
  have h549 := row0_regs_eq.2.2.2.1; have h556 := row0_regs_eq.2.2.2.2.1
  have h550s := row0_regs_eq.2.2.2.2.2.1; have h550z := row0_regs_eq.2.2.2.2.2.2.1
  have h550d := row0_regs_eq.2.2.2.2.2.2.2.1; have h366 := row0_regs_eq.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 545 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 1855 = some (w32 v.x0) := by
    rw [← h544]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h359]; exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h_124 : t.regs 124 = some (.pred (scmpi .gt .s (lenPrime L g v) 0)) := by
    rw [← h549]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [show dstRegAt (xlPc (pk .prime false) 0 + 1) = 1856 from h545]
  refine PostS.lands (d' := D.mk' (.cp .prime false 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_106_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1082 h_124; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_106]
    pcc_loader [Function.update, h_x0, h_1082]
    exact execPath_selp_b32 rfl rfl (by simp [Function.update]; exact h_124)
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([1856, 7546, 7547, 7548, 1098] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [PTX.next, setReg, Function.update,
          show r ≠ 1856 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7546 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7547 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7548 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 1098 from fun h => not_mem_of_contains_false hd4 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([1856, 7546, 7547, 7548, 1098] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hdisj
      refine ⟨(packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 1856 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7546 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7547 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7548 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 1098 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).1,
        szReady_extend (i := 0) (fun _ hj => by omega) (fun _ _ => rfl)
        (by simp only [pk, Bool.false_eq_true, ↓reduceIte]
            rw [show cpAsyncSzAt (cpPc 0 0) = 1098 from h550z]
            simp [PTX.next, setReg, Function.update]),
        (packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 1856 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7546 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7547 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7548 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 1098 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).2.2⟩
    · have hdisj : ([1856, 7546, 7547, 7548, 1098] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 0 0) && r != dst1RegAt (lwPc 0 0) &&
          r != dstRegAt 366) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.1.symm, hd1.1.1.symm, hd2.1.1.symm,
            hd3.1.1.symm, hd4.1.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.2.symm, hd1.1.2.symm, hd2.1.2.symm,
            hd3.1.2.symm, hd4.1.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .prime false) 1 + 3) 1 = 7547 from h556]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .prime false) 0) = 1083 from h550d, ← h366]
          simp only [PTX.next, setReg, Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm,
            hd3.2.symm, hd4.2.symm, ↓reduceDIte]
          exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by omega, fun hnp _ => (hnp rfl).elim,
        fun _ hlt2 => by omega, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .prime false) 0) = 7548 from h550s]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .prime true 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have h359 := row0_regs_eq.2.2.1; have h366 := row0_regs_eq.2.2.2.2.2.2.2.2.1
  have h805 := row0_regs_eq.2.2.2.2.2.2.2.2.2.1; have h806 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.1
  have h815 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.1
  have h810s := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h810d := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 806 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 1929 = some (w32 v.x0) := by
    rw [← h805]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1082 : t.regs 1082 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h359]; exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show dstRegAt (xlPc (pk .prime true) 0 + 1) = 1930 from h806]
  refine PostS.lands (d' := D.mk' (.cp .prime true 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_184_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1082; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_184]
    pcc_loader [Function.update, h_x0, h_1082]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([1930, 7610, 7611, 7612] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [Function.update,
          show r ≠ 1930 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7610 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7611 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7612 from fun h => not_mem_of_contains_false hd3 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([1930, 7610, 7611, 7612] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc 0 j))) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3⟩ := hdisj
      exact packetRegs_frame hat.2.2.2.2.2.1
        (fun r hr => by
          simp only [Function.update,
            show r ≠ 1930 from fun h => not_mem_of_contains_false hd0.1 (h ▸ hr),
            show r ≠ 7610 from fun h => not_mem_of_contains_false hd1.1 (h ▸ hr),
            show r ≠ 7611 from fun h => not_mem_of_contains_false hd2.1 (h ▸ hr),
            show r ≠ 7612 from fun h => not_mem_of_contains_false hd3.1 (h ▸ hr), ↓reduceDIte])
        (fun j _ => by
          have h0 := List.all_eq_true.mp hd0.2 j (List.mem_finRange _)
          have h1 := List.all_eq_true.mp hd1.2 j (List.mem_finRange _)
          have h2 := List.all_eq_true.mp hd2.2 j (List.mem_finRange _)
          have h3 := List.all_eq_true.mp hd3.2 j (List.mem_finRange _)
          simp only [bne_iff_ne] at h0 h1 h2 h3
          simp only [pk, ↓reduceIte]; simp only [Function.update, h0.symm, h1.symm, h2.symm,
              h3.symm, ↓reduceDIte])
    · have hdisj : ([1930, 7610, 7611, 7612] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 1 0) && r != dst1RegAt (lwPc 1 0) &&
          r != dstRegAt 366) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.1.symm, hd1.1.1.symm, hd2.1.1.symm, hd3.1.1.symm,
            ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.2.symm, hd1.1.2.symm, hd2.1.2.symm, hd3.1.2.symm,
            ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .prime true) 1 + 3) 1 = 7611 from h815]
          simp only [Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .prime true) 0) = 1083 from h810d, ← h366]
          simp only [Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm, hd3.2.symm, ↓reduceDIte]
          exact hat.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by omega, fun hnp _ => (hnp rfl).elim,
        fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .prime true) 0) = 7612 from h810s]
          simp only [Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .warm false 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1004 := hr.1; have h1005 := hr.2.1; have h926 := hr.2.2.1; have h371 := hr.2.2.2.1
  have h995 := hr.2.2.2.2.1; have h1011 := hr.2.2.2.2.2.1; have h1018 := hr.2.2.2.2.2.2.1
  have h1012s := hr.2.2.2.2.2.2.2.1; have h1019 := hr.2.2.2.2.2.2.2.2.1
  have h1012d := hr.2.2.2.2.2.2.2.2.2.1; have h1012z := hr.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1005 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2000 = some (w32 v.x0) := by
    rw [← h1004]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1119 : t.regs 1119 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h926]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.2.2.2.2.2
  have h_7179 : t.regs 7179 = some (w32 v.slot) := by
    rw [← h371]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.1.1
  have h_1992 : t.regs 1992 =
      some (w32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608))) := by
    rw [← h995]; exact hat.2.2.2.2.2.1.2.2.2.2.2.1
  have h_169 : t.regs 169 = some (.pred (scmpi .gt .s v.len 0)) := by
    rw [← h1011]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [show dstRegAt (xlPc (pk .warm false) 0 + 1) = 2001 from h1005]
  refine PostS.lands (d' := D.mk' (.cp .warm false 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_217_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1119 h_7179 h_1992 h_169; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_217]
    pcc_loader [Function.update, h_x0, h_1119, h_7179, h_1992]
    exact execPath_selp_b32 rfl rfl (by simp [Function.update]; exact h_169)
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2001, 7665, 7666, 7667, 2002, 2003, 1123] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [PTX.next, setReg, Function.update,
          show r ≠ 2001 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7665 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7666 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7667 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 2002 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 2003 from fun h => not_mem_of_contains_false hd5 (h ▸ hm),
          show r ≠ 1123 from fun h => not_mem_of_contains_false hd6 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2001, 7665, 7666, 7667, 2002, 2003, 1123] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      refine ⟨(packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2001 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7665 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7666 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7667 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2002 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 2003 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            show r ≠ 1123 from fun h => not_mem_of_contains_false hd6 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).1,
        szReady_extend (i := 0) (fun _ hj => by omega) (fun _ _ => rfl)
        (by simp only [pk, Bool.false_eq_true, ↓reduceIte]
            rw [show cpAsyncSzAt (cpPc 2 0) = 1123 from h1012z]
            simp [PTX.next, setReg, Function.update]),
        (packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2001 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7665 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7666 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 7667 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2002 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 2003 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            show r ≠ 1123 from fun h => not_mem_of_contains_false hd6 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).2.2⟩
    · have hdisj : ([2001, 7665, 7666, 7667, 2002, 2003, 1123] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 2 0) && r != dst1RegAt (lwPc 2 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm,
            hd3.1.symm, hd4.1.symm, hd5.1.symm, hd6.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm,
            hd3.2.symm, hd4.2.symm, hd5.2.symm, hd6.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .warm false) 1 + 3) 1 = 7666 from h1018]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .warm false) 0) = 2003 from h1012d]
          simp only [PTX.next, setReg, Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .warm false) 1 + 4) 1 = 2002 from h1019]
          simp only [PTX.next, setReg, Function.update, shl, r32, i32, w32]; rfl,
        fun _ hlt2 => by omega, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .warm false) 0) = 7667 from h1012s]
          simp only [PTX.next, setReg, Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .warm true 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1239 := hr.1; have h1240 := hr.2.1; have h1227 := hr.2.2.1; have h1140 := hr.2.2.2.1
  have h1237 := hr.2.2.2.2.1; have h1252 := hr.2.2.2.2.2.1; have h1247s := hr.2.2.2.2.2.2.1
  have h1253 := hr.2.2.2.2.2.2.2.1; have h1247d := hr.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1240 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2079 = some (w32 v.x0) := by
    rw [← h1239]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_2066 : t.regs 2066 = some (w32 (shl (tidW L g) 4)) := by
    rw [← h1227]; exact hat.2.2.2.2.2.1.2.2.2.2.2.1
  have h_1139 : t.regs 1139 = some (w32 (nslot v.slot)) := by
    rw [← h1140]; exact hat.2.2.2.2.2.1.2.2.2.1
  have h_2076 : t.regs 2076 =
      some (w32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 68608))) := by
    rw [← h1237]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  rw [show dstRegAt (xlPc (pk .warm true) 0 + 1) = 2080 from h1240]
  refine PostS.lands (d' := D.mk' (.cp .warm true 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_277_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_2066 h_1139 h_2076; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_277]
    pcc_loader [Function.update, h_x0, h_2066, h_1139, h_2076]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2080, 7719, 7720, 7721, 7722, 2081, 2082] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [Function.update,
          show r ≠ 2080 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7719 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7720 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7721 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 7722 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 2081 from fun h => not_mem_of_contains_false hd5 (h ▸ hm),
          show r ≠ 2082 from fun h => not_mem_of_contains_false hd6 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2080, 7719, 7720, 7721, 7722, 2081, 2082] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc 2 j))) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      exact packetRegs_frame hat.2.2.2.2.2.1
        (fun r hr => by
          simp only [Function.update,
            show r ≠ 2080 from fun h => not_mem_of_contains_false hd0.1 (h ▸ hr),
            show r ≠ 7719 from fun h => not_mem_of_contains_false hd1.1 (h ▸ hr),
            show r ≠ 7720 from fun h => not_mem_of_contains_false hd2.1 (h ▸ hr),
            show r ≠ 7721 from fun h => not_mem_of_contains_false hd3.1 (h ▸ hr),
            show r ≠ 7722 from fun h => not_mem_of_contains_false hd4.1 (h ▸ hr),
            show r ≠ 2081 from fun h => not_mem_of_contains_false hd5.1 (h ▸ hr),
            show r ≠ 2082 from fun h => not_mem_of_contains_false hd6.1 (h ▸ hr), ↓reduceDIte])
        (fun j _ => by
          have h0 := List.all_eq_true.mp hd0.2 j (List.mem_finRange _)
          have h1 := List.all_eq_true.mp hd1.2 j (List.mem_finRange _)
          have h2 := List.all_eq_true.mp hd2.2 j (List.mem_finRange _)
          have h3 := List.all_eq_true.mp hd3.2 j (List.mem_finRange _)
          have h4 := List.all_eq_true.mp hd4.2 j (List.mem_finRange _)
          have h5 := List.all_eq_true.mp hd5.2 j (List.mem_finRange _)
          have h6 := List.all_eq_true.mp hd6.2 j (List.mem_finRange _)
          simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5 h6
          simp only [pk, ↓reduceIte]; simp only [Function.update, h0.symm, h1.symm, h2.symm,
              h3.symm, h4.symm, h5.symm,
            h6.symm, ↓reduceDIte])
    · have hdisj : ([2080, 7719, 7720, 7721, 7722, 2081, 2082] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 3 0) && r != dst1RegAt (lwPc 3 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm, hd3.1.symm, hd4.1.symm,
            hd5.1.symm, hd6.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm, hd3.2.symm, hd4.2.symm,
            hd5.2.symm, hd6.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .warm true) 1 + 3) 1 = 7721 from h1252]
          simp [Function.update, zext, and64, r32, r64, m64, w64, Core.truncBits_64],
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .warm true) 0) = 2082 from h1247d]
          simp only [Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .warm true) 1 + 4) 1 = 2081 from h1253]
          simp only [Function.update, shl, r32, i32, w32]; rfl,
        fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .warm true) 0) = 7722 from h1247s]
          simp [Function.update, zext, and64, add64, r32, r64, m64, w64, Core.truncBits_64]⟩

private theorem stepAt_xh_row0_4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .steady false 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1470 := hr.1; have h1471 := hr.2.1; have h1395 := hr.2.2.1; have h1463 := hr.2.2.2.1
  have h1476 := hr.2.2.2.2.1; have h1483 := hr.2.2.2.2.2.1; have h1477s := hr.2.2.2.2.2.2.1
  have h1484 := hr.2.2.2.2.2.2.2.1; have h1477d := hr.2.2.2.2.2.2.2.2.1
  have h1477z := hr.2.2.2.2.2.2.2.2.2.1
  have h371 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1471 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2158 = some (w32 v.x0) := by
    rw [← h1470]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_7781 : t.regs 7781 = some (w64 (wideU2 (andi (shl (tidW L g) 3) 56))) := by
    rw [← h1395]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.2.2.2.2.2.2
  have h_7179 : t.regs 7179 = some (w32 v.slot) := by
    rw [← h371]; exact hat.2.2.2.2.2.1.2.2.1.2.1.1
  have h_1153 : t.regs 1153 =
      some (w32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608))) := by
    rw [← h1463]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2
  have h_212 : t.regs 212 = some (.pred (scmpi .gt .s v.len 0)) := by
    rw [← h1476]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [show dstRegAt (xlPc (pk .steady false) 0 + 1) = 2159 from h1471]
  refine PostS.lands (d' := D.mk' (.cp .steady false 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_322_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_7781 h_7179 h_1153 h_212; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_322]
    pcc_loader [Function.update, h_x0, h_7781, h_7179, h_1153]
    exact execPath_selp_b32 rfl rfl (by simp [Function.update]; exact h_212)
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2159, 7780, 7782, 2160, 2161, 1154] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [PTX.next, setReg, Function.update,
          show r ≠ 2159 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7780 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7782 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 2160 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 2161 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 1154 from fun h => not_mem_of_contains_false hd5 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2159, 7780, 7782, 2160, 2161, 1154] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      refine ⟨(packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2159 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7780 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7782 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 2160 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2161 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 1154 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).1,
        szReady_extend (i := 0) (fun _ hj => by omega) (fun _ _ => rfl)
        (by simp only [pk, Bool.false_eq_true, ↓reduceIte]
            rw [show cpAsyncSzAt (cpPc 4 0) = 1154 from h1477z]
            simp [PTX.next, setReg, Function.update]),
        (packetRegs_frame hat.2.2.2.2.2.1 (fun r hr => by
          simp only [PTX.next, setReg, Function.update,
            show r ≠ 2159 from fun h => not_mem_of_contains_false hd0 (h ▸ hr),
            show r ≠ 7780 from fun h => not_mem_of_contains_false hd1 (h ▸ hr),
            show r ≠ 7782 from fun h => not_mem_of_contains_false hd2 (h ▸ hr),
            show r ≠ 2160 from fun h => not_mem_of_contains_false hd3 (h ▸ hr),
            show r ≠ 2161 from fun h => not_mem_of_contains_false hd4 (h ▸ hr),
            show r ≠ 1154 from fun h => not_mem_of_contains_false hd5 (h ▸ hr),
            ↓reduceDIte]) (fun _ hj => by simp at hj)).2.2⟩
    · have hdisj : ([2159, 7780, 7782, 2160, 2161, 1154] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 4 0) && r != dst1RegAt (lwPc 4 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm,
            hd3.1.symm, hd4.1.symm, hd5.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [PTX.next, setReg, Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm,
            hd3.2.symm, hd4.2.symm, hd5.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .steady false) 1 + 3) 1 = 7781 from h1483]
          simp only [PTX.next, setReg, Function.update,
            show (7781 : Nat) ≠ 2159 by decide, show (7781 : Nat) ≠ 7780 by decide,
            show (7781 : Nat) ≠ 7782 by decide, show (7781 : Nat) ≠ 2160 by decide,
            show (7781 : Nat) ≠ 2161 by decide, show (7781 : Nat) ≠ 1154 by decide, ↓reduceDIte]
          exact h_7781,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .steady false) 0) = 2161 from h1477d]
          simp only [PTX.next, setReg, Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .steady false) 1 + 4) 1 = 2160 from h1484]
          simp only [PTX.next, setReg, Function.update, shl, r32, i32, w32]; rfl,
        fun _ hlt2 => by omega, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .steady false) 0) = 7782 from h1477s]
          simp only [PTX.next, setReg, Function.update, add64, w64]; rfl⟩

private theorem stepAt_xh_row0_5 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.xh .steady true 0, v, k⟩ := by
  refine row0_shfl_step hp fun t e x1 ok hat _ hk0 he => ?_
  have hr0 := row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hr := hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1633 := hr.1; have h1634 := hr.2.1; have h1389 := hr.2.2.1; have h1605 := hr.2.2.2.1
  have h1645 := hr.2.2.2.2.1; have h1640s := hr.2.2.2.2.2.1; have h1646 := hr.2.2.2.2.2.2.1
  have h1640d := hr.2.2.2.2.2.2.2
  have h1463 :=
      row0_regs_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : t.pc = 1634 := by simpa [Site.pc, xlPc, pk] using hat.1
  have hft : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have h_x0 : t.regs 2200 = some (w32 v.x0) := by
    rw [← h1633]; exact hat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have h_1147 : t.regs 1147 = some (w32 (andi (shl (tidW L g) 3) 56)) := by
    rw [← h1389]; exact hat.2.2.2.2.2.1.2.2.1.2.2.2.2.2.2.1
  have h_1170 : t.regs 1170 = some (w32 (nslot v.slot)) := by
    rw [← h1605]; exact hat.2.2.2.2.2.1.2.2.2.1
  have h_1153 : t.regs 1153 =
      some (w32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608))) := by
    rw [← h1463]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2.2
  rw [show dstRegAt (xlPc (pk .steady true) 0 + 1) = 2201 from h1634]
  refine PostS.lands (d' := D.mk' (.cp .steady true 0 0) { v with x1 := x1 })
    (by simp [code, succ, he, word32]) Paths1.path_entry_361_ok ?_
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hpc hft hsub hacc h_x0 h_1147 h_1170 h_1153; subst hpc hft hsub hacc
  apply Exists.intro; constructor
  · simp only [PTX.next, setReg]; dsimp only [Paths1.path_entry_361]
    pcc_loader [Function.update, h_x0, h_1147, h_1170, h_1153]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, .inl rfl⟩
    · have hdisj : ([2201, 7824, 7825, 7826, 2202, 2203] : List Nat).all
          (fun r => !packetFixedRegs.contains r) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      exact startRegs_frame hat.2.2.2.2.1 fun r hr => by
        have hm : r ∈ packetFixedRegs := by simp [packetFixedRegs, hr]
        simp only [Function.update,
          show r ≠ 2201 from fun h => not_mem_of_contains_false hd0 (h ▸ hm),
          show r ≠ 7824 from fun h => not_mem_of_contains_false hd1 (h ▸ hm),
          show r ≠ 7825 from fun h => not_mem_of_contains_false hd2 (h ▸ hm),
          show r ≠ 7826 from fun h => not_mem_of_contains_false hd3 (h ▸ hm),
          show r ≠ 2202 from fun h => not_mem_of_contains_false hd4 (h ▸ hm),
          show r ≠ 2203 from fun h => not_mem_of_contains_false hd5 (h ▸ hm), ↓reduceDIte]
    · have hdisj : ([2201, 7824, 7825, 7826, 2202, 2203] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc 4 j))) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      exact packetRegs_frame hat.2.2.2.2.2.1
        (fun r hr => by
          simp only [Function.update,
            show r ≠ 2201 from fun h => not_mem_of_contains_false hd0.1 (h ▸ hr),
            show r ≠ 7824 from fun h => not_mem_of_contains_false hd1.1 (h ▸ hr),
            show r ≠ 7825 from fun h => not_mem_of_contains_false hd2.1 (h ▸ hr),
            show r ≠ 7826 from fun h => not_mem_of_contains_false hd3.1 (h ▸ hr),
            show r ≠ 2202 from fun h => not_mem_of_contains_false hd4.1 (h ▸ hr),
            show r ≠ 2203 from fun h => not_mem_of_contains_false hd5.1 (h ▸ hr), ↓reduceDIte])
        (fun j _ => by
          have h0 := List.all_eq_true.mp hd0.2 j (List.mem_finRange _)
          have h1 := List.all_eq_true.mp hd1.2 j (List.mem_finRange _)
          have h2 := List.all_eq_true.mp hd2.2 j (List.mem_finRange _)
          have h3 := List.all_eq_true.mp hd3.2 j (List.mem_finRange _)
          have h4 := List.all_eq_true.mp hd4.2 j (List.mem_finRange _)
          have h5 := List.all_eq_true.mp hd5.2 j (List.mem_finRange _)
          simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5
          simp only [pk, ↓reduceIte]; simp only [Function.update, h0.symm, h1.symm, h2.symm,
              h3.symm, h4.symm, h5.symm,
            ↓reduceDIte])
    · have hdisj : ([2201, 7824, 7825, 7826, 2202, 2203] : List Nat).all (fun r =>
          r != dstRegAt (lwPc 5 0) && r != dst1RegAt (lwPc 5 0)) = true := by decide +kernel
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hdisj
      obtain ⟨r1, r2, -, -, -, -, -, -, -⟩ := hat.2.2.2.2.2.2
      refine ⟨by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.1.symm, hd1.1.symm, hd2.1.symm, hd3.1.symm, hd4.1.symm,
            hd5.1.symm, ↓reduceDIte]; exact r1,
        by
          dsimp only [pk]; simp only [show (⟨(0 : Fin 16).val / 8, by decide⟩ : Fin 2) = 0 from rfl]
          simp only [Function.update, hd0.2.symm, hd1.2.symm, hd2.2.symm, hd3.2.symm, hd4.2.symm,
            hd5.2.symm, ↓reduceDIte]; exact r2,
        fun _ => by
          rw [show srcRegAt (xlPc (pk .steady true) 1 + 3) 1 = 7825 from h1645]
          simp only [Function.update, wideU2, mulWide, w64]; rfl,
        fun _ => by
          rw [show cpAsyncDstAt (cpPc (pk .steady true) 0) = 2203 from h1640d]
          simp only [Function.update, add32, shl, r32, i32, w32]; rfl,
        fun h => by omega,
        fun _ _ => by
          rw [show srcRegAt (xlPc (pk .steady true) 1 + 4) 1 = 2202 from h1646]
          simp only [Function.update, shl, r32, i32, w32]; rfl,
        fun hnh _ => (hnh rfl).elim, fun h1 => by omega,
        fun _ => by
          rw [show cpAsyncSrcAt (cpPc (pk .steady true) 0) = 7826 from h1640s]
          simp only [Function.update, wideU2, mulWide, add64, w64]; rfl⟩

private theorem stepAt_xh_row0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half 0, v, k⟩ := by
  cases per <;> cases half
  · exact stepAt_xh_row0_0 hp
  · exact stepAt_xh_row0_1 hp
  · exact stepAt_xh_row0_2 hp
  · exact stepAt_xh_row0_3 hp
  · exact stepAt_xh_row0_4 hp
  · exact stepAt_xh_row0_5 hp

theorem stepAt_xh {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {i : Fin 16} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.xh per half i, v, k⟩ := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0; subst hi; exact stepAt_xh_row0 hp
  · by_cases h1 : i.val = 1
    · have hi : i = 1 := Fin.ext h1; subst hi; exact stepAt_xh_row1 hp
    · exact stepAt_xh_ge2 hp (by omega)

/-! ### 7.2 Pointer loops (`slot`, `ptP`, `ptR`, `ptS`) -/

private theorem execLocal_mul_lo_s64 {L : Launch} {g d a b : Nat} {t : TState} {xa xb : BitVec 64}
    (ha : t.regs a = some (w64 xa)) (hb : t.regs b = some (w64 xb)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 64, false, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (w64 (mul64 xa xb)))) := by
  have hrule : (Op.int ⟨.mul .lo, .int .s 64, false, [some d], [.reg a, .reg b]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbb : readBits L g t 64 (.reg b) = .ok (truncBits 64 xb) := readBits_of_reg hb
  simp only [execLocal, hrule, execInt, DType.width, hba, hbb, bind, Except.bind,
    pure, Except.pure, mul64, r64, w64, setReg, PTX.next]

private theorem execLocal_mad_lo_s64 {L : Launch} {g d a b c : Nat} {t : TState}
    {xa xb xc : BitVec 64} (ha : t.regs a = some (w64 xa)) (hb : t.regs b = some (w64 xb))
    (hc : t.regs c = some (w64 xc)) :
    execLocal L g t (.int ⟨.mad .lo, .int .s 64, false, [some d], [.reg a, .reg b, .reg c]⟩) =
      .ok (PTX.next (setReg t d (w64 (mad64 xa xb xc)))) := by
  have hrule : (Op.int ⟨.mad .lo, .int .s 64, false, [some d], [.reg a, .reg b, .reg c]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  have hbb : readBits L g t 64 (.reg b) = .ok (truncBits 64 xb) := readBits_of_reg hb
  have hbc : readBits L g t 64 (.reg c) = .ok (truncBits 64 xc) := readBits_of_reg hc
  simp only [execLocal, hrule, execInt, DType.width, hba, hbb, hbc, bind, Except.bind,
    pure, Except.pure, mad64, r64, w64, setReg, PTX.next]

private theorem execLocal_shl_b64 {L : Launch} {g d a n : Nat} {t : TState} {xa : BitVec 64}
    (ha : t.regs a = some (w64 xa)) :
    execLocal L g t (.int ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm (n : Int)]⟩) =
      .ok (PTX.next (setReg t d (w64 (shl64 xa n)))) := by
  have hrule : (Op.int ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm (n : Int)]⟩).rule =
      some .threadInt := rfl
  have hba : readBits L g t 64 (.reg a) = .ok (truncBits 64 xa) := readBits_of_reg ha
  simp only [execLocal, hrule, execInt, DType.width, hba, bind, Except.bind,
    pure, Except.pure, shl64, r64, w64, setReg, PTX.next]
  rfl

private theorem execLocal_mov_b64_imm {L : Launch} {g d : Nat} {n : Int} {t : TState} :
    execLocal L g t (.move ⟨.scalar, .int .b 64, [some d], [.imm n]⟩) =
      .ok (PTX.next (setReg t d (w64 (m64 n)))) := by
  have hrule : (Op.move ⟨.scalar, .int .b 64, [some d], [.imm n]⟩).rule = some .threadMove := rfl
  have hbn : readValue L g t 64 (.imm n) = .ok (w64 (m64 n)) := by
    simp [readValue, readBits, bind, Except.bind, pure, Except.pure, w64, m64]
  simp only [execLocal, hrule, execMove, DType.width, hbn, bind, Except.bind,
    pure, Except.pure, Value.bytes, w64, ↓reduceIte, setReg, PTX.next]
  rfl

private theorem execLocal_mov_pred_imm {L : Launch} {g d : Nat} {n : Int} {t : TState} :
    execLocal L g t (.move ⟨.scalar, .pred, [some d], [.imm n]⟩) =
      .ok (PTX.next (setReg t d (.pred (n ≠ 0)))) := by
  have hrule : (Op.move ⟨.scalar, .pred, [some d], [.imm n]⟩).rule = some .threadMove := rfl
  have hbn : readPred L g t (.imm n) = .ok (n ≠ 0) := by
    simp [readPred, pure, Except.pure]
  simp only [execLocal, hrule, execMove, hbn, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, setReg, PTX.next]

private theorem execLocal_mov_pred_reg {L : Launch} {g d s : Nat} {t : TState} {b : Bool}
    (hs : t.regs s = some (.pred b)) :
    execLocal L g t (.move ⟨.scalar, .pred, [some d], [.reg s]⟩) =
      .ok (PTX.next (setReg t d (.pred b))) := by
  have hrule : (Op.move ⟨.scalar, .pred, [some d], [.reg s]⟩).rule = some .threadMove := rfl
  have hbs : readPred L g t (.reg s) = .ok b := by
    simp [readPred, readReg, hs, bind, Except.bind, pure, Except.pure]
  simp only [execLocal, hrule, execMove, hbs, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, setReg, PTX.next]


private theorem p72_ne_of_mem {l : List Nat} {r x : Nat} (hx : l.contains x = false) (hr : r ∈ l) :
    r ≠ x := fun h => not_mem_of_contains_false hx (h ▸ hr)

private theorem p72_ite_mem {c : Prop} [Decidable c] {a b : Nat} {l : List Nat} (ha : a ∈ l)
    (hb : b ∈ l) : (if c then a else b) ∈ l := by
  split
  · exact ha
  · exact hb

private theorem ptP_chk :
    (List.finRange 6).all (fun k =>
      let b := ptPPc k.val
      match s01Instr b, s01Instr (b + 1) with
      | some ⟨none, .mem a⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some dA], [.reg rLb, .reg rA]⟩⟩ =>
        a.rule == some .threadAccess &&
        a.kind == .load && a.space == some .local && a.sem == .weak && a.nc == false &&
        a.elem == .int .s 32 && a.vec == 1 && a.ext == .sign 64 && a.hints == {} &&
        a.addr == ⟨.reg (dstRegAt (b - 1)) 64, 0⟩ && a.dsts.length == 1 &&
        a.regs.length == 1 &&
        rLb == dstRegAt 22 && rA == dstRegAt (b - 2) && dA == dstRegAt (b + 1) &&
        decide (b + 2 < 1907) &&
        ([dstRegAt b, dA] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          r != dstRegAt (b - 5) && r != dstRegAt (b - 3) && r != dstRegAt (b - 2) &&
          r != dstRegAt (b - 1) &&
          (if k.val % 2 = 1 then
            (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc (k.val - 1) j))
           else true)) &&
        dA != dstRegAt b
      | _, _ => false) = true := by
  decide +kernel

theorem stepAt_ptP {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ptP per half it, v, k⟩ := by
  have hok := List.all_eq_true.mp ptP_chk (pkFin per half) (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i a dA rLb rA hld hadd
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
      List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrule, hak⟩, has⟩, hsem⟩, hnc⟩, helem⟩, hvec⟩, hext⟩, hhints⟩,
      haddr⟩, hdlen⟩, hrlen⟩, hrLb⟩, hrA⟩, hdA⟩, hlt⟩, ⟨hfr0, hfr1⟩⟩, hdA_ne⟩ := hok
    simp only [pkFin] at haddr hrA hdA hlt hfr0 hfr1 hdA_ne
    have hck : kernel.code[(Site.ptP per half it).pc]? = some ⟨none, .mem a⟩ := s01_code hld
    have hreg_a : a.regs = [dstRegAt (ptPPc (pk per half))] := by
      cases hr : a.regs with
      | nil => simp [hr] at hrlen
      | cons d tl =>
        cases tl with
        | cons _ _ => simp [hr] at hrlen
        | nil =>
          have hd : dstRegAt (ptPPc (pk per half)) = d := by
            unfold dstRegAt
            rw [show kernel.code[ptPPc (pk per half)]? = some ⟨none, .mem a⟩ from hck]
            cases hd0 : a.dsts with
            | nil => simp [hd0] at hdlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hd0] at hdlen
              | nil =>
                cases x with
                | none => simp [MemAccess.regs, hd0] at hr
                | some r0 =>
                  simp [MemAccess.regs, hd0] at hr
                  simp [hd0, hr]
          rw [hd]
    refine sAt_of_post (hcode := hck) (by simp [Op.isLocal, hak, has]) rfl
      fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    have hpt := hat.2.2.2.2.2.2.1
    have hloc_reg : t.regs (dstRegAt (ptPPc (pk per half) - 1)) =
        some (w64 (add64 (lb L 96) (shl64 (m64 it.val) 2))) := hpt.2.2.2.1
    have hloc : accessLoc L g t a =
        .ok ⟨.local, g, (add64 (lb L 96) (shl64 (m64 it.val) 2)).toNat⟩ := by
      rw [accessLoc_local_reg has (by rw [haddr]) (readBits_of_reg hloc_reg)]
      simp [haddr, wrapAddr, add64, r64, Core.truncBits_64]
    have hal : (add64 (lb L 96) (shl64 (m64 it.val) 2)).toNat % (a.elem.width / 8 * a.vec) = 0 := by
      rw [helem, hvec]; dsimp only [DType.width]
      have hlb := hp.localMemory.1
      have h0 : (shl64 (BitVec.ofInt 64 0) 2).toNat = 0 := by decide
      have h1 : (shl64 (BitVec.ofInt 64 1) 2).toNat = 4 := by decide
      fin_cases it
      · simp only [Nat.cast_zero, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h0]; omega
      · simp only [Nat.cast_one, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h1]; omega
    have htmpl := tmpl_load_local_ext (A := Assumptions.all) hck hck has
      hrule hak hsem hnc hloc
      (by rw [hhints, hvec, helem]; decide) (by simp [helem, DType.width]) hal
    rw [htmpl] at hf
    obtain ⟨bs, -, he, ho⟩ := hf
    simp only [afterAccessLoad, hsub, hacc, helem, hext, hreg_a, DType.width,
      List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte,
      Option.some.injEq] at ho
    cases hreb : rebuild 3 bs with
    | error err =>
      simp only [hreb, bind, Except.bind] at ho
      subst ho
      exact PostS.fault (by simp [code, succ, he, hreb]) rfl
    | ok val =>
      simp only [hreb, bind, Except.bind] at ho
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hext_eq : extendLoaded (.sign 64) 32 (Value.bits 32 x) = .ok (w64 (sx32 x)) := by
            simp [extendLoaded, MemExt.extendBits, sx32, w64, pure, Except.pure,
              Core.truncBits_64, Value.bitPattern]
          rw [hext_eq] at ho
          have hu_eq : u = PTX.next (setReg t (dstRegAt (ptPPc (pk per half))) (w64 (sx32 x))) := by
            rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tfault⟩
            simp only at hsub hacc; have hft := hat.2.1; simp only at hft; subst hsub hacc hft
            simpa [setRegs, setReg, PTX.next] using ho
          subst hu_eq
          let dP := dstRegAt (ptPPc (pk per half))
          let t0 := PTX.next (setReg t dP (w64 (sx32 x)))
          let t1 := PTX.next (setReg t0 dA (w64 (add64 (lb L 64) (shl64 (m64 it.val) 2))))
          let insA : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some dA],
            [.reg rLb, .reg rA]⟩⟩
          have htbl : checkCodeTable kernel [(ptPPc (pk per half) + 1, insA)] :=
            checkCodeTable_cons (s01_code hadd) checkCodeTable_nil
          have ht0_lb : t0.regs rLb = some (w64 (lb L 64)) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr0.1.1.1.1.1
              (by rw [hrLb]; decide +kernel))]
            rw [hrLb]; simpa [lb, b64, w64] using hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
          have ht0_a : t0.regs rA = some (w64 (shl64 (m64 it.val) 2)) := by
            rw [next_regs, setReg_regs_ne (by rw [hrA]; exact hfr0.1.1.2.symm), hrA]
            exact hpt.2.2.1
          have hlt' : ptPPc (pk per half) + 2 < 1907 := of_decide_eq_true hlt
          have hexec : execPath Assumptions.all L g [(ptPPc (pk per half) + 1, insA)] t0 =
              some t1 :=
            execPath_one_local (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
              rfl rfl (by omega) (execLocal_add_s64 ht0_lb ht0_a)
          have hwr : ∀ r, r ≠ dP → r ≠ dA → t1.regs r = t.regs r := fun r h1 h2 => by
            simp only [t1, t0, next_regs, setReg_regs_ne h2, setReg_regs_ne h1]
          have hfix : ∀ r ∈ packetFixedRegs, t1.regs r = t.regs r := fun r hr =>
            hwr r (p72_ne_of_mem hfr0.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr1.1.1.1.1.1 hr)
          have hsz : half → ∀ j : Fin 16,
              t1.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
              t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
            intro hh j
            have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
            have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
            simp only [hodd, ↓reduceIte, hpk_eq] at hfr0 hfr1
            have h0 := List.all_eq_true.mp hfr0.2 j (List.mem_finRange _)
            have h1 := List.all_eq_true.mp hfr1.2 j (List.mem_finRange _)
            simp only [bne_iff_ne] at h0 h1
            exact hwr _ h0.symm h1.symm
          have haux := ptAux_frame ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.2⟩ hfix hsz
          refine PostS.lands (d' := D.mk' (.ptR per half it) { v with lp := x })
            (by simp [code, succ, he, hreb, word32]) htbl ⟨t1, hexec, ?_, .inl rfl⟩
          refine ⟨by simp only [t1, t0, PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, by simp [t1, t0, PTX.next, setReg, hsub],
            by simp [t1, t0, PTX.next, setReg, hacc, accOf],
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
            haux.1, ?_, haux.2⟩
          refine ⟨(hwr _ hfr0.1.1.1.1.2.symm hfr1.1.1.1.1.2.symm).trans hpt.1,
            (hwr _ hfr0.1.1.1.2.symm hfr1.1.1.1.2.symm).trans hpt.2.1,
            (hwr _ hfr0.1.1.2.symm hfr1.1.1.2.symm).trans hpt.2.2.1,
            (hwr _ hfr0.1.2.symm hfr1.1.2.symm).trans hpt.2.2.2.1,
            fun _ => ⟨by
              rw [next_regs, setReg_regs_ne hdA_ne.symm, next_regs, setReg_regs_eq],
              by rw [← hdA, next_regs, setReg_regs_eq]⟩,
            fun h2 => by omega⟩
        · exact PostS.stop (by simp [code, succ, he, hreb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hreb, word32])
  · contradiction

private theorem ptR_chk :
    (List.finRange 6).all (fun k =>
      let b := ptPPc k.val
      let rPg := if k.val % 2 = 0 then dstRegAt 1 else dstRegAt 6
      let rRw := if k.val % 2 = 0 then dstRegAt 3 else dstRegAt 8
      let rBs := if k.val % 2 = 0 then dstRegAt 435 else dstRegAt 438
      let rDs := if k.val = 2 ∨ k.val = 4 then dstRegAt 21 else dstRegAt 20
      match s01Instr (b + 2), s01Instr (b + 3), s01Instr (b + 4), s01Instr (b + 5),
            s01Instr (b + 6), s01Instr (b + 7), s01Instr (b + 8) with
      | some ⟨none, .mem a⟩,
        some ⟨none, .int ⟨.mul .lo, .int .s 64, false, [some d1], [.reg r1a, .reg r1b]⟩⟩,
        some ⟨none, .int ⟨.mad .lo, .int .s 64, false, [some d2], [.reg r2a, .reg r2b, .reg r2c]⟩⟩,
        some ⟨none, .int ⟨.shl, .int .b 64, false, [some d3], [.reg r3a, .imm 1]⟩⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some d4], [.reg r4a, .reg r4b]⟩⟩,
        some ⟨none, .int ⟨.shl, .int .b 64, false, [some d5], [.reg r5a, .imm 3]⟩⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some d6], [.reg r6a, .reg r6b]⟩⟩ =>
        let dR := dstRegAt (b + 2)
        a.rule == some .threadAccess && a.kind == .load && a.space == some .local &&
        a.sem == .weak && a.nc == false &&
        a.elem == .int .s 32 && a.vec == 1 && a.ext == .sign 64 && a.hints == {} &&
        a.addr == ⟨.reg (dstRegAt (b + 1)) 64, 0⟩ && a.dsts.length == 1 &&
        a.regs.length == 1 &&
        r1a == rPg && r1b == dstRegAt b &&
        r2a == rRw && r2b == dR && r2c == d1 &&
        r3a == d2 && r4a == rBs && r4b == d3 && d4 == dstRegAt (b + 6) &&
        r5a == dstRegAt (b - 5) && r6a == rDs && r6b == d5 && d6 == dstRegAt (b + 8) &&
        decide (b + 9 < 1907) &&
        d1 != dR && d4 != dR && d5 != d4 && d6 != d4 && d6 != dR &&
        d2 != dR && d3 != dR && d5 != dR &&
        ([dR, d1, d2, d3, d4, d5, d6] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          r != dstRegAt (b - 5) && r != dstRegAt (b - 3) && r != dstRegAt (b - 2) &&
          r != dstRegAt (b - 1) && r != dstRegAt b && r != dstRegAt (b + 1) &&
          (if k.val % 2 = 1 then
            (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc (k.val - 1) j))
           else true))
      | _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

theorem stepAt_ptR {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {it : Fin 2} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ptR per half it, v, k⟩ := by
  have hok := List.all_eq_true.mp ptR_chk (pkFin per half) (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i a d1 r1a r1b d2 r2a r2b r2c d3 r3a d4 r4a r4b d5 r5a d6 r6a r6b
      hld hm1 hm2 hs1 ha1 hs2 ha2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
      List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrule, hak⟩, has⟩, hsem⟩, hnc⟩, helem⟩, hvec⟩, hext⟩,
      hhints⟩, haddr⟩, hdlen⟩, hrlen⟩, hr1a⟩, hr1b⟩, hr2a⟩, hr2b⟩, hr2c⟩, hr3a⟩, hr4a⟩, hr4b⟩,
      hd4⟩, hr5a⟩, hr6a⟩, hr6b⟩, hd6⟩, hlt⟩, hd1R⟩, hd4R⟩, hd54⟩, hd64⟩, hd6R⟩, hd2R⟩, hd3R⟩,
      hd5R⟩, ⟨hfrR, hfr1, hfr2, hfr3, hfr4, hfr5, hfr6⟩⟩ := hok
    simp only [pkFin] at haddr hr1a hr1b hr2a hr2b hr4a hd4 hr5a hr6a hd6 hlt hd1R hd4R hd54
    simp only [pkFin] at hd64 hd6R hd2R hd3R hd5R hfrR hfr1 hfr2 hfr3 hfr4 hfr5 hfr6
    have hck : kernel.code[(Site.ptR per half it).pc]? = some ⟨none, .mem a⟩ := s01_code hld
    have hreg_a : a.regs = [dstRegAt (ptPPc (pk per half) + 2)] := by
      cases hr : a.regs with
      | nil => simp [hr] at hrlen
      | cons d tl =>
        cases tl with
        | cons _ _ => simp [hr] at hrlen
        | nil =>
          have hd : dstRegAt (ptPPc (pk per half) + 2) = d := by
            unfold dstRegAt
            rw [show kernel.code[ptPPc (pk per half) + 2]? = some ⟨none, .mem a⟩ from hck]
            cases hd0 : a.dsts with
            | nil => simp [hd0] at hdlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hd0] at hdlen
              | nil =>
                cases x with
                | none => simp [MemAccess.regs, hd0] at hr
                | some r0 =>
                  simp [MemAccess.regs, hd0] at hr
                  simp [hd0, hr]
          rw [hd]
    refine sAt_of_post (hcode := hck) (by simp [Op.isLocal, hak, has]) rfl
      fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    have hpt := hat.2.2.2.2.2.2.1
    have hloc_reg : t.regs (dstRegAt (ptPPc (pk per half) + 1)) =
        some (w64 (add64 (lb L 64) (shl64 (m64 it.val) 2))) := (hpt.2.2.2.2.1 (by omega)).2
    have hloc : accessLoc L g t a =
        .ok ⟨.local, g, (add64 (lb L 64) (shl64 (m64 it.val) 2)).toNat⟩ := by
      rw [accessLoc_local_reg has (by rw [haddr]) (readBits_of_reg hloc_reg)]
      simp [haddr, wrapAddr, add64, r64, Core.truncBits_64]
    have hal : (add64 (lb L 64) (shl64 (m64 it.val) 2)).toNat % (a.elem.width / 8 * a.vec) = 0 := by
      rw [helem, hvec]; dsimp only [DType.width]
      have hlb := hp.localMemory.1
      have h0 : (shl64 (BitVec.ofInt 64 0) 2).toNat = 0 := by decide
      have h1 : (shl64 (BitVec.ofInt 64 1) 2).toNat = 4 := by decide
      fin_cases it
      · simp only [Nat.cast_zero, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h0]; omega
      · simp only [Nat.cast_one, add64, lb, r64, Core.truncBits_64,
          BitVec.toNat_add, BitVec.toNat_ofNat, h1]; omega
    have htmpl := tmpl_load_local_ext (A := Assumptions.all) hck hck has
      hrule hak hsem hnc hloc
      (by rw [hhints, hvec, helem]; decide) (by simp [helem, DType.width]) hal
    rw [htmpl] at hf
    obtain ⟨bs, -, he, ho⟩ := hf
    simp only [afterAccessLoad, hsub, hacc, helem, hext, hreg_a, DType.width,
      List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte,
      Option.some.injEq] at ho
    cases hreb : rebuild 3 bs with
    | error err =>
      simp only [hreb, bind, Except.bind] at ho
      subst ho
      exact PostS.fault (by simp [code, succ, he, hreb]) rfl
    | ok val =>
      simp only [hreb, bind, Except.bind] at ho
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          have hext_eq : extendLoaded (.sign 64) 32 (Value.bits 32 x) = .ok (w64 (sx32 x)) := by
            simp [extendLoaded, MemExt.extendBits, sx32, w64, pure, Except.pure,
              Core.truncBits_64, Value.bitPattern]
          rw [hext_eq] at ho
          have hu_eq :
              u = PTX.next (setReg t (dstRegAt (ptPPc (pk per half) + 2)) (w64 (sx32 x))) := by
            rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tfault⟩
            simp only at hsub hacc; have hft := hat.2.1; simp only at hft; subst hsub hacc hft
            simpa [setRegs, setReg, PTX.next] using ho
          subst hu_eq
          let b := ptPPc (pk per half)
          let dR := dstRegAt (b + 2)
          let lay := if pk per half % 2 = 0 then p.kLayout else p.vLayout
          let base := if pk per half % 2 = 0 then v.su.rd12 else v.su.rd13
          let dst := if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0
          let v1 := mul64 (BitVec.ofNat 64 lay.pageStride) (sx32 v.lp)
          let v2 := mad64 (BitVec.ofNat 64 lay.rowStride) (sx32 x) v1
          let v3 := shl64 v2 1
          let v4 := add64 base v3
          let v5 := shl64 (m64 it.val) 3
          let v6 := add64 dst v5
          let t0 := PTX.next (setReg t dR (w64 (sx32 x)))
          let t1 := PTX.next (setReg t0 d1 (w64 v1))
          let t2 := PTX.next (setReg t1 d2 (w64 v2))
          let t3 := PTX.next (setReg t2 d3 (w64 v3))
          let t4 := PTX.next (setReg t3 d4 (w64 v4))
          let t5 := PTX.next (setReg t4 d5 (w64 v5))
          let t6 := PTX.next (setReg t5 d6 (w64 v6))
          let i1 : Instr := ⟨none, .int ⟨.mul .lo, .int .s 64, false, [some d1],
            [.reg r1a, .reg r1b]⟩⟩
          let i2 : Instr := ⟨none, .int ⟨.mad .lo, .int .s 64, false, [some d2],
            [.reg r2a, .reg r2b, .reg r2c]⟩⟩
          let i3 : Instr := ⟨none, .int ⟨.shl, .int .b 64, false, [some d3], [.reg r3a, .imm 1]⟩⟩
          let i4 : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some d4],
            [.reg r4a, .reg r4b]⟩⟩
          let i5 : Instr := ⟨none, .int ⟨.shl, .int .b 64, false, [some d5], [.reg r5a, .imm 3]⟩⟩
          let i6 : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some d6],
            [.reg r6a, .reg r6b]⟩⟩
          have htbl : checkCodeTable kernel
              [(b + 3, i1), (b + 4, i2), (b + 5, i3), (b + 6, i4), (b + 7, i5), (b + 8, i6)] :=
            checkCodeTable_cons (s01_code hm1)
              (checkCodeTable_cons (s01_code hm2)
                (checkCodeTable_cons (s01_code hs1)
                  (checkCodeTable_cons (s01_code ha1)
                    (checkCodeTable_cons (s01_code hs2)
                      (checkCodeTable_cons (s01_code ha2) checkCodeTable_nil)))))
          have hr1a_mem : r1a ∈ packetFixedRegs := by
            rw [hr1a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hr2a_mem : r2a ∈ packetFixedRegs := by
            rw [hr2a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hr4a_mem : r4a ∈ packetFixedRegs := by
            rw [hr4a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hr6a_mem : r6a ∈ packetFixedRegs := by
            rw [hr6a]; exact p72_ite_mem (by decide +kernel) (by decide +kernel)
          have hlt' : b + 9 < 1907 := of_decide_eq_true hlt
          have ht0_1a : t0.regs r1a = some (w64 (BitVec.ofNat 64 lay.pageStride)) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr1a_mem), hr1a]
            by_cases hc : pk per half % 2 = 0
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht0_1b : t0.regs r1b = some (w64 (sx32 v.lp)) := by
            rw [next_regs, setReg_regs_ne (by rw [hr1b]; exact hfrR.1.1.2.symm), hr1b]
            exact (hpt.2.2.2.2.1 (by omega)).1
          have ht1_2a : t1.regs r2a = some (w64 (BitVec.ofNat 64 lay.rowStride)) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr2a_mem),
              next_regs, setReg_regs_ne
              (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr2a_mem), hr2a]
            by_cases hc : pk per half % 2 = 0
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            · simp only [lay, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have ht1_2b : t1.regs r2b = some (w64 (sx32 x)) := by
            rw [hr2b, next_regs, setReg_regs_ne hd1R.symm, next_regs, setReg_regs_eq]
          have ht1_2c : t1.regs r2c = some (w64 v1) := by
            rw [hr2c, next_regs, setReg_regs_eq]
          have ht2_3a : t2.regs r3a = some (w64 v2) := by
            rw [hr3a, next_regs, setReg_regs_eq]
          have ht3_4a : t3.regs r4a = some (w64 base) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr3.1.1.1.1.1.1.1 hr4a_mem),
              next_regs, setReg_regs_ne
              (p72_ne_of_mem hfr2.1.1.1.1.1.1.1 hr4a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr4a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr4a_mem), hr4a]
            by_cases hc : pk per half % 2 = 0
            · simp only [base, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.2.1.2.2.2.2.2.2.1
            · simp only [base, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
          have ht3_4b : t3.regs r4b = some (w64 v3) := by
            rw [hr4b, next_regs, setReg_regs_eq]
          have ht4_5a : t4.regs r5a = some (w64 (m64 it.val)) := by
            rw [hr5a, next_regs, setReg_regs_ne hfr4.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfr3.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfr2.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfr1.1.1.1.1.1.1.2.symm,
              next_regs, setReg_regs_ne hfrR.1.1.1.1.1.1.2.symm]
            exact hpt.1
          have ht5_6a : t5.regs r6a = some (w64 dst) := by
            rw [next_regs, setReg_regs_ne (p72_ne_of_mem hfr5.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr4.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr3.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr2.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr6a_mem),
              next_regs, setReg_regs_ne (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr6a_mem), hr6a]
            by_cases hc : pk per half = 2 ∨ pk per half = 4
            · simp only [dst, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
            · simp only [dst, hc, ↓reduceIte]
              simpa [lb, b64, w64] using
                hat.2.2.2.2.1.2.2.2.2.2.2.2.2.1
          have ht5_6b : t5.regs r6b = some (w64 v5) := by
            rw [hr6b, next_regs, setReg_regs_eq]
          have hexec : execPath Assumptions.all L g
              [(b + 3, i1), (b + 4, i2), (b + 5, i3), (b + 6, i4), (b + 7, i5), (b + 8, i6)] t0 =
              some t6 :=
            execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
              rfl rfl (by omega) (execLocal_mul_lo_s64 ht0_1a ht0_1b)
              (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
                rfl rfl (by omega) (execLocal_mad_lo_s64 ht1_2a ht1_2b ht1_2c)
                (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1, Site.pc])
                  hat.2.1 rfl rfl (by omega) (execLocal_shl_b64 (n := 1) ht2_3a)
                  (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1,
                    Site.pc]) hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht3_4a ht3_4b)
                    (execPath_cons_local (by simp [t0, b, PTX.next, setReg, hat.1,
                      Site.pc]) hat.2.1 rfl rfl (by omega) (execLocal_shl_b64 (n := 3) ht4_5a)
                      (execPath_one_local (by simp [t0, b, PTX.next, setReg,
                        hat.1, Site.pc]) hat.2.1 rfl rfl (by omega)
                        (execLocal_add_s64 ht5_6a ht5_6b))))))
          have hwr : ∀ r, r ≠ dR → r ≠ d1 → r ≠ d2 → r ≠ d3 → r ≠ d4 → r ≠ d5 → r ≠ d6 →
              t6.regs r = t.regs r := fun r h0 h1 h2 h3 h4 h5 h6 => by
            simp only [t6, t5, t4, t3, t2, t1, t0, next_regs, setReg_regs_ne h6, setReg_regs_ne h5,
              setReg_regs_ne h4, setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1,
              setReg_regs_ne h0]
          have hfix : ∀ r ∈ packetFixedRegs, t6.regs r = t.regs r := fun r hr =>
            hwr r (p72_ne_of_mem hfrR.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr1.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr2.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr3.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr4.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr5.1.1.1.1.1.1.1 hr)
              (p72_ne_of_mem hfr6.1.1.1.1.1.1.1 hr)
          have hsz : half → ∀ j : Fin 16,
              t6.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
              t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
            intro hh j
            have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
            have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
            simp only [hodd, ↓reduceIte, hpk_eq] at hfrR hfr1 hfr2 hfr3 hfr4 hfr5 hfr6
            have h0 := List.all_eq_true.mp hfrR.2 j (List.mem_finRange _)
            have h1 := List.all_eq_true.mp hfr1.2 j (List.mem_finRange _)
            have h2 := List.all_eq_true.mp hfr2.2 j (List.mem_finRange _)
            have h3 := List.all_eq_true.mp hfr3.2 j (List.mem_finRange _)
            have h4 := List.all_eq_true.mp hfr4.2 j (List.mem_finRange _)
            have h5 := List.all_eq_true.mp hfr5.2 j (List.mem_finRange _)
            have h6 := List.all_eq_true.mp hfr6.2 j (List.mem_finRange _)
            simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5 h6
            exact hwr _ h0.symm h1.symm h2.symm h3.symm h4.symm h5.symm h6.symm
          have haux := ptAux_frame ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.2⟩ hfix hsz
          refine PostS.lands (d' := D.mk' (.ptS per half it) { v with lr := x })
            (by simp [code, succ, he, hreb, word32]) htbl ⟨t6, hexec, ?_, .inl rfl⟩
          refine ⟨by simp only [t6, t5, t4, t3, t2, t1, t0, PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, by simp [t6, t5, t4, t3, t2, t1, t0, PTX.next, setReg, hsub],
            by simp [t6, t5, t4, t3, t2, t1, t0, PTX.next, setReg, hacc, accOf],
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
            haux.1, ?_, haux.2⟩
          refine ⟨(hwr _ hfrR.1.1.1.1.1.1.2.symm hfr1.1.1.1.1.1.1.2.symm hfr2.1.1.1.1.1.1.2.symm
              hfr3.1.1.1.1.1.1.2.symm hfr4.1.1.1.1.1.1.2.symm hfr5.1.1.1.1.1.1.2.symm
              hfr6.1.1.1.1.1.1.2.symm).trans hpt.1,
            (hwr _ hfrR.1.1.1.1.1.2.symm hfr1.1.1.1.1.1.2.symm hfr2.1.1.1.1.1.2.symm
              hfr3.1.1.1.1.1.2.symm hfr4.1.1.1.1.1.2.symm hfr5.1.1.1.1.1.2.symm
              hfr6.1.1.1.1.1.2.symm).trans hpt.2.1,
            (hwr _ hfrR.1.1.1.1.2.symm hfr1.1.1.1.1.2.symm hfr2.1.1.1.1.2.symm hfr3.1.1.1.1.2.symm
              hfr4.1.1.1.1.2.symm hfr5.1.1.1.1.2.symm hfr6.1.1.1.1.2.symm).trans hpt.2.2.1,
            (hwr _ hfrR.1.1.1.2.symm hfr1.1.1.1.2.symm hfr2.1.1.1.2.symm hfr3.1.1.1.2.symm
              hfr4.1.1.1.2.symm hfr5.1.1.1.2.symm hfr6.1.1.1.2.symm).trans hpt.2.2.2.1,
            fun _ => ⟨(hwr _ hfrR.1.1.2.symm hfr1.1.1.2.symm hfr2.1.1.2.symm hfr3.1.1.2.symm
                hfr4.1.1.2.symm hfr5.1.1.2.symm hfr6.1.1.2.symm).trans (hpt.2.2.2.2.1 (by omega)).1,
              (hwr _ hfrR.1.2.symm hfr1.1.2.symm hfr2.1.2.symm hfr3.1.2.symm hfr4.1.2.symm
                hfr5.1.2.symm hfr6.1.2.symm).trans (hpt.2.2.2.2.1 (by omega)).2⟩,
            fun _ => ⟨by
              simp only [t6, t5, t4, t3, t2, t1, t0, next_regs, setReg_regs_ne hd6R.symm,
                setReg_regs_ne hd5R.symm, setReg_regs_ne hd4R.symm, setReg_regs_ne hd3R.symm,
                setReg_regs_ne hd2R.symm, setReg_regs_ne hd1R.symm]
              exact setReg_regs_eq,
              by
                rw [← hd4]
                simp only [t6, t5, t4, next_regs, setReg_regs_ne hd64.symm,
                  setReg_regs_ne hd54.symm, setReg_regs_eq]
                rfl,
              by rw [← hd6]; exact setReg_regs_eq⟩⟩
        · exact PostS.stop (by simp [code, succ, he, hreb, word32, hbw])
      | _ => exact PostS.stop (by simp [code, succ, he, hreb, word32])
  · contradiction

private theorem slot_chk :
    (List.finRange 6).all (fun k =>
      let sp := slotPc k.val
      let b := ptPPc k.val
      match s01Instr sp, s01Instr (sp + 1), s01Instr (sp + 2), s01Instr (sp + 3),
            s01Instr (sp + 4), s01Instr (sp + 5), s01Instr (sp + 6), s01Instr (sp + 7) with
      | some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩,
        some ⟨some (pB, false), .bra tgt1 true⟩,
        some ⟨none, .bra tgt2 true⟩,
        some ⟨none, .move ⟨.scalar, .int .b 64, [some dIt], [.imm 0]⟩⟩,
        some ⟨none, .move ⟨.scalar, .pred, [some dTmp], [.imm (-1)]⟩⟩,
        some ⟨none, .move ⟨.scalar, .pred, [some dPr], [.reg rTmp]⟩⟩,
        some ⟨none, .int ⟨.shl, .int .b 64, false, [some dA], [.reg rIt, .imm 2]⟩⟩,
        some ⟨none, .int ⟨.add, .int .s 64, false, [some dAd], [.reg rLb, .reg rA]⟩⟩ =>
        b == sp + 8 && pB == pOk && tgt1 == sp + 3 && tgt2 == sp &&
        rAd == mbarAddrAt sp && rPr == mbarParAt sp &&
        rTmp == dTmp && rIt == dIt && rLb == dstRegAt 23 && rA == dA &&
        dIt == dstRegAt (b - 5) && dPr == dstRegAt (b - 3) &&
        dA == dstRegAt (b - 2) && dAd == dstRegAt (b - 1) &&
        decide (b < 1907) &&
        pOk != rAd && pOk != rPr &&
        dTmp != dIt && dPr != dIt && dA != dIt && dAd != dIt &&
        dA != dPr && dAd != dPr && dAd != dA &&
        ([pOk, dIt, dTmp, dPr, dA, dAd] : List Nat).all (fun r =>
          !packetFixedRegs.contains r &&
          (if k.val % 2 = 1 then
            (List.finRange 16).all (fun j => r != cpAsyncSzAt (cpPc (k.val - 1) j))
           else true))
      | _, _, _, _, _, _, _, _ => false) = true := by
  decide +kernel

theorem stepAt_slot {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {per : Per} {half : Bool} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.slot per half, v, k⟩ := by
  have hok := List.all_eq_true.mp slot_chk (pkFin per half) (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i pOk rAd rPr pB tgt1 tgt2 dIt dTmp dPr rTmp dA rIt dAd rLb rA
      hmb hb1 hb2 hm1 hm2 hm3 hs1 ha1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
      List.all_cons, List.all_nil, Bool.and_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_eq, hpB⟩, htgt1⟩, htgt2⟩, hrAd⟩, hrPr⟩, hrTmp⟩, hrIt⟩,
      hrLb⟩, hrA⟩, hdIt⟩, hdPr⟩, hdA⟩, hdAd⟩, hlt⟩, hpAd⟩, hpPr⟩, hdTI⟩, hdPI⟩, hdAI⟩, hdAdI⟩,
      hdAP⟩, hdAdP⟩, hdAdA⟩, ⟨hfrP, hfrI, hfrT, hfrPr, hfrA, hfrAd⟩⟩ := hok
    simp only [pkFin] at hb_eq htgt1 htgt2 hrAd hrPr hdIt hdPr hdA hdAd hlt
    have hck : kernel.code[(Site.slot per half).pc]? =
        some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩ := s01_code hmb
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    have hsb : (sbW L).toNat % 8 = 0 := sbW_mod8 hp.shared.1
    have hbar_par : ∃ addr parW,
        mbarLoc L g t rAd 0 = .ok (smLoc L g addr 0) ∧
        readBits L g t 32 (.reg rPr) = .ok (truncBits 32 parW) := by
      cases per <;> cases half
      · obtain ⟨ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (sbW L) 56, i32 1, mbarLoc_mod8 (by rw [hrAd]; exact ha)
          (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
      · obtain ⟨-, -, -, ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (sbW L) 64, i32 1, mbarLoc_mod8 (by rw [hrAd]; exact ha)
          (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
      · obtain ⟨hw, -, ha⟩ := hat.2.2.2.2.2.2
        have hpr_eq : rPr = dstRegAt 374 := by
          rw [hrPr]; change mbarParAt (slotPc 2) = dstRegAt 374; decide +kernel
        refine ⟨addi (add32 (sbW L) (shl v.slot 3)) 56, v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 v.slot)) (by decide))
              (by decide)),
          readBits_of_reg (by rw [hpr_eq]; exact hw.2.2.2.1.2)⟩
      · obtain ⟨-, -, -, -, ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56, npar v.slot v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
      · obtain ⟨hs, -, ha⟩ := hat.2.2.2.2.2.2
        have hpr_eq : rPr = dstRegAt 374 := by
          rw [hrPr]; change mbarParAt (slotPc 4) = dstRegAt 374; decide +kernel
        refine ⟨addi (add32 (sbW L) (shl v.slot 3)) 56, v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 v.slot)) (by decide))
              (by decide)),
          readBits_of_reg (by rw [hpr_eq]; exact hs.2.1.2)⟩
      · obtain ⟨-, -, -, -, -, ha, hpr⟩ := hat.2.2.2.2.2.2
        refine ⟨addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56, npar v.slot v.par,
          mbarLoc_mod8 (by rw [hrAd]; exact ha)
            (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
          readBits_of_reg (by rw [hrPr]; exact hpr)⟩
    obtain ⟨addr, parW, hml, hqp⟩ := hbar_par
    obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hck hck hml hqp hf
    obtain rfl := Option.some.inj ho.symm
    let sp := slotPc (pk per half)
    let b := ptPPc (pk per half)
    let t0 := PTX.next (setReg t pOk (.pred ok))
    let iB1 : Instr := ⟨some (pB, false), .bra tgt1 true⟩
    let iB2 : Instr := ⟨none, .bra tgt2 true⟩
    have hlt' : b < 1907 := of_decide_eq_true hlt
    have hlt_sp : sp + 8 < 1907 := by dsimp only [sp, b] at hb_eq hlt' ⊢; omega
    cases ok
    · -- ok = false: spin back to slotPc
      have htbl : checkCodeTable kernel [(sp + 1, iB1), (sp + 2, iB2)] :=
        checkCodeTable_cons (s01_code hb1) (checkCodeTable_cons (s01_code hb2) checkCodeTable_nil)
      have hgd1 : guardHolds t0 iB1.guard = .ok false := by
        simp [iB1, guardHolds, readReg, t0, next_regs, hpB, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have hexec : execPath Assumptions.all L g [(sp + 1, iB1), (sp + 2, iB2)] t0 =
          some { PTX.next t0 with pc := sp } :=
        execPath_cons_guard_false (by simp [t0, sp, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
          (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc]) hgd1 (by
            have h := execPath_one_bra_taken (L := L) (g := g) (pc := sp + 2) (tgt := tgt2)
              (gd := none) (u := true) (t := PTX.next t0)
              (by simp [t0, sp, PTX.next, setReg, hat.1, Site.pc]) hat.2.1 (by omega)
              (by simp [guardHolds, pure, Except.pure])
            simpa [iB2, htgt2] using h)
      have hfix : ∀ r ∈ packetFixedRegs, ({ PTX.next t0 with pc := sp }).regs r = t.regs r := by
        intro r hr
        have hne : r ≠ pOk := fun h => not_mem_of_contains_false hfrP.1 (by rw [← h]; exact hr)
        simp only [t0, next_regs, setReg_regs_ne hne]
      refine PostS.lands (d' := D.mk' (.slot per half) v)
        (by simp [code, succ, he, hk0]) htbl ⟨{ PTX.next t0 with pc := sp }, hexec, ?_, .inl rfl⟩
      refine ⟨by simp [Site.pc, sp], by simp [t0, PTX.next, setReg, hat.2.1],
        by simp [t0, PTX.next, setReg, hsub],
        by simp [t0, PTX.next, setReg, hacc, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
        setupRegs_frame hat.2.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])), ?_⟩
      have hsz_p : half → ∀ j : Fin 16,
          ({ PTX.next t0 with pc := sp }).regs (cpAsyncSzAt (cpPc (pk per false) j)) =
          t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
        intro hh j
        have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
        have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
        simp only [pkFin, hodd, ↓reduceIte, hpk_eq] at hfrP
        have h0 := List.all_eq_true.mp hfrP.2 j (List.mem_finRange _)
        simp only [bne_iff_ne] at h0
        simp only [t0, next_regs, setReg_regs_ne h0.symm]
      have hne_ad : mbarAddrAt (slotPc (pk per half)) ≠ pOk := by rw [← hrAd]; exact hpAd.symm
      have hne_pr : mbarParAt (slotPc (pk per half)) ≠ pOk := by rw [← hrPr]; exact hpPr.symm
      cases per <;> cases half
      · obtain ⟨ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
      · obtain ⟨hsz0, h538, h675, ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨szReady_frame hsz0 (fun j _ => hsz_p rfl j),
          (hfix _ (by simp [packetFixedRegs])).trans h538,
          (hfix _ (by simp [packetFixedRegs])).trans h675,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
      · obtain ⟨hw, h958, ha⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad
        exact ⟨warmRegs_frame hw hfix, (hfix _ (by simp [packetFixedRegs])).trans h958,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha]⟩
      · obtain ⟨hw, hsz2, h1140, h1204, ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨warmRegs_frame hw hfix, szReady_frame hsz2 (fun j _ => hsz_p rfl j),
          (hfix _ (by simp [packetFixedRegs])).trans h1140,
          (hfix _ (by simp [packetFixedRegs])).trans h1204,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
      · obtain ⟨hs, h1428, ha⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad
        exact ⟨steadyRegs_frame hs hfix, (hfix _ (by simp [packetFixedRegs])).trans h1428,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha]⟩
      · obtain ⟨hs, hsz4, hrow, h1605, h1609, ha, hpr⟩ := hat.2.2.2.2.2.2
        simp only [pk] at hne_ad hne_pr
        exact ⟨steadyRegs_frame hs hfix, szReady_frame hsz4 (fun j _ => hsz_p rfl j),
          steadyRowRegs_frame hrow hfix,
          (hfix _ (by simp [packetFixedRegs])).trans h1605,
          (hfix _ (by simp [packetFixedRegs])).trans h1609,
          by simp [t0, next_regs, setReg_regs_ne hne_ad, ha],
          by simp [t0, next_regs, setReg_regs_ne hne_pr, hpr]⟩
    · -- ok = true: branch to sp+3 and enter ptP 0
      let iM1 : Instr := ⟨none, .move ⟨.scalar, .int .b 64, [some dIt], [.imm 0]⟩⟩
      let iM2 : Instr := ⟨none, .move ⟨.scalar, .pred, [some dTmp], [.imm (-1)]⟩⟩
      let iM3 : Instr := ⟨none, .move ⟨.scalar, .pred, [some dPr], [.reg rTmp]⟩⟩
      let iS1 : Instr := ⟨none, .int ⟨.shl, .int .b 64, false, [some dA], [.reg rIt, .imm 2]⟩⟩
      let iA1 : Instr := ⟨none, .int ⟨.add, .int .s 64, false, [some dAd], [.reg rLb, .reg rA]⟩⟩
      have htbl : checkCodeTable kernel
          [(sp + 1, iB1), (sp + 3, iM1), (sp + 4, iM2), (sp + 5, iM3),
           (sp + 6, iS1), (sp + 7, iA1)] :=
        checkCodeTable_cons (s01_code hb1)
          (checkCodeTable_cons (s01_code hm1)
            (checkCodeTable_cons (s01_code hm2)
              (checkCodeTable_cons (s01_code hm3)
                (checkCodeTable_cons (s01_code hs1)
                  (checkCodeTable_cons (s01_code ha1) checkCodeTable_nil)))))
      let tb := { t0 with pc := sp + 3 }
      let t1 := PTX.next (setReg tb dIt (w64 (m64 0)))
      let t2 := PTX.next (setReg t1 dTmp (.pred true))
      let t3 := PTX.next (setReg t2 dPr (.pred true))
      let t4 := PTX.next (setReg t3 dA (w64 (shl64 (m64 0) 2)))
      let t5 := PTX.next (setReg t4 dAd (w64 (add64 (lb L 96) (shl64 (m64 0) 2))))
      have hgd1 : guardHolds t0 iB1.guard = .ok true := by
        simp [iB1, guardHolds, readReg, t0, next_regs, hpB, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have ht2_tmp : t2.regs rTmp = some (.pred true) := by
        rw [hrTmp, next_regs, setReg_regs_eq]
      have ht3_it : t3.regs rIt = some (w64 (m64 0)) := by
        simp only [t3, t2, t1, hrIt, next_regs, setReg_regs_ne hdPI.symm,
          setReg_regs_ne hdTI.symm, setReg_regs_eq]
      have hwr : ∀ r, r ≠ pOk → r ≠ dIt → r ≠ dTmp → r ≠ dPr → r ≠ dA → r ≠ dAd →
          t5.regs r = t.regs r := fun r h0 h1 h2 h3 h4 h5 => by
        simp only [t5, t4, t3, t2, t1, tb, t0, next_regs, setReg_regs_ne h5, setReg_regs_ne h4,
          setReg_regs_ne h3, setReg_regs_ne h2, setReg_regs_ne h1, setReg_regs_ne h0]
      have ht4_lb : t4.regs rLb = some (w64 (lb L 96)) := by
        have hmem : rLb ∈ packetFixedRegs := by rw [hrLb]; decide +kernel
        have hnA : rLb ≠ dA := p72_ne_of_mem hfrA.1 hmem
        have hnPr : rLb ≠ dPr := p72_ne_of_mem hfrPr.1 hmem
        have hnT : rLb ≠ dTmp := p72_ne_of_mem hfrT.1 hmem
        have hnI : rLb ≠ dIt := p72_ne_of_mem hfrI.1 hmem
        have hnP : rLb ≠ pOk := p72_ne_of_mem hfrP.1 hmem
        rw [show t4.regs rLb = t.regs rLb from by
          simp only [t4, t3, t2, t1, tb, t0, next_regs, setReg_regs_ne hnA, setReg_regs_ne hnPr,
            setReg_regs_ne hnT, setReg_regs_ne hnI, setReg_regs_ne hnP], hrLb]
        simpa [lb, b64, w64, Core.truncBits_64] using hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
      have ht4_a : t4.regs rA = some (w64 (shl64 (m64 0) 2)) := by
        rw [hrA, next_regs, setReg_regs_eq]
      have hexec : execPath Assumptions.all L g
          [(sp + 1, iB1), (sp + 3, iM1), (sp + 4, iM2), (sp + 5, iM3),
           (sp + 6, iS1), (sp + 7, iA1)] t0 = some t5 :=
        execPath_cons_bra_taken (by simp [t0, sp, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
          (by omega) hgd1 (by
            rw [htgt1]
            exact execPath_cons_local (t := tb) rfl hat.2.1 rfl rfl (by omega) execLocal_mov_b64_imm
              (execPath_cons_local (t := t1) (by simp only [t1, tb, PTX.next, setReg])
                hat.2.1 rfl rfl (by omega)
                (by simpa [decide_eq_true (show (-1 : Int) ≠ 0 by decide)] using
                  (execLocal_mov_pred_imm (L := L) (g := g) (d := dTmp) (n := -1) (t := t1)))
                (execPath_cons_local (t := t2) (by simp only [t2, t1, tb, PTX.next, setReg])
                  hat.2.1 rfl rfl (by omega) (execLocal_mov_pred_reg ht2_tmp)
                  (execPath_cons_local (t := t3)
                    (by simp only [t3, t2, t1, tb, PTX.next, setReg])
                    hat.2.1 rfl rfl (by omega) (execLocal_shl_b64 (n := 2) ht3_it)
                    (execPath_one_local (t := t4)
                      (by simp only [t4, t3, t2, t1, tb, PTX.next, setReg])
                      hat.2.1 rfl rfl (by omega) (execLocal_add_s64 ht4_lb ht4_a))))))
      have hfix : ∀ r ∈ packetFixedRegs, t5.regs r = t.regs r := fun r hr =>
        hwr r (fun h => not_mem_of_contains_false hfrP.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrI.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrT.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrPr.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrA.1 (h ▸ hr))
          (fun h => not_mem_of_contains_false hfrAd.1 (h ▸ hr))
      have hsz_p : half → ∀ j : Fin 16,
          t5.regs (cpAsyncSzAt (cpPc (pk per false) j)) =
          t.regs (cpAsyncSzAt (cpPc (pk per false) j)) := by
        intro hh j
        have hodd : pk per half % 2 = 1 := by cases per <;> simp [pk, hh]
        have hpk_eq : pk per half - 1 = pk per false := by cases per <;> simp [pk, hh]
        simp only [pkFin, hodd, ↓reduceIte, hpk_eq] at hfrP hfrI hfrT hfrPr hfrA hfrAd
        have h0 := List.all_eq_true.mp hfrP.2 j (List.mem_finRange _)
        have h1 := List.all_eq_true.mp hfrI.2 j (List.mem_finRange _)
        have h2 := List.all_eq_true.mp hfrT.2 j (List.mem_finRange _)
        have h3 := List.all_eq_true.mp hfrPr.2 j (List.mem_finRange _)
        have h4 := List.all_eq_true.mp hfrA.2 j (List.mem_finRange _)
        have h5 := List.all_eq_true.mp hfrAd.2 j (List.mem_finRange _)
        simp only [bne_iff_ne] at h0 h1 h2 h3 h4 h5
        exact hwr _ h0.symm h1.symm h2.symm h3.symm h4.symm h5.symm
      refine PostS.lands (d' := D.mk' (.ptP per half 0) v)
        (by simp [code, succ, he]) htbl ⟨t5, hexec, ?_, .inl rfl⟩
      refine ⟨by simp only [t5, t4, t3, t2, t1, tb, PTX.next, setReg, Site.pc]; omega,
        hat.2.1, by simp [t5, t4, t3, t2, t1, tb, t0, PTX.next, setReg, hsub],
        by simp [t5, t4, t3, t2, t1, tb, t0, PTX.next, setReg, hacc, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
        setupRegs_frame hat.2.2.2.2.2.1 (fun r hr => hfix r (by simp [packetFixedRegs, hr])),
        ?_, ?_⟩
      · refine ⟨by
            rw [← hdIt]
            simp only [t5, t4, t3, t2, t1, next_regs, setReg_regs_ne hdAdI.symm,
              setReg_regs_ne hdAI.symm, setReg_regs_ne hdPI.symm, setReg_regs_ne hdTI.symm,
              setReg_regs_eq]; rfl,
          by
            rw [← hdPr]
            simp only [t5, t4, t3, next_regs, setReg_regs_ne hdAdP.symm, setReg_regs_ne hdAP.symm,
              setReg_regs_eq]; rfl,
          by
            rw [← hdA]
            simp only [t5, t4, next_regs, setReg_regs_ne hdAdA.symm, setReg_regs_eq]; rfl,
          by rw [← hdAd]; simp only [t5, next_regs, setReg_regs_eq]; rfl,
          fun h1 => by omega, fun h2 => by omega⟩
      · refine ⟨fun hh => by
            cases per
            · cases hh; exact szReady_frame hat.2.2.2.2.2.2.1 (fun j _ => hsz_p rfl j)
            · cases hh; exact szReady_frame hat.2.2.2.2.2.2.2.1 (fun j _ => hsz_p rfl j)
            · cases hh; exact szReady_frame hat.2.2.2.2.2.2.2.1 (fun j _ => hsz_p rfl j),
          fun ⟨hp', hh⟩ => by
            subst hp'; subst hh
            exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.1⟩,
          fun hw => by
            subst hw; cases half
            · exact warmRegs_frame hat.2.2.2.2.2.2.1 hfix
            · exact warmRegs_frame hat.2.2.2.2.2.2.1 hfix,
          fun ⟨hw, hnh⟩ => by
            subst hw; cases half
            · exact (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.1
            · exact (hnh rfl).elim,
          fun ⟨hw, hh⟩ => by
            subst hw; subst hh
            exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans (by
                rw [show dstRegAt 1142 = mbarParAt (slotPc 3) by decide +kernel]
                exact hat.2.2.2.2.2.2.2.2.2.2.2)⟩,
          fun hs => by
            subst hs; cases half
            · exact steadyRegs_frame hat.2.2.2.2.2.2.1 hfix
            · exact steadyRegs_frame hat.2.2.2.2.2.2.1 hfix,
          fun ⟨hs, hnh⟩ => by
            subst hs; cases half
            · exact (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.1
            · exact (hnh rfl).elim,
          fun ⟨hs, hh⟩ => by
            subst hs; subst hh
            exact ⟨(hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans hat.2.2.2.2.2.2.2.2.2.2.1,
              (hfix _ (by simp [packetFixedRegs])).trans (by
                rw [show dstRegAt 1607 = mbarParAt (slotPc 5) by decide +kernel]
                exact hat.2.2.2.2.2.2.2.2.2.2.2.2),
              steadyRowRegs_frame hat.2.2.2.2.2.2.2.2.1 hfix⟩⟩
  · contradiction

theorem stepAt_exit_site {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.exit, v, k⟩ := by
  have hex : kernel.code[9205]? = some ⟨none, .ret⟩ := by
    simpa [Cert.Shard6.pc_exit_0, Cert.Shard6.instr_exit_0] using Cert.Shard6.code_exit_0
  exact sAt_of_post (hcode := hex) rfl rfl fun {t e u} _ _ hf =>
    (site_ret_succ hex hex hf).elim


private theorem sA_min_3_32 : min 3 32 = 3 := rfl
private theorem sA_min_4_32 : min 4 32 = 4 := rfl
private theorem sA_min_5_32 : min 5 32 = 5 := rfl
private theorem sA_min_6_32 : min 6 32 = 6 := rfl
private theorem sA_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl


local macro "pcc_loader" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, w64, decide_true, decide_false, $ts,*]))

set_option hygiene false in
local macro "sT_fr" : tactic =>
  `(tactic| (simp only [List.map_cons, List.map_nil]; decide +kernel))

set_option hygiene false in
local macro "sT_h6" : tactic =>
  `(tactic| first
    | exact fun h => absurd h (by decide)
    | exact fun _ _ => (toRegsOver_of_fresh (by sT_fr)).trans (h6 rfl (by decide))
    | exact fun _ => (toRegsOver_of_fresh (by sT_fr)).trans (h6 rfl (by decide))
    | exact fun _ _ => by
        rw [show dstRegAt 1369 = 1143 by decide +kernel]
        simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, shl, r32, i32,
          ge_iff_le, warmRounds])

set_option hygiene false in
/-- The landing at a Bias group's copy: the map and the box coordinate registers. -/
local macro "sT_fin_c" pc:term "," r:num "," c0:num "," c1:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_,
      ⟨fun h => absurd h (by decide), fun _ _ => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · sT_h6
    · rw [show cpTensorMapAt $pc = $r by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 0 = $c0 by decide +kernel]
      first
        | rfl
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 1 = $c1 by decide +kernel]
      simp (config := { decide := true }) only [↓reduceIte]
      first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans hT.1
        | exact (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
        | rfl
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt $pc = $r + 1 by decide +kernel]
      rfl))

set_option hygiene false in
local macro "sT_v2" : tactic =>
  `(tactic| (
    simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    try simp [ptRow, rowsAt, row0, pgIdx, wideU2, wideU4, wide4, add64, mul64, shl64, sext,
      zext, add32, sub32, or32, andi, shl, shru, shrur, hiWord, r32, r64, i32, tidW, lb,
      mulWide, truncBits_idem]))


/-! #### `afterTail` from pc 1384 (end of TMA group 6) -/

private theorem sT_over_over (m1 m2 : List (Nat × Value)) (base : Nat → Option Value) :
    toRegsOver m2 (toRegsOver m1 base) = toRegsOver (m2 ++ m1) base := by
  funext r
  induction m2 with
  | nil => rfl
  | cons hd tl ih => simp only [toRegsOver, List.cons_append, ih]

set_option hygiene false in
local macro "sT_tail_pre" : tactic =>
  `(tactic| (
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := hsu
    simp only [SetupRegs, rSetup_eq] at hT
    apply Exists.intro; refine ⟨?_, ?_⟩))

private theorem sT_tail_down {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hb : scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    ∃ t', execPath Assumptions.all L g (Paths1.path_entry_305 ++ Paths1.path_entry_378)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.down .second)
        { v with rnd := warmRounds v, sc := { v.sc with w := i32 0 } }) t' := by
  have hp19 := sT_lParam19 hp
  have hc' : toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  have hb' : toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (laneOf L g))) := by
    simpa [scmp, compare, r32, paramW, laneW, truncBits_idem] using hb
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_378, List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h7181, hp19, hc', hb']
  · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_scan2 hsu (by sT_fr) rfl,
      fun _ => sT_ring_over h7179 h7180 (by sT_fr), rfl⟩

private theorem sT_tail_word {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hb : ¬ scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    ∃ t', execPath Assumptions.all L g
      (Paths1.path_entry_305 ++ Paths1.path_entry_378 ++ Paths1.path_entry_379)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.word .second) { v with rnd := warmRounds v }) t' := by
  have hp19 := sT_lParam19 hp
  have hc' : toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  have hb' : ¬ toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (laneOf L g))) := by
    simpa [scmp, compare, r32, paramW, laneW, truncBits_idem] using hb
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_378, Paths1.path_entry_379,
      List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h7181, hp19, hc', hb']
  · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_scan2 hsu (by sT_fr) rfl,
      fun _ => sT_ring_over h7179 h7180 (by sT_fr), ?_⟩
    show _ = _
    rw [sT_scanR.2.2.2.2]
    simp [toRegsOver, addrU, laneW, r32, i32, truncBits_idem]

private theorem sT_tail_st {p : Params} {L : Launch} {g w : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h1116 : regs 1116 = some (w32 v.r56)) (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : ¬ scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hr : rowCond p L g { v with rnd := warmRounds v } .steady 0 = true) :
    ∃ t', execPath Assumptions.all L g
      (Paths1.path_entry_305 ++ Paths1.path_entry_306 ++ Paths1.path_entry_307 ++
        Paths1.path_entry_308 ++ Paths1.path_entry_310)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.pgSt .steady 0) { v with rnd := warmRounds v, pw := i32 0 }) t' := by
  have hc' : ¬ toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_306, Paths1.path_entry_307,
      Paths1.path_entry_308, Paths1.path_entry_310, List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h1116, h7181, hc', setDst]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simpa [rowCond, geW_eq, scmp, compare, row0, add32, or32, andi, shl, shru, sub32,
        r32, i32, tidW, truncBits_idem] using hr))]
    pcc_loader [hS, hT]
  · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_⟩
    refine ⟨setupRegs_over hsu, (fun h => by cases h), fun _ => ?_, ?_⟩
    · refine ⟨?_, sT_ring_over h7179 h7180 (by sT_fr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [sT_sR]
      all_goals first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h7181
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h1116
        | sT_v2
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩,
      fun h => absurd h (by decide)⟩
    all_goals simp only [sT_sR]
    all_goals sT_v2

private theorem sT_tail_ld {p : Params} {L : Launch} {g w : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (hsu : SetupRegs p L g v ⟨1384, regs, cf, 0, [], none⟩)
    (h7179 : regs 7179 = some (w32 v.slot)) (h7180 : regs 7180 = some (w32 v.par))
    (h1116 : regs 1116 = some (w32 v.r56)) (h7181 : regs 7181 = some (w32 (warmRounds v)))
    (hc : ¬ scmp .ge .s (warmRounds v) v.su.r31 = true)
    (hr : ¬ rowCond p L g { v with rnd := warmRounds v } .steady 0 = true) :
    ∃ t', execPath Assumptions.all L g
      (Paths1.path_entry_305 ++ Paths1.path_entry_306 ++ Paths1.path_entry_307 ++
        Paths1.path_entry_308 ++ Paths1.path_entry_309)
      ⟨1384, regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g w (D.mk' (.pgLd .steady 0) { v with rnd := warmRounds v }) t' := by
  have hc' : ¬ toSigned 32 (truncBits 32 v.su.r31) ≤ toSigned 32 (truncBits 32 (warmRounds v)) :=
    by simpa [scmp, compare, r32, ge_iff_le] using hc
  sT_tail_pre
  · rw [show (⟨1384, regs, cf, 0, [], none⟩ : TState) =
      ⟨1384, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
    dsimp only [Paths1.path_entry_305, Paths1.path_entry_306, Paths1.path_entry_307,
      Paths1.path_entry_308, Paths1.path_entry_309, List.cons_append, List.nil_append]
    pcc_loader [hS, hT, h1116, h7181, hc', setDst]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simpa [rowCond, geW_eq, scmp, compare, row0, add32, or32, andi, shl, shru, sub32,
        r32, i32, tidW, truncBits_idem] using hr))]
    pcc_loader [hS, hT, PTX.skip]
  · simp only [sT_over_over, List.cons_append, List.nil_append]
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_⟩
    refine ⟨setupRegs_over hsu, (fun h => by cases h), fun _ => ?_, ?_⟩
    · refine ⟨?_, sT_ring_over h7179 h7180 (by sT_fr), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [sT_sR]
      all_goals first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h7181
        | exact (toRegsOver_of_fresh (by sT_fr)).trans h1116
        | sT_v2
    simp only [PgRegsAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    all_goals simp only [sT_sR]
    all_goals sT_v2

/-- From pc 1384 with the group-6 TMA registers, the code reaches `afterTail`. -/
private theorem sT_tail_post {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {s : Site} {v : V} {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1384, regs, cf, 0, [], none⟩)
    (htma : TmaRegsAt p L g w v 6 ⟨1384, regs, cf, 0, [], none⟩) :
    ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) path (afterTail p L g ⟨s, v, 0⟩) ⟨1384, regs, cf, 0, [], none⟩ := by
  obtain ⟨hsu, hmid, -⟩ := htma
  simp only [show ¬ (6 : Fin 7).val < 4 by decide, show ¬ (6 : Fin 7).val < 6 by decide,
    ↓reduceIte] at hmid
  obtain ⟨⟨h7179, h7180⟩, -, h1116, -, h7181⟩ := hmid
  simp only [sT_dwR, sT_sR] at h7179 h7180 h1116 h7181
  by_cases hc : scmp .ge .s (warmRounds v) v.su.r31 = true
  · by_cases hb : scmp .gt .s (laneW L g) (paramW p.batch) = true
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.down .second)
          { v with rnd := warmRounds v, sc := { v.sc with w := i32 0 } } := by
        simp [afterTail, passStart, hc, hb, D.iteS, D.ite]
      obtain ⟨t', hx, ha⟩ := sT_tail_down hp hst hsu h7179 h7180 h7181 hc hb
      exact ⟨_, Step.checkCodeTable_append Paths1.path_entry_305_ok Paths1.path_entry_378_ok,
        t', hx, hd ▸ ha, .inl (by rw [hd])⟩
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.word .second)
          { v with rnd := warmRounds v } := by
        simp [afterTail, passStart, hc, hb, D.iteS, D.ite]
      obtain ⟨t', hx, ha⟩ := sT_tail_word hp hst hsu h7179 h7180 h7181 hc hb
      exact ⟨_, Step.checkCodeTable_append (Step.checkCodeTable_append
        Paths1.path_entry_305_ok Paths1.path_entry_378_ok) Paths1.path_entry_379_ok,
        t', hx, hd ▸ ha, .inl (by rw [hd])⟩
  · by_cases hr : rowCond p L g { v with rnd := warmRounds v } .steady 0 = true
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.pgSt .steady 0)
          { v with rnd := warmRounds v, pw := i32 0 } := by
        simp [afterTail, pgEnter, hc, hr, D.iteS]
      obtain ⟨t', hx, ha⟩ := sT_tail_st hst hsu h7179 h7180 h1116 h7181 hc hr
      exact ⟨_, Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_305_ok
        Paths1.path_entry_306_ok) Paths1.path_entry_307_ok) Paths1.path_entry_308_ok)
        Paths1.path_entry_310_ok, t', hx, hd ▸ ha, .inl (by rw [hd])⟩
    · have hd : afterTail p L g ⟨s, v, 0⟩ = D.mk' (.pgLd .steady 0)
          { v with rnd := warmRounds v } := by
        simp [afterTail, pgEnter, hc, hr, D.iteS]
      obtain ⟨t', hx, ha⟩ := sT_tail_ld hst hsu h7179 h7180 h1116 h7181 hc hr
      exact ⟨_, Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_305_ok
        Paths1.path_entry_306_ok) Paths1.path_entry_307_ok) Paths1.path_entry_308_ok)
        Paths1.path_entry_309_ok, t', hx, hd ▸ ha, .inl (by rw [hd])⟩

private theorem sT_execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 : TState} (h1 : execPath Assumptions.all L g p1 t = some t1) :
    execPath Assumptions.all L g (p1 ++ p2) t = execPath Assumptions.all L g p2 t1 := by
  rw [execPath_append, h1, Option.bind_some]

theorem sT_tc61 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.tc 6 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_149 fun t e hat => ?_
  obtain ⟨hpc, hft, hsub, hacc, hst, htma, -⟩ := hat
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  replace hpc : pc = 1383 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  obtain ⟨path, hpath, hl⟩ := sT_tail_post (s := .tc 6 1) hp
    (startRegs_frame hst fun _ _ => rfl) (sT_tma_frame htma fun _ _ => rfl)
  exact PostS.lands (by simp [code, succ, groupEnd]) hpath hl

/-- `te 6 2` when this lane is not elected: the group ends and `afterTail` runs. -/
private theorem sT_te62_ne {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {t : TState} {inst ld : Nat} (hat : AtD p L g w ⟨.te 6 2, v, 0⟩ t)
    (hl : ¬ laneOf L g = ld) :
    PostS (code p L g w) ⟨.te 6 2, v, 0⟩ ⟨tePc 6 2, .elect (2 ^ 32 - 1) inst ld⟩
      (PTX.next (setReg (setReg t 2126 (.bits 32 (BitVec.ofNat 64 ld))) 207
        (.pred (laneOf L g == ld)))) := by
  have hlb : (laneOf L g == ld) = false := by simpa using hl
  obtain ⟨hpc, hft, hsub, hacc, hst, htma, -⟩ := hat
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  replace hpc : pc = 1377 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  rw [sT_next_set2 rfl]
  have hx : execPath Assumptions.all L g Paths1.path_entry_303
      ⟨1377 + 1, toRegsOver (insReg 207 (.pred (laneOf L g == ld))
        (insReg 2126 (.bits 32 (BitVec.ofNat 64 ld)) [])) regs, cf, 0, [], none⟩ =
      some ⟨1384, toRegsOver [(dst1RegAt (tePc 6 2), .pred false), (dstRegAt 1378, .pred true),
        (2126, .bits 32 (BitVec.ofNat 64 ld))] regs, cf, 0, [], none⟩ := by
    dsimp only [Paths1.path_entry_303]
    pcc_loader [hlb]
  obtain ⟨path, hpath, t', hx', ha', hi'⟩ := sT_tail_post (s := .te 6 2) hp
    (regs := toRegsOver [(dst1RegAt (tePc 6 2), .pred false), (dstRegAt 1378, .pred true),
      (2126, .bits 32 (BitVec.ofNat 64 ld))] regs)
    (sT_start_over hst (by sT_fr)) (sT_tma_over htma (by sT_fr))
  exact PostS.lands (by simp [code, succ, hl, teNext, groupEnd])
    (Step.checkCodeTable_append Paths1.path_entry_303_ok hpath)
    ⟨t', (sT_execPath_append hx).trans hx', ha', hi'⟩

theorem sT_te62 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.te 6 2, v, k⟩ := by
  refine sT_te_site fun t inst ld hat => ?_
  rw [show dstRegAt (tePc 6 2) = 2126 by decide +kernel,
    show dst1RegAt (tePc 6 2) = 207 by decide +kernel]
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simpa using hl
    obtain ⟨hpc, hft, hsub, hacc, hst, htma, h6, -⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1377 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have h1143 := h6 rfl (by decide)
    rw [show dstRegAt 1369 = 1143 by decide +kernel] at h1143
    dsimp only at h1143
    rw [sT_next_set2 rfl]
    refine PostS.lands (d' := D.mk' (.tc 6 1) v)
      (by simp [code, succ, hl, teElected])
      (Step.checkCodeTable_append Paths1.path_entry_303_ok Paths1.path_entry_304_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths1.path_entry_303, Paths1.path_entry_304, List.cons_append,
        List.nil_append]
      pcc_loader [hlb, hS, hT, h1143]
    · sT_fin_c (tcPc 6 1), 7756, 2127, 1087
  · exact sT_te62_ne hp hat hl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
