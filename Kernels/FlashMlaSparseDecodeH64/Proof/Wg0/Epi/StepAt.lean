-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop.StepAt
import Lemmas.V5.Cert.SymExec
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # Warpgroup 0's obligations at the head of the epilogue (pcs 1154–1200)

The row-sum exchange (`ebar0`, `est`, `ebar1`, `eld`; the head test at pc 1161 on `%p118`), the
LSE store (`lse`), the poll of the O-ready barrier (`wsv`), and the fence (`efa`) whose segment
crosses the row-sum test at pc 1191 to the first output load. Both sides meet at pc 1197. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

theorem stepAt_ebar0 (d : D) (hs : d.site = .ebar0) : (Control.sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard2.code_bar_4 by exact barSyncNext hf
  w0_seg

theorem stepAt_est (d : D) (hs : d.site = .est) : (Control.sites P L g w).StepAt d := by
  w0_site
  refine scalarStoreSite (C := Control.sites P L g w) (facts := facts P L g w)
    (fun _ _ => Iff.rfl) trivial (mla_code% 1155) rfl rfl rfl (fun _ => rfl)
    rfl rfl rfl rfl Nat.one_pos ?_
  w0_seg

theorem stepAt_ebar1 (d : D) (hs : d.site = .ebar1) : (Control.sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard2.code_bar_5 by exact barSyncNext hf
  w0_seg

/-- **The LSE stretch** (pcs 1162–1177, under the head test): the LSE value (data), then the
three `ld.param`s of the LSE pointer and strides with the address chain between them. -/
theorem lseSeg (hp : Pre P L m) (s s' : Site) (a0 : Value) (l0 l1 cnt bi vs pv sl ps : BitVec 64)
    (vt : Bool) :
    SegU kernel Assumptions.all L g 1162
      (vF P L g w 1161 ⟨s, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) 1178
      (vF P L g w 1178 ⟨s', 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) := by
  w0_ldp 1167 (mla_code% 1167) 96 P.lseBase 8 ⟨s, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  w0_ldp 1169 (mla_code% 1169) 180 (P.s_q * 64) 4 ⟨s, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  w0_ldp 1171 (mla_code% 1171) 184 64 4 ⟨s, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  w0_seg

set_option hygiene false in
/-- The row-sum read, then the head test to the site `S` (`h` fixes its side). -/
local macro "eld_at " S:term:max h:term:max : tactic => `(tactic| (
  refine discardLoadSite (C := Control.sites P L g w) (facts := facts P L g w)
    (dn := ⟨$S, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) (fun _ _ => Iff.rfl) trivial
    (mla_code% 1157)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => by simp only [sites, succ, dataRd, afterEld, $h:term, ↓reduceIte] <;> rfl)
    Nat.one_pos (by
      change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]
      show _ ∉ ctlLive 1157; decide +kernel) ?_
  w0_ldp 1159 (mla_code% 1159) 8 64 4 ⟨.eld, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  w0_br 1161 (mla_code% 1161) 118 (scmp .ge .s (r5W L g) (pw 64)) $h
    ⟨.eld, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩))

/-- The row-sum read: the LSE store unless the head is beyond the heads. -/
theorem stepAt_eld (hp : Pre P L m) (d : D) (hs : d.site = .eld) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  cases h : scmp .ge .s (r5W L g) (pw 64)
  · eld_at .lse h
    exact lseSeg hp .eld .lse a0 l0 l1 cnt bi vs pv sl ps vt
  · eld_at .wsv h
    w0_seg

theorem stepAt_lse (d : D) (hs : d.site = .lse) : (Control.sites P L g w).StepAt d := by
  w0_site
  refine scalarStoreSite (C := Control.sites P L g w) (facts := facts P L g w)
    (fun _ _ => Iff.rfl) trivial (mla_code% 1178) rfl rfl rfl (fun _ => rfl)
    rfl rfl rfl rfl Nat.one_pos ?_
  w0_seg

theorem stepAt_wsv (d : D) (hs : d.site = .wsv) : (Control.sites P L g w).StepAt d := by
  w0_site
  w0_poll .efa via Shard2.code_mbarWait_2,
    (PTX.V5.Cert.codeTable_getElem? Paths2.path_mbarWait_2_branch_ok (List.mem_cons_self ..)),
    (PTX.V5.Cert.codeTable_getElem? Paths2.path_entry_109_ok (List.mem_cons_self ..))

/-- The row-sum test either skips or branches, preserving the tracked registers. -/
private theorem rowSumBranch {F : List (Nat × Value)} {t : TState}
    {pred target : Nat} {uni : Bool}
    (hc : kernel.code[1191]? = some ⟨some (pred, false), .bra target uni⟩)
    (ht : At t 1191 F) :
    (∃ u, Tau kernel Assumptions.all L g t u ∧ (At u target F ∨ At u 1192 F)) ∨
      V5.UbEnd kernel Assumptions.all L g t := by
  obtain ⟨hp, hs, ha, hf, hr⟩ := ht
  have hc' : kernel.code[t.pc]? = some ⟨some (pred, false), .bra target uni⟩ := hp ▸ hc
  cases hv : t.regs pred with
  | none =>
    exact .inr (V5.Core.Machine.dead_of_ub (f := .uninitialized)
      (by simp [out, hf, hc', guardHolds, readReg, hv, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw]))
  | some v =>
    cases v with
    | pred b =>
      cases b
      · have hg : guardHolds t (some (pred, false)) = .ok false := by
          simp [guardHolds, readReg, hv, bind, Except.bind, pure, Except.pure]
        exact .inl ⟨skip t, V5.Core.out_skip hf hc' hg, .inr ⟨congrArg (· + 1) hp,
          rfl, rfl, hf, hr⟩⟩
      · have hg : guardHolds t (some (pred, false)) = .ok true := by
          simp [guardHolds, readReg, hv, bind, Except.bind, pure, Except.pure]
        have hx : execLocalA Assumptions.all L g t (.bra target uni) =
            .ok { t with pc := target } :=
          (V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt (bra_rule t)).trans
            V5.Cert.execLocal_bra
        exact .inl ⟨{ t with pc := target }, V5.Core.out_tau hf hc' hg rfl hx,
          .inl ⟨rfl, hs, ha, hf, hr⟩⟩
    | _ =>
      exact .inr (V5.Core.Machine.dead_of_ub (f := .typeMismatch)
        (by simp [out, hf, hc', guardHolds, readReg, hv, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw, Except.pure, pure]))

/-- The fence, then over the row-sum test (both sides meet at pc 1197) and the descriptor
address `%rd843 = param_1 + 512` (pc 1197, the parameter-pointer reading) to the first output
load. -/
theorem stepAt_efa (hp : Pre P L m) (d : D) (hs : d.site = .efa) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard2.code_tc_27 by exact tcPlainContinues (.inl rfl) hf
  refine SegU.comp (b := 1191) (G := vF P L g w 1191
    ⟨.efa, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) (by w0_seg) ?_
  have h1197 : SegU kernel Assumptions.all L g 1197
      (vF P L g w 1191 ⟨.efa, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) (Site.old 0).pc
      (facts P L g w ⟨.old 0, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) := by
    refine SegU.comp (SegU.of_seg (n := 1) (fun t ht => ⟨_, run_paramAdd (pc := 1197) (k := 512)
      (mla_code% 1197) ht (by decide) (holds_mem (atHolds ht) (mem_factsFrom_eq
        (by decide +kernel) rfl)) hp.param1Object (by decide),
      At.set ht (fresh_live (by decide +kernel))⟩)) ?_
    w0_seg
  have h1192 := SegU.comp (a := 1192) (b := 1197)
    (F := vF P L g w 1191 ⟨.efa, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
    (by w0_seg) h1197
  intro t ht
  rcases rowSumBranch (L := L) (g := g) (mla_code% 1191) ht with
    ⟨u, hu, hat | hat⟩ | hd
  · rcases h1197 u hat with ⟨v, hr, hv⟩ | hd
    · exact .inl ⟨v, .head hu hr, hv⟩
    · exact .inr (V5.Core.Machine.dead_of_tau hu hd)
  · rcases h1192 u hat with ⟨v, hr, hv⟩ | hd
    · exact .inl ⟨v, .head hu hr, hv⟩
    · exact .inr (V5.Core.Machine.dead_of_tau hu hd)
  · exact .inr hd

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's obligations in the epilogue

`Wg0.Epi.stepAt`: every state at a site of the epilogue (`Site.inLoop = false`, pc ≥ 1147)
steps, under `Pre`. -/

/-! # Warpgroup 0's obligations at the output chunks' loads and staging stores

Per output chunk `c`: the accumulator load and its wait (`old c`, `oldw c`; the wait's segment
crosses the chunk's scaling and conversion, data only), and the eight four-element staging stores
(`ost2 c k`). Each family is one proof over its indices (`fin_cases`, one tactic; the code lemma
of each pc is found by `cert_code`). -/

/-! # Warpgroup 0's obligations at the output chunks' tails and the end

Per output chunk `c`: the proxy fence (`ofpx c`), the named barrier and the warp test after it
(`obar c`: warps 2 and 3 go on to the next chunk, warps 0 and 1 elect), the election (`oel c`: the
elected lane goes on to the TMA store, the others to the next chunk; the election writes the
leader and the predicate, and the branch after it is on their copy) and the TMA store (`otma c`).
Then the bulk commit, the closing named barrier with the warp test (`finish`), the deallocation
(warp 0) and the return. -/

/-! # Helpers for the output chunks' obligations

`ost2U`: an element of a staging store (`ost2 c k`, four elements); after the last element the
store `k + 1` of the chunk, after the eighth the chunk's proxy fence. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The site after staging store `k` of chunk `c`. -/
abbrev ost2Next (c : Fin 4) (k : Fin 8) : Site :=
  [.ost2 c 1, .ost2 c 2, .ost2 c 3, .ost2 c 4, .ost2 c 5, .ost2 c 6, .ost2 c 7].getD k.val
    (.ofpx c)

/-- An element of a staging store (four elements): the next element, after the last the site
`S`. -/
theorem ost2U {d : D} {c : Fin 4} {k : Fin 8} {a : MemAccess} (S : Site)
    (hsite : d.site = .ost2 c k) (hc0 : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hst : a.kind = .store) (hlen : a.srcs.length = 4)
    (hS : ost2Next c k = S) (h1 : 0 < elems S)
    (seg : SegU kernel Assumptions.all L g (d.site.pc + 1) (facts P L g w d) S.pc
      (facts P L g w { d with site := S, el := 0 })) :
    (Control.sites P L g w).StepAt d :=
  vst4U S (fun d' h => by unfold D.acc; rw [h, hsite]; exact ite_self _) (by rw [hsite]; rfl)
    hc0 hl hst hlen (fun e => by simp only [succ, hsite, ← hS]) h1 seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem stepAt_ofpx (d : D) (c : Fin 4) (hs : d.site = .ofpx c) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  fin_cases c <;>
  · w0_adv (by cert_code) by
      simp only [eventTmpl, fenceTmpl, Fires] at hf
      exact Option.some.inj hf.2
    w0_seg

theorem afterObar_el (k : Fin 4) (d : D) : (afterObar w k d).el = d.el := by
  unfold afterObar; split <;> rfl

set_option hygiene false in
/-- The named barrier of chunk `C`, then the warp test (branch at `B` on `p`). -/
local macro "obar_at " C:term:max B:num p:num : tactic => `(tactic| (
  refine adv0 (by cert_code) rfl (fun hf => barSyncNext hf) (fun _ => rfl) rfl
    (afterObar_el (w := w) $C ⟨.obar $C, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) ?_
  rw [afterObar]
  cases hb : scmpi .gt .s w 1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    w0_br $B (by cert_code) $p (scmpi .gt .s w 1) hb
      ⟨.obar $C, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
    w0_seg
  · simp only [↓reduceIte, nextChunk]
    w0_br $B (by cert_code) $p (scmpi .gt .s w 1) hb
      ⟨.obar $C, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
    w0_seg))

theorem stepAt_obar (d : D) (c : Fin 4) (hs : d.site = .obar c) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  fin_cases c
  · obar_at 0 1346 121
  · obar_at 1 1503 123
  · obar_at 2 1660 125
  · obar_at 3 1818 127

set_option hygiene false in
/-- The election of chunk `C` at `E` into the leader `rx` and the predicate `px`; the branch at
`B` on `p` (the predicate's copy) skips the TMA store. -/
local macro "oel_at " C:term:max E:num rx:num px:num B:num p:num : tactic => `(tactic| (
  refine leaderElectSite (C := Control.sites P L g w) (facts := facts P L g w)
    (r := $rx) (p := $px) (fun _ _ => Iff.rfl) trivial (by cert_code)
    (by change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]
        show _ ∉ ctlLive $E; decide +kernel)
    (by change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys]
        show _ ∉ ctlLive $E; decide +kernel)
    (by decide) (fun _ _ _ => rfl) rfl rfl
    (fun _ => by dsimp only [Control.sites, nextChunk]; split <;> rfl)
    (fun _ => by dsimp only [Control.sites, nextChunk]; split <;> rfl)
    (fun _ => by dsimp only [Control.sites, nextChunk]; split <;> exact elems_pos _) (fun ld => ?_)
  by_cases h : PTX.laneOf L g = ld
  · rw [show (PTX.laneOf L g == ld) = true from beq_iff_eq.mpr h]
    dsimp only [Control.sites]; simp only [h, ↓reduceIte]
    refine SegU.comp (b := $B) (G := ($p, .pred false) ::
      factsFrom ((ctlLive $B).erase $p)
        (valueOf P L g w ⟨.oel $C, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)) (by w0_seg) ?_
    refine SegU.comp (branchLocal false (by cert_code) bra_rule noSegments.segFreePc) ?_
    w0_seg
  · rw [show (PTX.laneOf L g == ld) = false from beq_eq_false_iff_ne.mpr h]
    dsimp only [sites]; simp only [h, ↓reduceIte, nextChunk]
    refine SegU.comp (b := $B) (G := ($p, .pred true) ::
      factsFrom ((ctlLive $B).erase $p)
        (valueOf P L g w ⟨.oel $C, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)) (by w0_seg) ?_
    refine SegU.comp (branchLocal true (by cert_code) bra_rule noSegments.segFreePc) ?_
    w0_seg))

theorem stepAt_oel_0 (d : D) (hs : d.site = .oel 0) : (Control.sites P L g w).StepAt d := by
  w0_site; oel_at 0 1350 4078 4079 1354 122
theorem stepAt_oel_1 (d : D) (hs : d.site = .oel 1) : (Control.sites P L g w).StepAt d := by
  w0_site; oel_at 1 1507 4080 4081 1511 124
theorem stepAt_oel_2 (d : D) (hs : d.site = .oel 2) : (Control.sites P L g w).StepAt d := by
  w0_site; oel_at 2 1664 4082 4083 1668 126
theorem stepAt_oel_3 (d : D) (hs : d.site = .oel 3) : (Control.sites P L g w).StepAt d := by
  w0_site; oel_at 3 1822 4084 4085 1826 128

/-- **The elections** (one declaration per chunk keeps each under its time budget). -/
theorem stepAt_oel (d : D) (c : Fin 4) (hs : d.site = .oel c) :
    (Control.sites P L g w).StepAt d := by
  fin_cases c
  · exact stepAt_oel_0 d hs
  · exact stepAt_oel_1 d hs
  · exact stepAt_oel_2 d hs
  · exact stepAt_oel_3 d hs

theorem stepAt_otma (d : D) (c : Fin 4) (hs : d.site = .otma c) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  fin_cases c <;>
  · w0_adv (by cert_code) by exact tensorStoreContinues hf
    dsimp only [nextChunk]
    w0_seg

theorem stepAt_commit (d : D) (hs : d.site = .commit) : (Control.sites P L g w).StepAt d := by
  w0_site
  w0_adv Shard3.code_bulkCopy_5 by exact bulkCommitContinues hf
  w0_seg

/-- The closing named barrier, then the warp test (`finish`). -/
theorem stepAt_ebar (d : D) (hs : d.site = .ebar) : (Control.sites P L g w).StepAt d := by
  w0_site
  refine adv0 Shard3.code_bar_10 rfl (fun hf => barSyncNext hf) (fun _ => rfl) rfl
    (finish_el (w := w) ⟨.ebar, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩) ?_
  rw [finish]
  cases h : scmpi .ne .b w 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    w0_br 1837 (mla_code% 1837) 129 (scmpi .ne .b w 0) h
      ⟨.ebar, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
    w0_seg
  · simp only [↓reduceIte]
    w0_br 1837 (mla_code% 1837) 129 (scmpi .ne .b w 0) h
      ⟨.ebar, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
    w0_seg

/-- The deallocation (warp 0), then the jump to the return. -/
theorem stepAt_dealloc (d : D) (hs : d.site = .dealloc) : (Control.sites P L g w).StepAt d := by
  w0_site
  refine ⟨?_, ?_⟩
  · intro _
    obtain ⟨ins, hc, hl, hg⟩ := ReturnV5.deallocSite
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat _ hc hf
    obtain ⟨hpc, hsub, hacc, hFault, _⟩ := hat
    refine .inl (.inr ⟨_, { t with pc := 3611 }, rfl,
      ReturnV5.fromDeallocation hpc hFault hc hf, .inl ?_⟩)
    exact ⟨⟨rfl, hsub, hacc, hFault, trivial⟩, Nat.one_pos⟩

/-- The return: no transition (its firing ends the thread). -/
theorem stepAt_exit (d : D) (hs : d.site = .exit) : (Control.sites P L g w).StepAt d := by
  w0_site
  refine ⟨fun _ => ⟨_, ReturnV5.code rfl, rfl, trivial⟩, fun ins _ _ hc hf => ?_⟩
  exact (ReturnV5.noContinuation rfl hc hf).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem stepAt_old (d : D) (c : Fin 4) (hs : d.site = .old c) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  fin_cases c <;>
  · refine tcDiscardLoadSite (C := Control.sites P L g w) (facts := facts P L g w)
      (fun _ _ => Iff.rfl) trivial (by cert_code) (fun _ h => by cases h) (noLdWait _) rfl
      (by dsimp only; decide +kernel) (fun _ _ => rfl) rfl rfl rfl rfl Nat.one_pos ?_
    w0_seg

theorem stepAt_oldw (d : D) (c : Fin 4) (hs : d.site = .oldw c) :
    (Control.sites P L g w).StepAt d := by
  w0_site
  fin_cases c <;>
  · refine advanceAtZeroSite (C := Control.sites P L g w) (facts := facts P L g w)
      (fun _ _ => Iff.rfl) trivial (by cert_code) rfl
      (fun hf => tcPlainContinues (.inr (.inr rfl)) hf) (fun _ => rfl) rfl rfl rfl rfl
      (Nat.zero_lt_succ _) ?_
    w0_seg

set_option hygiene false in
/-- The eight staging stores of one chunk (its index fixed): one tactic over the store index. -/
local macro "ost2_tac" : tactic => `(tactic| (
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  dsimp only at hs; subst hs
  fin_cases k <;>
  · refine ost2U _ rfl (by cert_code) rfl rfl rfl
      (by simp only [ost2Next, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]; rfl)
      (elems_pos _) ?_
    w0_seg))

theorem stepAt_ost2_0 (d : D) (k : Fin 8) (hs : d.site = .ost2 0 k) :
    (Control.sites P L g w).StepAt d := by ost2_tac
theorem stepAt_ost2_1 (d : D) (k : Fin 8) (hs : d.site = .ost2 1 k) :
    (Control.sites P L g w).StepAt d := by ost2_tac
theorem stepAt_ost2_2 (d : D) (k : Fin 8) (hs : d.site = .ost2 2 k) :
    (Control.sites P L g w).StepAt d := by ost2_tac
theorem stepAt_ost2_3 (d : D) (k : Fin 8) (hs : d.site = .ost2 3 k) :
    (Control.sites P L g w).StepAt d := by ost2_tac

/-- **The staging stores** (one declaration per chunk keeps each under its time budget). -/
theorem stepAt_ost2 (d : D) (c : Fin 4) (k : Fin 8) (hs : d.site = .ost2 c k) :
    (Control.sites P L g w).StepAt d := by
  fin_cases c
  · exact stepAt_ost2_0 d k hs
  · exact stepAt_ost2_1 d k hs
  · exact stepAt_ost2_2 d k hs
  · exact stepAt_ost2_3 d k hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Epi
open PTX Wg0.Control

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- **The epilogue's step obligations.** -/
theorem stepAt (hp : Pre P L m) (d : D) (hl : d.site.inLoop = false) :
    (Control.sites P L g w).StepAt d := by
  cases hs : d.site <;> rw [hs] at hl
  case ebar0 => exact stepAt_ebar0 d hs
  case est => exact stepAt_est d hs
  case ebar1 => exact stepAt_ebar1 d hs
  case eld => exact stepAt_eld hp d hs
  case lse => exact stepAt_lse d hs
  case wsv => exact stepAt_wsv d hs
  case efa => exact stepAt_efa hp d hs
  case old c => exact stepAt_old d c hs
  case oldw c => exact stepAt_oldw d c hs
  case ost2 c k => exact stepAt_ost2 d c k hs
  case ofpx c => exact stepAt_ofpx d c hs
  case obar c => exact stepAt_obar d c hs
  case oel c => exact stepAt_oel d c hs
  case otma c => exact stepAt_otma d c hs
  case commit => exact stepAt_commit d hs
  case ebar => exact stepAt_ebar d hs
  case dealloc => exact stepAt_dealloc d hs
  case exit => exact stepAt_exit d hs
  case sld a k => cases a <;> fin_cases k <;> exact absurd hl (by decide)
  case pst k | pld k => fin_cases k <;> exact absurd hl (by decide)
  case ost c | rld c | rldw c | rst c | rstw c => fin_cases c <;> exact absurd hl (by decide)
  all_goals exact absurd hl (by decide)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Epi

end
