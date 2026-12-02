-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop.StepAt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.Cert.SymExec
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # Warpgroup 0's strict steps at the length loads -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

macro "wg0_entry_code " pc:num : term =>
  `(PTX.V5.Cert.codeSlice_at Shard0.shardCode_ok (i := $pc) rfl)

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

private abbrev lenSetupFacts (P : Params) (L : Launch) (g : Nat) (w : BitVec 64)
    (pc : Nat) (d : D) : List (Nat × Value) :=
  factsFrom (ctlLive pc) (valueOf P L g w d)

private abbrev paddedExtraFacts (P : Params) (L : Launch) (g : Nat) (w : BitVec 64)
    (d : D) : List (Nat × Value) :=
  (942, w32 (addi d.l1 63)) :: (946, w32 (pad d.l1)) ::
    factsFrom (((ctlLive 194).erase 942).erase 946) (valueOf P L g w d)

private theorem lenSetupAddresses (d : D) :
    Seg kernel Assumptions.all L g 5 184 (lenSetupFacts P L g w 184 d)
      189 (lenSetupFacts P L g w 189 d) := by
  intro t h
  cert_path h

private theorem lenSetupPad (d : D) :
    Seg kernel Assumptions.all L g 5 189 (lenSetupFacts P L g w 189 d)
      194 (paddedExtraFacts P L g w d) := by
  intro t h
  cert_path h

private theorem lenSetupTotal (d : D) :
    Seg kernel Assumptions.all L g 4 194 (paddedExtraFacts P L g w d)
      198 (lenSetupFacts P L g w 198 d) := by
  intro t h
  cert_path h

private theorem lengthJump {pc dst : Nat} {F G : List (Nat × Value)}
    (hc : V5.Cert.checkCodeTable kernel [(pc, ⟨none, .bra dst true⟩)])
    (hkeep : ∀ R, Holds R F → Holds R G) :
    Seg kernel Assumptions.all L g 1 pc F dst G := by
  intro t h
  have hstep : V5.Cert.execInstr Assumptions.all L g ⟨none, .bra dst true⟩ t =
      some { t with pc := dst } := by
    apply V5.Cert.execInstr_unguarded h.2.2.2.1 rfl
    rw [V5.Core.execLocalA_of_noSeg_noRule (asms_segment_free L g t) (bra_rule t)]
    rfl
  have hrun := V5.Cert.runPath_generic hc (V5.Cert.execPath_step (rest := []) h.1 hstep rfl)
  exact ⟨_, hrun, rfl, h.2.1, h.2.2.1, h.2.2.2.1, hkeep t.regs h.2.2.2.2⟩

private theorem lenBInputs (d : D) (x : BitVec 64) {pc : Nat}
    (hkeys : ∀ r ∈ ctlLive 184, r = 2882 ∨
      (r ∈ ctlLive pc ∧ r ≠ 2882 ∧ r ≠ 473 ∧ r ≠ Regs.w0NoBlock))
    {R : Nat → Option Value}
    (hs : Holds R ((2882, w32 x) :: lenSetupFacts P L g w pc d)) :
    Holds R (lenSetupFacts P L g w 184 { d with l1 := x }) := by
  refine holds_of_pointwise ?_
  intro r hr
  rcases hkeys r hr with rfl | ⟨hOld, hNew, hTotal, hNoBlock⟩
  · exact hs.1
  · have hread := holds_mem hs (List.mem_cons_of_mem _ (mem_factsFrom hOld))
    have hloop : valuesLoop L w { d with l1 := x } = valuesLoop L w d := rfl
    have hval : valueOf P L g w { d with l1 := x } r = valueOf P L g w d r := by
      simp only [valueOf, values, valuesLen, List.cons_append, List.nil_append, List.lookup,
        beq_eq_false_iff_ne.mpr hNew, beq_eq_false_iff_ne.mpr hTotal,
        beq_eq_false_iff_ne.mpr hNoBlock, hloop]
    exact hval.symm ▸ hread

private theorem lenAInputs (d : D) (x : BitVec 64) {pc : Nat}
    (hkeys : ∀ r ∈ ctlLive 171, r = 2881 ∨
      (r ∈ ctlLive pc ∧ r ≠ 2881 ∧ r ≠ 470 ∧ r ≠ 473 ∧ r ≠ Regs.w0NoBlock))
    {R : Nat → Option Value}
    (hs : Holds R ((2881, w32 x) :: lenSetupFacts P L g w pc d)) :
    Holds R (lenSetupFacts P L g w 171 { d with l0 := x }) := by
  refine holds_of_pointwise ?_
  intro r hr
  rcases hkeys r hr with rfl | ⟨hOld, hNew, hPad, hTotal, hNoBlock⟩
  · exact hs.1
  · have hread := holds_mem hs (List.mem_cons_of_mem _ (mem_factsFrom hOld))
    have hloop : valuesLoop L w { d with l0 := x } = valuesLoop L w d := rfl
    have hval : valueOf P L g w { d with l0 := x } r = valueOf P L g w d r := by
      simp only [valueOf, values, valuesLen, List.cons_append, List.nil_append, List.lookup,
        beq_eq_false_iff_ne.mpr hNew, beq_eq_false_iff_ne.mpr hPad,
        beq_eq_false_iff_ne.mpr hTotal, beq_eq_false_iff_ne.mpr hNoBlock, hloop]
    exact hval.symm ▸ hread

private theorem lenSetup (d : D) :
    Seg kernel Assumptions.all L g 14 184 (lenSetupFacts P L g w 184 d)
      198 (lenSetupFacts P L g w 198 d) :=
  (lenSetupAddresses d).comp ((lenSetupPad d).comp (lenSetupTotal d))

private theorem lenMainPad (d : D) :
    Seg kernel Assumptions.all L g 5 171 (lenSetupFacts P L g w 171 d)
      176 (lenSetupFacts P L g w 176 d) := by
  intro t ht
  cert_path ht

theorem lenB_seg (d : D) (x : BitVec 64) (hd : d.site = .lenB) :
    ∃ n, Seg kernel Assumptions.all L g n 182 ((2882, w32 x) :: facts P L g w d) 198
      (facts P L g w { d with site := .bwait, l1 := x }) := by
  have h : facts P L g w d = lenSetupFacts P L g w 181 d := by
    change factsFrom (ctlLive d.site.pc) _ = _
    rw [hd]
    rfl
  rw [h]
  have hjump : Seg kernel Assumptions.all L g 1 182
      ((2882, w32 x) :: lenSetupFacts P L g w 181 d)
      184 (lenSetupFacts P L g w 184 { d with l1 := x }) :=
    lengthJump Paths0.path_entry_46_ok (fun _ hF => lenBInputs d x (by decide +kernel) hF)
  exact ⟨_, hjump.comp (lenSetup _)⟩

theorem ldp_ex (hp : Pre P L m) {pc d off x n b : Nat} {ty : DType} {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldpIns ty off d))
    (hty : (ty = .int .b 32 ∧ n = 4) ∨ (ty = .int .b 64 ∧ n = 8)) (hal : off % n = 0)
    (hoff : off + n ≤ 304) (hf : (off, x, n) ∈ p0fields P L)
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F) (hd : d ∉ F.map Prod.fst)
    (rest : ∃ k, Seg kernel Assumptions.all L g k (pc + 1)
      ((d, .bits (8 * n) (BitVec.ofNat 64 (leNat x 0 n))) :: F) b G) :
    ∃ k, Seg kernel Assumptions.all L g k pc F b G :=
  certThen ⟨1, seg_ldp hp hc hty hal hoff hf h2991
    fun _ hq he => hd (by rw [← he]; exact List.mem_map_of_mem hq)⟩ rest

theorem lenA_seg1 (d : D) (x : BitVec 64) (hd : d.site = .lenA) :
    ∃ n, Seg kernel Assumptions.all L g n 169 ((2881, w32 x) :: facts P L g w d) 176
      (factsFrom (ctlLive 176) (valueOf P L g w { d with l0 := x })) := by
  have h : facts P L g w d = lenSetupFacts P L g w 168 d := by
    change factsFrom (ctlLive d.site.pc) _ = _
    rw [hd]
    rfl
  rw [h]
  have hjump : Seg kernel Assumptions.all L g 1 169
      ((2881, w32 x) :: lenSetupFacts P L g w 168 d)
      171 (lenSetupFacts P L g w 171 { d with l0 := x }) :=
    lengthJump Paths0.path_entry_42_ok (fun _ hF => lenAInputs d x (by decide +kernel) hF)
  exact ⟨_, hjump.comp (lenMainPad _)⟩

set_option hygiene false in
local macro "ldp_at " c:term:max ty:term:max off:term:max d:term:max n:term:max x:term:max :
    tactic => `(tactic| (
  refine ldp_ex (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (by repeat (first | exact mem_factsFrom_eq (by decide +kernel) rfl |
      apply List.mem_cons_of_mem))
    (by simp only [List.map_cons, factsFrom_keys]; decide +kernel) ?_))

private abbrev extraPtrFacts (d : D) : List (Nat × Value) :=
  (3003, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))) ::
    factsFrom (ctlLive 176) (valueOf P L g w d)

private abbrev hasNoExtraPtr := eqz64 (pw8 (P.extraTopkLenBase.getD 0))

private theorem extraPtrTest (d : D) :
    Seg kernel Assumptions.all L g 1 177 (extraPtrFacts (P := P) (L := L) (g := g) (w := w) d)
      178 ((73, Value.pred (hasNoExtraPtr (P := P))) :: extraPtrFacts
        (P := P) (L := L) (g := g) (w := w) d) := by
  wg0_cert_seg

private theorem extraPtrBranch (d : D) (b : Bool) (hb : hasNoExtraPtr (P := P) = b) :
    Seg kernel Assumptions.all L g 2 177 (extraPtrFacts (P := P) (L := L) (g := g) (w := w) d)
      (if b then 183 else 179) (extraPtrFacts (P := P) (L := L) (g := g) (w := w) d) := by
  refine (extraPtrTest d).comp ((exactBranch (F := _)
    b (mla_code% 178) bra_rule noSegments.segFreePc ?_).weaken_end fun _ h => h.2)
  rw [← hb]
  exact List.mem_cons_self

/-- After the first length (pc 176), the second pointer is set: the second length's load. -/
theorem segA_lenB (hp : Pre P L m) (d : D) (h : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) :
    ∃ n, Seg kernel Assumptions.all L g n 176 (factsFrom (ctlLive 176) (valueOf P L g w d))
      181 (factsFrom (ctlLive 181) (valueOf P L g w d)) := by
  ldp_at (wg0_entry_code 176) (.int .b 64) 144 3003 8 (P.extraTopkLenBase.getD 0)
  refine certThen (q := 179) ⟨2, extraPtrBranch d false h⟩ ⟨2, ?_⟩
  wg0_cert_seg

/-- The second pointer is unset: the bulk wait with the parameter's length. -/
theorem segA_bwait (hp : Pre P L m) (d : D) (h : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 176 (factsFrom (ctlLive 176) (valueOf P L g w d))
      198 (factsFrom (ctlLive 198) (valueOf P L g w { d with l1 := pw P.extra_topk })) := by
  ldp_at (wg0_entry_code 176) (.int .b 64) 144 3003 8 (P.extraTopkLenBase.getD 0)
  refine certThen (q := 183) (H := factsFrom (ctlLive 183) (valueOf P L g w d))
    ⟨2, (extraPtrBranch d true h).weaken_end ?_⟩ ?_
  · intro R hR
    exact holds_factsFrom_mono hR.2 (by decide +kernel)
  · ldp_at (wg0_entry_code 183) (.int .b 32) 120 2882 4 P.extra_topk
    refine certThen (q := 184) (H := lenSetupFacts P L g w 184 { d with l1 := pw P.extra_topk })
      ⟨0, ?_⟩ ⟨14, lenSetup _⟩
    intro t ht
    exact ⟨t, rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
      lenBInputs d (pw P.extra_topk) (by decide +kernel) (atHolds ht)⟩

/-- The step over the first length's load. -/
theorem lenA_succ (hp : Pre P L m) (d : D) (x : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 176
      (factsFrom (ctlLive 176) (valueOf P L g w { d with l0 := x }))
      ((sites P L g w).pc (afterA P { d with l0 := x }))
      (facts P L g w (afterA P { d with l0 := x })) := by
  cases h : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · rw [show afterA P { d with l0 := x } = { d with l0 := x, site := .lenB } by
      simp only [afterA, h, Bool.false_eq_true, ↓reduceIte]]
    exact segA_lenB hp _ h
  · rw [show afterA P { d with l0 := x } = { d with l0 := x, site := .bwait, l1 := pw P.extra_topk }
      by simp only [afterA, h, ↓reduceIte]]
    exact segA_bwait hp _ h

theorem lenA_land (hp : Pre P L m) (d : D) (hs : d.site = .lenA) (x : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 169
      ((2881, Value.bits 32 x) :: facts P L g w d)
      ((sites P L g w).pc (afterA P { d with l0 := x }))
      (facts P L g w (afterA P { d with l0 := x })) := by
  have h1 := lenA_seg1 (P := P) (L := L) (g := g) (w := w) d x hs
  have h2 := lenA_succ (P := P) (L := L) (g := g) (w := w) hp d x
  obtain ⟨n1, s1⟩ := h1
  obtain ⟨n2, s2⟩ := h2
  exact ⟨n1 + n2, Seg.comp s1 s2⟩

theorem code_sub : (sites P L g w).sub = fun d => d.el := rfl

theorem code_acc : (sites P L g w).acc = D.acc := rfl

theorem code_inv : (sites P L g w).inv = fun d => d.el < elems d.site := rfl

theorem afterA_sub (d : D) : (sites P L g w).sub (afterA P d) = d.el := by
  rw [code_sub]; exact afterA_el d

theorem afterA_acc (d : D) (he : d.el = 0) : (sites P L g w).acc (afterA P d) = [] := by
  rw [code_acc]; exact acc_nil ((afterA_el d).trans he)

theorem afterA_inv (d : D) (he : d.el = 0) : (sites P L g w).inv (afterA P d) := by
  rw [code_inv]; show (afterA P d).el < elems (afterA P d).site
  rw [afterA_el, he]; exact elems_pos _

/-- **A length load**: the strict step, from the instruction's code lemma `hc`. -/
theorem stepAt_ncS {d : D} {pc r : Nat} {a : MemAccess} {base wd : Nat} {sp : Space}
    {f : BitVec 64 → D} (hpc : d.site.pc = pc) (hc : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hru : a.rule = some .threadAccess)
    (hloc : a.locSpace? = some sp) (hb : a.addr.base = .reg base wd) (hk : a.kind = .load)
    (hsem : a.sem = .weak) (hnc : a.nc = true) (hr : a.regs = [r]) (he : d.el = 0)
    (hn : ∀ x bs, (sites P L g w).next d ⟨pc, .nc x bs⟩ = ncWordNext f bs)
    (hoff : r ∉ ctlLive pc)
    (hsub : ∀ x, (f x).el = 0) (hinv : ∀ x, (f x).el < elems (f x).site)
    (hok : ∀ x, ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      ((r, .bits 32 x) :: facts P L g w d) ((sites P L g w).pc (f x))
      (facts P L g w (f x))) :
    (sites P L g w).toInline.StepAt d := by
  subst hpc
  have h : (sites P L g w).toInline.StepAt d := by
    refine strictWordSite (C := (sites P L g w).toInline) (dst := f)
      (facts := facts P L g w) hc hl trivial hru hloc hb hk hsem hnc hr hn
      (not_mem_factsFrom hoff) ?_ ?_ hinv hok
    · intro t ht
      exact ⟨ht.1, ht.2.1.trans he, ht.2.2.1.trans (by simp [D.acc, he]), ht.2.2.2⟩
    · intro x t ht
      exact ⟨ht.1, ht.2.1.trans (hsub x).symm,
        ht.2.2.1.trans (by simp [D.acc, hsub x]), ht.2.2.2⟩
  exact h

theorem stepAt_lenAS (hp : Pre P L m) (d : D) (hs : d.site = .lenA) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  refine stepAt_ncS (pc := 168) (r := 2881) (f := fun x => afterA P { d with l0 := x })
    (by rw [hs]; rfl) Shard0.code_load_2 rfl rfl rfl rfl rfl rfl rfl rfl he ?_ (by decide +kernel)
    (fun x => (afterA_el { d with l0 := x }).trans he)
    (fun _ => afterA_inv (L := L) (g := g) (w := w) _ he)
    (lenA_land (g := g) (w := w) hp d hs)
  intro x bs
  simp only [sites, succ, hs, ncWord, ncWordNext]
  rfl

theorem stepAt_lenBS (d : D) (hs : d.site = .lenB) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  refine stepAt_ncS (f := fun x => { d with site := .bwait, l1 := x }) (by rw [hs]; rfl)
    Shard0.code_load_3 rfl rfl rfl rfl rfl rfl rfl rfl he ?_ (by decide +kernel)
    (fun _ => he) (fun _ => he.symm ▸ elems_pos .bwait) (fun x => lenB_seg d x hs)
  intro x bs
  simp only [sites, succ, hs, ncWord, ncWordNext]
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict segment after the sink's load

`sinkSegS`: from the control facts at pc 158 to the site after the sink (`afterSink`): the batch
test, then the first length's load or parameter. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

set_option hygiene false in
local macro "ldp_at " c:term:max ty:term:max off:term:max d:term:max n:term:max x:term:max :
    tactic => `(tactic| (
  refine ldp_ex (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (by repeat (first | exact mem_factsFrom_eq (by decide +kernel) rfl |
      apply List.mem_cons_of_mem))
    (by simp only [List.map_cons, factsFrom_keys]; decide +kernel) ?_))

private theorem sinkBeyond (d : D) (h : scmp .ge .s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 160 (factsFrom (ctlLive 160) (valueOf P L g w d))
      (finish w d).site.pc (facts P L g w (finish w d)) := by
  let F := factsFrom (ctlLive 160) (valueOf P L g w d)
  let G := [(129, Value.pred (scmpi .ne .b w 0))]
  have hb : (71, Value.pred true) ∈ F :=
    mem_factsFrom_eq (by decide +kernel)
      (by change Value.pred (scmp .ge .s (r2W L g) (pw P.b)) = _; rw [h])
  have htest : Seg kernel Assumptions.all L g 1 1836 F 1837 G := by
    dsimp only [F, G]
    intro t ht
    cert_path_frame ht
  have hbranch := (exactBranch true (mla_code% 160) bra_rule noSegments.segFreePc hb).comp htest
  cases hw : scmpi .ne .b w 0
  · have hmem : (129, Value.pred false) ∈ G := by
      rw [← hw]
      exact List.mem_cons_self
    simp only [finish, hw, Bool.false_eq_true, ↓reduceIte]
    refine certThen ⟨3, hbranch.comp (exactBranch false (mla_code% 1837)
      bra_rule noSegments.segFreePc hmem)⟩ ⟨2, ?_⟩
    wg0_cert_seg
  · have hmem : (129, Value.pred true) ∈ G := by
      rw [← hw]
      exact List.mem_cons_self
    simp only [finish, hw, ↓reduceIte]
    refine ⟨3, (hbranch.comp (exactBranch true (mla_code% 1837)
      bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
    intro R _
    change Holds R []
    trivial

theorem sinkSegS (hp : Pre P L m) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 158 (factsFrom (ctlLive 158) (valueOf P L g w d))
      ((sites P L g w).pc (afterSink P L g w d)) (facts P L g w (afterSink P L g w d)) := by
  ldp_at (wg0_entry_code 158) (.int .b 32) 0 933 4 P.b
  refine certThen (q := 160) (H := factsFrom (ctlLive 160) (valueOf P L g w d))
    ⟨1, by wg0_cert_seg⟩ ?_
  cases h1 : scmp .ge .s (r2W L g) (pw P.b)
  · refine certPredicate (p := 71) (c := scmp .ge .s (r2W L g) (pw P.b)) (c' := false)
      (mem_factsFrom_eq (by decide +kernel) rfl) h1 ?_
    refine certThen (q := 163) (H := factsFrom (ctlLive 163) (valueOf P L g w d))
      (by cert_span using wg0_cert_seg) ?_
    ldp_at (wg0_entry_code 163) (.int .b 64) 80 3002 8 (P.topkLenBase.getD 0)
    refine certThen (q := 165) (H := factsFrom (ctlLive 165) (valueOf P L g w d))
      ⟨1, by wg0_cert_seg⟩ ?_
    cases h2 : eqz64 (pw8 (P.topkLenBase.getD 0))
    · rw [show afterSink P L g w d = { d with site := .lenA } by
        simp only [afterSink, h1, h2, Bool.false_eq_true, ↓reduceIte]]
      refine certPredicate (p := 72) (c := eqz64 (pw8 (P.topkLenBase.getD 0))) (c' := false)
        (mem_factsFrom_eq (by decide +kernel) rfl) h2 ?_
      dsimp only [sites, facts, Site.pc]
      cert_span using wg0_cert_seg
    · rw [show afterSink P L g w d = afterA P { d with l0 := pw P.topk } by
        simp only [afterSink, h1, h2, Bool.false_eq_true, ↓reduceIte]]
      refine certPredicate (p := 72) (c := eqz64 (pw8 (P.topkLenBase.getD 0))) (c' := true)
        (mem_factsFrom_eq (by decide +kernel) rfl) h2 ?_
      refine certThen (q := 170) (H := factsFrom (ctlLive 170) (valueOf P L g w d))
        (by cert_span using wg0_cert_seg) ?_
      ldp_at (wg0_entry_code 170) (.int .b 32) 40 2881 4 P.topk
      refine certThen
        (q := 171) (H := lenSetupFacts P L g w 171 { d with l0 := pw P.topk }) ⟨0, ?_⟩ ?_
      · intro t ht
        exact ⟨t, rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
          lenAInputs d (pw P.topk) (by decide +kernel) (atHolds ht)⟩
      · exact certThen ⟨5, lenMainPad _⟩ (lenA_succ hp d (pw P.topk))
  · rw [show afterSink P L g w d = finish w d by simp only [afterSink, h1, ↓reduceIte]]
    exact sinkBeyond d h1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict segments of the row guard (pcs 1159-1161)

From the control facts after the row-sum read: the head bound's parameter load, the comparison and
the branch, to the LSE computation (pc 1162) or over it (pc 1179). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

set_option hygiene false in
local macro "ldp_at " c:term:max ty:term:max off:term:max d:term:max n:term:max x:term:max :
    tactic => `(tactic| (
  refine ldp_ex (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (by repeat (first | exact mem_factsFrom_eq (by decide +kernel) rfl |
      apply List.mem_cons_of_mem))
    (by simp only [List.map_cons, factsFrom_keys]; decide +kernel) ?_))

/-- The row is inside the heads: the stretch falls through to pc 1162. -/
theorem eldSegSF (hp : Pre P L m) (d : D) (h : scmp .ge .s (r5W L g) (pw 64) = false) :
    ∃ n, Seg kernel Assumptions.all L g n 1159 (factsFrom (ctlLive 1159) (valueOf P L g w d))
      1162 (factsFrom (ctlLive 1162) (valueOf P L g w d)) := by
  ldp_at (mla_code% 1159) (.int .b 32) 8 1729 4 64
  refine certThen (q := 1161) (H := factsFrom (ctlLive 1161) (valueOf P L g w d))
    (by cert_span using wg0_cert_seg) ?_
  refine certPredicate (p := 118) (c := scmp .ge .s (r5W L g) (pw 64)) (c' := false)
    (mem_factsFrom_eq (by decide +kernel) rfl) h ?_
  cert_span using wg0_cert_seg

/-- The row is beyond the heads: the stretch jumps to pc 1179. -/
theorem eldSegST (hp : Pre P L m) (d : D) (h : scmp .ge .s (r5W L g) (pw 64) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1159 (factsFrom (ctlLive 1159) (valueOf P L g w d))
      1179 (factsFrom (ctlLive 1179) (valueOf P L g w d)) := by
  ldp_at (mla_code% 1159) (.int .b 32) 8 1729 4 64
  refine certThen (q := 1161) (H := factsFrom (ctlLive 1161) (valueOf P L g w d))
    (by cert_span using wg0_cert_seg) ?_
  refine certPredicate (p := 118) (c := scmp .ge .s (r5W L g) (pw 64)) (c' := true)
    (mem_factsFrom_eq (by decide +kernel) rfl) h ?_
  cert_span using wg0_cert_seg

/-- The stretch after the logarithm's run, to the LSE store (pc 1178). -/
theorem lseSegS (hp : Pre P L m) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 1167 (factsFrom (ctlLive 1167) (valueOf P L g w d))
      1178 (factsFrom (ctlLive 1178) (valueOf P L g w d)) := by
  ldp_at (mla_code% 1167) (.int .b 64) 96 3566 8 P.lseBase
  refine certThen (q := 1169) (H := factsFrom (ctlLive 1169) (valueOf P L g w d))
    (by cert_span using wg0_cert_seg) ?_
  ldp_at (mla_code% 1169) (.int .b 32) 180 1734 4 (P.s_q * 64)
  refine certThen (q := 1171) (H := factsFrom (ctlLive 1171) (valueOf P L g w d))
    (by cert_span using wg0_cert_seg) ?_
  ldp_at (mla_code% 1171) (.int .b 32) 184 1735 4 64
  cert_span using wg0_cert_seg

/-- The stretch over the LSE computation, to the poll (pc 1184). -/
theorem wsvSegS (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 1179 (factsFrom (ctlLive 1179) (valueOf P L g w d))
      1184 (factsFrom (ctlLive 1184) (valueOf P L g w d)) := by
  cert_span using wg0_cert_seg

/-- The grid-dependency instruction (pc 1188) keeps the control facts. -/
theorem gridSegS (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 1188 (factsFrom (ctlLive 1188) (valueOf P L g w d))
      1189 (factsFrom (ctlLive 1189) (valueOf P L g w d)) := by
  cert_span using wg0_cert_seg

/-- The descriptor address (pc 1197, under `Pre`) and the staging test (pc 1198), up to the pair
move (pc 1199). -/
theorem facSegS (hp : Pre P L m) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 1197 (factsFrom (ctlLive 1197) (valueOf P L g w d))
      1199 (factsFrom (ctlLive 1199) (valueOf P L g w d)) := by
  refine certThen (q := 1198) ⟨1, fun t ht => ⟨_, run_paramAdd (pc := 1197) (k := 512)
    (mla_code% 1197) ht (by decide) (holds_mem (atHolds ht) (mem_factsFrom_eq
      (by decide +kernel) rfl)) hp.param1Object (by decide),
    At.set ht (fresh_live (by decide +kernel))⟩⟩ ?_
  cert_span using wg0_cert_seg

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

public section

/-! # Warpgroup 0's strict steps: the dispatcher over the sites without data windows

`stepAtS`: every state at element 0 of a site with a pure control window has an exact step
(`Code.StepAt`). The sites with data windows (`sitePure = false`) are the strict data steps'. -/

/-! # Warpgroup 0's strict steps at the end of a block and at the exit -/

/-! # Warpgroup 0's strict steps at the sites without data (1) -/

/-! # Warpgroup 0's strict steps at the Tensor Memory loads -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option hygiene false in
/-- A tensor-memory load site's strict step: `stepAt_tcLdS` at `pc`, next state `dn`. -/
local macro "tcLd_site " n:ident " : " site:term " => " pc:num s:term:max c:ident : command =>
  `(theorem $n (d : D) (hs : d.site = $site) (he : d.el = 0) :
      (sites P L g w).toInline.StepAt d := by
      w0s_state d
      simp only at hs he
      subst he hs
      refine stepAt_tcLdS (pc := $pc) (dn := ⟨$s, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩)
        rfl $c (fun _ h => by cases h) (fun _ _ => rfl) rfl rfl (by decide +kernel)
        Nat.one_pos ?_
      dsimp only [sites, facts, Site.pc]
      cert_span using wg0_cert_seg)

tcLd_site stepAt_sldfalse0S : .sld false 0 => 278 (.sld false 1) Shard0.code_tc_3
tcLd_site stepAt_sldfalse1S : .sld false 1 => 280 (.sldw) Shard0.code_tc_4
tcLd_site stepAt_sldtrue0S : .sld true 0 => 283 (.sld true 1) Shard0.code_tc_5
tcLd_site stepAt_sldtrue1S : .sld true 1 => 285 (.sldw) Shard0.code_tc_6

theorem stepAt_sldS (a : Bool) (k : Fin 2) (d : D) (hs : d.site = .sld a k) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases k <;> cases a
  · exact stepAt_sldfalse0S d hs he
  · exact stepAt_sldtrue0S d hs he
  · exact stepAt_sldfalse1S d hs he
  · exact stepAt_sldtrue1S d hs he

tcLd_site stepAt_rld0S : .rld 0 => 716 (.rldw 0) Shard1.code_tc_10
tcLd_site stepAt_rld1S : .rld 1 => 817 (.rldw 1) Shard1.code_tc_14
tcLd_site stepAt_rld2S : .rld 2 => 918 (.rldw 2) Shard1.code_tc_18
tcLd_site stepAt_rld3S : .rld 3 => 1019 (.rldw 3) Shard1.code_tc_22

theorem stepAt_rldS (c : Fin 4) (d : D) (hs : d.site = .rld c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_rld0S d hs he
  · exact stepAt_rld1S d hs he
  · exact stepAt_rld2S d hs he
  · exact stepAt_rld3S d hs he

tcLd_site stepAt_old0S : .old 0 => 1201 (.oldw 0) Shard2.code_tc_28
tcLd_site stepAt_old1S : .old 1 => 1361 (.oldw 1) Shard2.code_tc_30
tcLd_site stepAt_old2S : .old 2 => 1519 (.oldw 2) Shard2.code_tc_32
tcLd_site stepAt_old3S : .old 3 => 1676 (.oldw 3) Shard3.code_tc_34

theorem stepAt_oldS (c : Fin 4) (d : D) (hs : d.site = .old c) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  fin_cases c
  · exact stepAt_old0S d hs he
  · exact stepAt_old1S d hs he
  · exact stepAt_old2S d hs he
  · exact stepAt_old3S d hs he

theorem stepAt_tcfaS (d : D) (hs : d.site = .tcfa) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  w0s_state d
  simp only at hs he
  subst he hs
  let src : D := ⟨.tcfa, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  let dst : D := ⟨.sld (scmpi .gt .s w 1) 0, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  have step : (sites P L g w).toInline.StepAt src := by
    refine scalarAdvanceStep (dn := dst) Shard0.code_tc_2 rfl
      (tcPlainContinues (.inl rfl)) (fun _ => rfl) rfl rfl Nat.one_pos ?_
    have hmem : (76, Value.pred (scmpi .gt .s w 1)) ∈ facts P L g w src :=
      mem_factsFrom_eq (show 76 ∈ ctlLive 275 by decide +kernel) rfl
    cases h : scmpi .gt .s w 1
    · have hmem' : (76, Value.pred false) ∈ facts P L g w src := h ▸ hmem
      refine certThen ⟨1, exactBranch false (mla_code% 276)
        bra_rule noSegments.segFreePc hmem'⟩ ⟨1, ?_⟩
      dsimp only [src, dst, facts, Site.pc]
      rw [h]
      wg0_cert_seg
    · have hmem' : (76, Value.pred true) ∈ facts P L g w src := h ▸ hmem
      refine certThen ⟨1, exactBranch true (mla_code% 276)
        bra_rule noSegments.segFreePc hmem'⟩ ⟨1, ?_⟩
      dsimp only [src, dst, facts, Site.pc]
      rw [h]
      wg0_cert_seg
  exact step

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

private theorem strictPoll {d : D} {dst : Bool → D} {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (hfree : ∀ q ∈ facts P L g w d, q.1 ≠ p)
    (hd : d.el = 0) (hdn : ∀ ok, (dst ok).el = 0) (hi : ∀ ok, (dst ok).el < elems (dst ok).site)
    (hn : ∀ m q ok scope, succ P L g w d ⟨d.site.pc, .wait m q ok acq scope⟩ =
      some (some (dst ok)))
    (hs : ∀ ok, ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((p, .pred ok) :: facts P L g w d) (dst ok).site.pc (facts P L g w (dst ok))) :
    (sites P L g w).toInline.StepAt d where
  site _ := ⟨_, hc, rfl, trivial⟩
  step := by
    intro t e u i hat _ hci hf
    obtain rfl := Option.some.inj (hci.symm.trans hc)
    obtain ⟨m, q, ok, scope, rfl, rfl⟩ := pollFiring hf
    have ht : At t d.site.pc (facts P L g w d) :=
      ⟨hat.1, hat.2.1.trans hd, hat.2.2.1.trans (by simp [D.acc, hd]), hat.2.2.2⟩
    obtain ⟨n, hpath⟩ := hs ok
    obtain ⟨v, hrun, hv⟩ := hpath _ (ht.set hfree)
    exact .inl (.inr ⟨dst ok, v, hn m q ok scope, V5.Core.run_rtg hrun,
      ⟨hv.1, hv.2.1.trans (hdn ok).symm,
        hv.2.2.1.trans (by simp [D.acc, hdn ok]), hv.2.2.2⟩, hi ok⟩)

set_option hygiene false in
local macro "wg0_strict_poll " checked:term:max " from " site:term:max
    " to " target:term : tactic => `(tactic| (
  w0s_state d
  simp only at hs he
  subst he hs
  let d : D := ⟨$site, 0, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  have h : (sites P L g w).toInline.StepAt d := by
    refine strictPoll (dst := fun ok => if ok then {d with site := $target} else d)
      $checked (by fresh_fact) rfl (fun ok => by cases ok <;> rfl)
      (fun ok => by cases ok <;> exact Nat.one_pos) (fun _ _ _ _ => rfl) ?_
    intro ok
    cases ok <;> cert_span using wg0_cert_seg
  exact h))

set_option hygiene false in
local macro "wg0_scalar_store " checked:term:max " to " target:term : tactic => `(tactic| (
  w0s_state d
  simp only at hs he
  subst he hs
  refine stepAt_stS (n := 1) (gd := none) (s := $target) rfl $checked rfl rfl rfl rfl
    (fun _ h => by cases h) trivial Nat.one_pos (fun _ => rfl) ?_
  cert_span using wg0_cert_seg))

/-- The named barrier. -/
w0s_advance stepAt_bar0S : .bar0 by barSyncNext

/-- The valid-mask poll. -/
theorem stepAt_wvS (d : D) (hs : d.site = .wv) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  wg0_strict_poll Shard0.code_mbarWait_0 from .wv to .wq

/-- The QK poll. -/
theorem stepAt_wqS (d : D) (hs : d.site = .wq) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  wg0_strict_poll Shard0.code_mbarWait_1 from .wq to .tcfa

/-- The wait of the score loads. -/
w0s_advance stepAt_sldwS : .sldw by (tcPlainContinues (.inr (.inr rfl)))

/-- The fence after the score loads. -/
w0s_advance stepAt_tcfbS : .tcfb by (tcPlainContinues (.inr (.inl rfl)))

/-- The max store. -/
theorem stepAt_mstS (d : D) (hs : d.site = .mst) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  wg0_scalar_store Shard1.code_store_8 to .bar2

/-- The second barrier. -/
w0s_advance stepAt_bar2S : .bar2 by
  (fun hf => V5.Core.fires_async_next (op := .barSyncN _ _ _) trivial hf)

/-- The valid-mask arrival. -/
w0s_advance stepAt_arrVS : .arrV by mbarArriveContinues

/-- The rescale arm's closing fence. -/
w0s_advance stepAt_rsfbS : .rsfb by (tcPlainContinues (.inr (.inl rfl)))

/-- The proxy fence. -/
w0s_advance stepAt_fpxS : .fpx by proxyContinues

/-- The epilogue's first barrier. -/
w0s_advance stepAt_ebar0S : .ebar0 by
  (fun hf => V5.Core.fires_async_next (op := .barSyncN _ _ _) trivial hf)

/-- The epilogue's store. -/
theorem stepAt_estS (d : D) (hs : d.site = .est) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  wg0_scalar_store (mla_code% 1155) to .ebar1

/-- The epilogue's second barrier. -/
w0s_advance stepAt_ebar1S : .ebar1 by
  (fun hf => V5.Core.fires_async_next (op := .barSyncN _ _ _) trivial hf)

/-- The LSE store. -/
theorem stepAt_lseS (d : D) (hs : d.site = .lse) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  wg0_scalar_store (mla_code% 1178) to .wsv

/-- The poll before the output. -/
theorem stepAt_wsvS (d : D) (hs : d.site = .wsv) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  wg0_strict_poll Shard2.code_mbarWait_2 from .wsv to .efa

/-- The commit. -/
w0s_advance stepAt_commitS : .commit by bulkCommitContinues

/-- The final barrier. -/
w0s_branch stepAt_ebarS : .ebar after (finish w) at 1837 testing 129
  reducing finish with (scmpi .ne .b w 0)

/-- The deallocation. -/
w0s_advance stepAt_deallocS : .dealloc by
  (fun hf => V5.Core.fires_async_next (op := .tcDealloc _ _ _) trivial hf)

/-- The bulk wait. -/
w0s_advance stepAt_bwaitS : .bwait by Wg0V5.waitNext

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- **The exit**: no event follows. -/
theorem stepAt_exitS (d : D) (hs : d.site = .exit) : (sites P L g w).toInline.StepAt d := by
  have hp : (sites P L g w).pc d = 3611 := by show d.site.pc = 3611; rw [hs]; rfl
  refine ⟨fun _ => ⟨⟨none, .ret⟩, ReturnV5.code hp, rfl, trivial⟩,
    fun ins _ _ hc hf => ?_⟩
  exact (ReturnV5.noContinuation hp hc hf).elim

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The sites whose window to the next event touches no data register. -/
@[expose]
def sitePure : Site → Bool
  | .smr | .sink | .arrL | .vm | .bar1 | .mld | .vote | .rsf | .eld | .efa | .arrS => false
  | .pld _ | .rldw _ | .oldw _ => false
  | .pst k => k.val == 7
  | _ => true

/-- **Warpgroup 0's strict steps at the pure sites.** -/
theorem stepAtS (hp : Pre P L m) (d : D) (hpu : sitePure d.site = true) (he : d.el = 0) :
    (sites P L g w).toInline.StepAt d := by
  cases hs : d.site <;> rw [hs] at hpu <;> try exact absurd hpu (by decide)
  case pld _ => exact absurd hpu (by simp [sitePure])
  case rldw _ => exact absurd hpu (by simp [sitePure])
  case oldw _ => exact absurd hpu (by simp [sitePure])
  case lenA => exact stepAt_lenAS hp d hs he
  case lenB => exact stepAt_lenBS d hs he
  case bwait => exact stepAt_bwaitS d hs he
  case bar0 => exact stepAt_bar0S d hs he
  case wv => exact stepAt_wvS d hs he
  case wq => exact stepAt_wqS d hs he
  case tcfa => exact stepAt_tcfaS d hs he
  case sld a k => exact stepAt_sldS a k d hs he
  case sldw => exact stepAt_sldwS d hs he
  case tcfb => exact stepAt_tcfbS d hs he
  case pst k =>
    obtain rfl : k = 7 := Fin.ext (by simpa [sitePure] using hpu)
    exact stepAt_pst7S d hs he
  case mst => exact stepAt_mstS d hs he
  case bar2 => exact stepAt_bar2S d hs he
  case arrV => exact stepAt_arrVS d hs he
  case ost k => exact stepAt_ostS k d hs
  case rld c => exact stepAt_rldS c d hs he
  case rst c => exact stepAt_rstS c d hs he
  case rstw c => exact stepAt_rstwS c d hs he
  case rsfb => exact stepAt_rsfbS d hs he
  case fpx => exact stepAt_fpxS d hs he
  case ebar0 => exact stepAt_ebar0S d hs he
  case est => exact stepAt_estS d hs he
  case ebar1 => exact stepAt_ebar1S d hs he
  case lse => exact stepAt_lseS d hs he
  case wsv => exact stepAt_wsvS d hs he
  case old c => exact stepAt_oldS c d hs he
  case ost2 c k => exact stepAt_ost2S c k d hs
  case ofpx c => exact stepAt_ofpxS c d hs he
  case obar c => exact stepAt_obarS c d hs he
  case oel c => exact stepAt_oelS c d hs he
  case otma c => exact stepAt_otmaS c d hs he
  case commit => exact stepAt_commitS d hs he
  case ebar => exact stepAt_ebarS d hs he
  case dealloc => exact stepAt_deallocS d hs he
  case exit => exact stepAt_exitS d hs

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

-- domain: valid-rows
public section

/-! # Warpgroup 0's strict window after the `setmaxnreg` (pcs 104 to the next site)

The staging stretch (`stageSegS`), the scale word and the sink's base pointer (`ld.param`, pcs 146
and 147), the two tests that skip the sink's load (pcs 148-153), and from pc 158 the sink-less
stretch (`sinkSegS`). The scale word and the sink word `-inf` are carried to the end. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- One local instruction that writes the register `d` of the table: the exact piece. -/
theorem segS_live {live : Nat → List Nat} {val : Nat → Value} {pc d : Nat} {op : Op}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true) (hd : d ∉ live pc)
    (hlive : ∀ x ∈ live (pc + 1), x ∈ d :: live pc)
    (hex : ∀ t, At t pc (factsFrom (live pc) val) →
      execLocalA Assumptions.all L g t op = .ok (PTX.next (setReg t d (val d)))) :
    ∃ n, Seg kernel Assumptions.all L g n pc (factsFrom (live pc) val) (pc + 1)
      (factsFrom (live (pc + 1)) val) := by
  refine ⟨1, fun t ht => ?_⟩
  refine ⟨_, runOneLocal hc hl ht (hex t ht), ?_⟩
  have hs := At.set (v := val d) ht (not_mem_factsFrom hd)
  obtain ⟨-, -, -, -, hsR⟩ := id hs
  refine At.mono hs (holds_of_pointwise fun x hx => holds_mem hsR ?_)
  rcases List.mem_cons.mp (hlive x hx) with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (mem_factsFrom h)

set_option hygiene false in
/-- One pointer addition of the immediate `k` at `pc` (code lemma `c`) from register `r`. -/
macro "st_addS " c:term:max r:term:max k:term:max : tactic => `(tactic| (
  refine segS_live (live := ctlLive) (val := valueOf P L g w d) (d := $r) $c rfl
    (by decide +kernel) (by decide +kernel) fun t ht => ?_
  obtain ⟨hpc, -, -, -, hR⟩ := ht
  rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt (fun a ha =>
    asms_localRule_int (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (Assumptions.peerPackRule_of_none (by rw [hpc]; rfl)) a ha)]
  exact V5.Core.execLocal_add_genericSharedPtr (k := $k)
    (holds_mem hR (mem_factsFrom (by decide +kernel))) (by omega) (by decide) (by decide)))

/-- **The staging stretch, exactly** (pcs 104-145): the `cvta.shared` needs the thread to be
launched. -/
theorem stageSegS (hp : Pre P L m) (hg : g < L.threads ∧ g / L.block < L.grid) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 104 (vF P L g w 103 d) 146 (vF P L g w 146 d) := by
  have hs := sharedBase_lt hp
  have hq := stQuad_lt L g
  refine certThen (q := 110) (H := vF P L g w 110 d) (by cert_span using wg0_cert_seg) ?_
  refine certThen (q := 111) (H := vF P L g w 111 d) ?_ ?_
  · refine segS_live (live := ctlLive) (val := valueOf P L g w d) (d := 3111)
      (wg0_entry_code 110) rfl
      (by decide +kernel) (by decide +kernel) fun t ht => ?_
    obtain ⟨hpc, -, -, -, hR⟩ := ht
    have hr := holds_mem hR (mem_factsFrom (r := 3110) (by decide +kernel))
    change t.regs 3110 = some (.bits 64 (zext (sbw L))) at hr
    rw [zext_sbw hp] at hr
    rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt (localRule_none_addr t _)]
    exact V5.Core.execLocal_cvta_shared hr (by omega) hg.1 hg.2
  refine certThen (q := 113) (H := vF P L g w 113 d) (by cert_span using wg0_cert_seg) ?_
  refine certThen (q := 114) (H := vF P L g w 114 d) ?_ ?_
  · refine segS_live (live := ctlLive) (val := valueOf P L g w d) (d := 3113)
      (wg0_entry_code 113) rfl
      (by decide +kernel) (by decide +kernel) fun t ht => ?_
    obtain ⟨hpc, -, -, -, hR⟩ := ht
    have hq' := holds_mem hR (mem_factsFrom (r := 3112) (by decide +kernel))
    change t.regs 3112 = some (.bits 64 (stQuad L g)) at hq'
    have hq'' : t.regs 3112 = some (.bits 64 (BitVec.ofNat 64 (stQuad L g).toNat)) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq'
    rw [V5.Cert.execLocalA_of_noSeg_noRule noSegments.segFreeAt
      (fun a ha => asms_localRule_int (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) (Assumptions.peerPackRule_of_none (by rw [hpc]; rfl)) a ha)]
    exact V5.Core.execLocal_add_genericSharedPtr_reg
      (holds_mem hR (mem_factsFrom (r := 3111) (by decide +kernel)))
      hq'' (by omega) (by omega)
  refine certThen (q := 115) (H := vF P L g w 115 d)
    (by st_addS (wg0_entry_code 114) 3114 65536) ?_
  refine certThen (q := 118) (H := vF P L g w 118 d)
    ⟨3, stageSwizzle hp d 0⟩ ?_
  refine certThen (q := 119) (H := vF P L g w 119 d)
    (by st_addS (wg0_entry_code 118) 3117 65552) ?_
  refine certThen (q := 122) (H := vF P L g w 122 d)
    ⟨3, stageSwizzle hp d 1⟩ ?_
  refine certThen (q := 123) (H := vF P L g w 123 d)
    (by st_addS (wg0_entry_code 122) 3120 65568) ?_
  refine certThen (q := 126) (H := vF P L g w 126 d)
    ⟨3, stageSwizzle hp d 2⟩ ?_
  refine certThen (q := 127) (H := vF P L g w 127 d)
    (by st_addS (wg0_entry_code 126) 3123 65584) ?_
  refine certThen (q := 130) (H := vF P L g w 130 d)
    ⟨3, stageSwizzle hp d 3⟩ ?_
  refine certThen (q := 131) (H := vF P L g w 131 d)
    (by st_addS (wg0_entry_code 130) 3126 65600) ?_
  refine certThen (q := 134) (H := vF P L g w 134 d)
    ⟨3, stageSwizzle hp d 4⟩ ?_
  refine certThen (q := 135) (H := vF P L g w 135 d)
    (by st_addS (wg0_entry_code 134) 3129 65616) ?_
  refine certThen (q := 138) (H := vF P L g w 138 d)
    ⟨3, stageSwizzle hp d 5⟩ ?_
  refine certThen (q := 139) (H := vF P L g w 139 d)
    (by st_addS (wg0_entry_code 138) 3132 65632) ?_
  refine certThen (q := 142) (H := vF P L g w 142 d)
    ⟨3, stageSwizzle hp d 6⟩ ?_
  refine certThen (q := 143) (H := vF P L g w 143 d)
    (by st_addS (wg0_entry_code 142) 3135 65648) ?_
  exact ⟨3, stageSwizzle hp d 7⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

set_option hygiene false in
local macro "ldp_at " c:term:max ty:term:max off:term:max d:term:max n:term:max x:term:max :
    tactic => `(tactic| (
  refine ldp_ex (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (by repeat (first | exact mem_factsFrom_eq (by decide +kernel) rfl |
      apply List.mem_cons_of_mem))
    (by simp only [List.map_cons, factsFrom_keys]; decide +kernel) ?_))

/-- The positions of the stretches after the sink's tests (the staging's data frame). -/
@[expose]
def smrS : List Nat :=
  [147, 148, 149, 150, 151, 152, 153, 154, 155, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 167, 170, 171, 172, 173, 174,
   175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 187, 188,
   189, 190, 191, 192, 193, 194, 195, 196, 197, 1836, 1837, 1838, 1839]

/-- The scale word and the sink word `-inf`. -/
@[expose]
def smrData (L : Launch) : List (Nat × Value) :=
  [(467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4))),
   (2880, w32 (BitVec.ofNat 64 4286578688))]

/-- Carry the data registers through a checked set of control instructions. -/
theorem frameControl {F G H : List (Nat × Value)} {S : List Nat} {n s b : Nat}
    (hframe : checkRegisterWindow kernel S (H.map Prod.fst) = true)
    (hstart : (S.contains s || eventBoundary kernel s) = true)
    (h : Seg kernel Assumptions.all L g n s F b G) :
    Seg kernel Assumptions.all L g n s (F ++ H) b (G ++ H) := by
  intro t ht
  obtain ⟨hc, hd⟩ := (holds_append _ _ _).mp ht.2.2.2.2
  obtain ⟨u, hrun, hu⟩ := h t (At.mono ht hc)
  have hdata := registerWindowFacts rulesFrame hframe (fun _ _ => noSegments.segFreePc)
    (ht.1 ▸ hstart) hd (V5.Core.run_rtg hrun)
  exact ⟨u, hrun, At.mono hu ((holds_append _ _ _).mpr ⟨hu.2.2.2.2, hdata⟩)⟩

/-- From pc 158 on, with the scale word and the sink word carried. -/
theorem smrArm (hp : Pre P L m) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 158 (smrData L ++ factsFrom (ctlLive 158)
      (valueOf P L g w d)) ((sites P L g w).pc (afterSink P L g w d))
      (facts P L g w (afterSink P L g w d) ++ smrData L) := by
  obtain ⟨n, h⟩ := sinkSegS (w := w) hp d
  have hf := frameControl (H := smrData L) (S := smrS)
    (by simp only [smrData, List.map_cons, List.map_nil]; kernel_rfl) (by kernel_rfl) h
  exact ⟨n, hf.weaken_start fun R hR => by
    obtain ⟨hd, hc⟩ := (holds_append _ _ _).mp hR
    exact (holds_append _ _ _).mpr ⟨hc, hd⟩⟩

theorem smr_v2880 (d : D) :
    valueOf P L g w d 2880 = w32 (BitVec.ofNat 64 4286578688) := rfl

/-- The facts at a later position, from those at the checkpoint of the tests. -/
theorem smrStart {R : Nat → Option Value} {pc : Nat} {d : D}
    (h : Holds R ((467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4))) ::
      factsFrom (ctlLive pc) (valueOf P L g w d))) (h2880 : 2880 ∈ ctlLive pc)
    {pc' : Nat} (hs : ∀ r ∈ ctlLive pc', r ∈ ctlLive pc) :
    Holds R (smrData L ++ factsFrom (ctlLive pc') (valueOf P L g w d)) := by
  obtain ⟨h1, hc⟩ := h
  refine (holds_append _ _ _).mpr ⟨⟨h1, ?_, trivial⟩, holds_factsFrom_mono hc hs⟩
  rw [← smr_v2880 (P := P) (L := L) (g := g) (w := w) d]
  exact holds_mem hc (mem_factsFrom h2880)

/-- The tests after the sink's pointer (pcs 150-153) and the sink's load site or the stretch
after it. -/
theorem smrTest2 (hp : Pre P L m) (d : D)
    (h69 : eqz64 (pw8 (P.sinkBase.getD 0)) = false) :
    ∃ n, Seg kernel Assumptions.all L g n 150
      ((467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4))) ::
        factsFrom (ctlLive 150) (valueOf P L g w d))
      ((sites P L g w).pc (afterSmr P L g w d))
      (facts P L g w (afterSmr P L g w d) ++ smrData L) := by
  refine certThen (q := 151) (H := (467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4)))
    :: factsFrom (ctlLive 151) (valueOf P L g w d)) (by cert_span using wg0_cert_seg) ?_
  ldp_at (wg0_entry_code 151) (.int .b 32) 8 931 4 64
  refine certThen (q := 153) (H := (467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4)))
    :: factsFrom (ctlLive 153) (valueOf P L g w d)) (by cert_span using wg0_cert_seg) ?_
  cases h70 : scmp .ge .s (r10W L g) (pw 64)
  · rw [show afterSmr P L g w d = { d with site := .sink } by
      simp only [afterSmr, h69, h70, Bool.or_self, Bool.false_eq_true, ↓reduceIte]]
    refine certPredicate (p := 70) (c := scmp .ge .s (r10W L g) (pw 64)) (c' := false)
      (List.mem_cons_of_mem _ (mem_factsFrom_eq (by decide +kernel) rfl)) h70 ?_
    refine certThen (q := 154) ⟨1, exactBranch false (wg0_entry_code 153)
      bra_rule noSegments.segFreePc (List.mem_cons_self ..)⟩ ?_
    refine certFinalFacts (G := (467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4))) ::
      (2880, valueOf P L g w d 2880) :: factsFrom (ctlLive 156) (valueOf P L g w d))
      (by cert_span using wg0_cert_seg) fun R hR => ?_
    obtain ⟨h1, h2, hc⟩ := hR
    refine (holds_append _ _ _).mpr ⟨hc, ⟨h1, ?_, trivial⟩⟩
    rw [← smr_v2880 (P := P) (L := L) (g := g) (w := w) d]
    exact h2
  · rw [show afterSmr P L g w d = afterSink P L g w d by
      simp only [afterSmr, h70, Bool.or_true, ↓reduceIte]]
    refine certPredicate (p := 70) (c := scmp .ge .s (r10W L g) (pw 64)) (c' := true)
      (List.mem_cons_of_mem _ (mem_factsFrom_eq (by decide +kernel) rfl)) h70 ?_
    refine certThen (q := 158) ⟨1, exactBranch true (wg0_entry_code 153)
      bra_rule noSegments.segFreePc (List.mem_cons_self ..)⟩ ?_
    obtain ⟨n, h⟩ := smrArm (w := w) hp d
    exact ⟨n, h.weaken_start fun R hR => by
      obtain ⟨-, hR⟩ := hR
      exact smrStart hR (by decide +kernel) (by decide +kernel)⟩

/-- **The window after the `setmaxnreg`** (pcs 104 to the next site), on the control table. -/
theorem smrSegS (hp : Pre P L m) (hg : g < L.threads ∧ g / L.block < L.grid) (d : D) :
    ∃ n, Seg kernel Assumptions.all L g n 104 (vF P L g w 103 d)
      ((sites P L g w).pc (afterSmr P L g w d))
      (facts P L g w (afterSmr P L g w d) ++ smrData L) := by
  obtain ⟨n0, h0⟩ := stageSegS (w := w) hp hg d
  refine certThen ⟨n0, h0⟩ ?_
  ldp_at (wg0_entry_code 146) (.int .b 32) 28 467 4 (scaleBits L)
  ldp_at (wg0_entry_code 147) (.int .b 64) 88 3000 8 (P.sinkBase.getD 0)
  refine certThen (q := 149) (H := (467, .bits 32 (BitVec.ofNat 64 (leNat (scaleBits L) 0 4)))
    :: factsFrom (ctlLive 149) (valueOf P L g w d)) (by cert_span using wg0_cert_seg) ?_
  cases h69 : eqz64 (pw8 (P.sinkBase.getD 0))
  · refine certPredicate (p := 69) (c := eqz64 (pw8 (P.sinkBase.getD 0))) (c' := false)
      (List.mem_cons_of_mem _ (mem_factsFrom_eq (by decide +kernel) rfl)) h69 ?_
    refine certThen (q := 150) ⟨1, exactBranch false (wg0_entry_code 149)
      bra_rule noSegments.segFreePc (List.mem_cons_self ..)⟩ ?_
    obtain ⟨n, h⟩ := smrTest2 (w := w) hp d h69
    exact ⟨n, h.weaken_start fun R hR => by
      obtain ⟨-, h1, hc⟩ := hR
      exact ⟨h1, holds_factsFrom_mono hc (by decide +kernel)⟩⟩
  · refine certPredicate (p := 69) (c := eqz64 (pw8 (P.sinkBase.getD 0))) (c' := true)
      (List.mem_cons_of_mem _ (mem_factsFrom_eq (by decide +kernel) rfl)) h69 ?_
    refine certThen (q := 158) ⟨1, exactBranch true (wg0_entry_code 149)
      bra_rule noSegments.segFreePc (List.mem_cons_self ..)⟩ ?_
    rw [show afterSmr P L g w d = afterSink P L g w d by
      simp only [afterSmr, h69, Bool.true_or, ↓reduceIte]]
    obtain ⟨n, h⟩ := smrArm (w := w) hp d
    exact ⟨n, h.weaken_start fun R hR => by
      obtain ⟨-, hR⟩ := hR
      exact smrStart hR (by decide +kernel) (by decide +kernel)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end
