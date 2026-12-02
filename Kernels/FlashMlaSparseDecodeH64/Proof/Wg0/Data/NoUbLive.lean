-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.PayEpi
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbOut
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
public import Kernels.FlashMlaSparseDecodeH64.Data.Sites
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Lemmas.V5.Cert.StaticSafe

section

-- domain: valid-rows
public section

/-! # A lane's prefix is valid up to a live event

`w0_upto`: along the lane up to its event `k` with a live thread state there, every prefix is
valid and the data machine's states hold their loaded words (`LdOk`): the induction takes
`w0_valid_snoc` over each event (none before `k` is undefined behaviour) and `ldOk_step` over each
data step. -/

/-! # The data machine's step along a lane

`w0_data_step`: the state of warpgroup 0's data machine after an event is the data step of the
state before it. -/

/-! # The event at a state of the data machine

An event that is no undefined behaviour is at its state's pc and has the kind its site's shape
gives (`w0_state_ev`): a score, accumulator or `old` load is a `32x32b` Tensor Memory load, the
validity, peer, exchange and row-sum reads are reads. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0.Data

theorem sel_range {s : Site} (h : ((∃ a k, s = .sld a k) ∨ (∃ k, s = .rld k) ∨ ∃ k, s = .old k) ∨
    (s = .vm ∨ (∃ k, s = .pld k) ∨ s = .mld ∨ s = .eld)) : 103 ≤ s.pc ∧ s.pc < 1842 := by
  rcases h with (⟨a, k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩) | (rfl | ⟨k, rfl⟩ | rfl | rfl)
  · cases a <;> fin_cases k <;> simp [Site.pc]
  · fin_cases k <;> simp [Site.pc]
  · fin_cases k <;> simp [Site.pc]
  · simp [Site.pc]
  · fin_cases k <;> simp [Site.pc]
  · simp [Site.pc]
  · simp [Site.pc]

/-- **The event at a state of warpgroup 0's data machine**: at the site's pc, of the site's kind. -/
theorem w0_state_ev (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {n : Nat} {e : Event} (he : X.get (g, n) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) {s : (threadD P L g).D}
    (hst : valueStateAt P L X g n = some (some s)) {d : D}
    (hd : s.1 = .inr ⟨.inl .wg0, d⟩) :
    e.pc = d.c.site.pc ∧
    (((∃ a k, d.c.site = .sld a k) ∨ (∃ k, d.c.site = .rld k) ∨ ∃ k, d.c.site = .old k) →
      ∃ x vals, e.kind = .tc (.ld x vals .s32x32b)) ∧
    ((d.c.site = .vm ∨ (∃ k, d.c.site = .pld k) ∨ d.c.site = .mld ∨ d.c.site = .eld) →
      ∃ x bs, e.kind = .rd x bs) := by
  have hpc := valueThread_event_pc hp hX he hst hub
  obtain ⟨q, n'⟩ := s
  obtain rfl : q = .inr ⟨.inl .wg0, d⟩ := hd
  have hpd : e.pc = d.c.site.pc := hpc
  have key : 103 ≤ d.c.site.pc ∧ d.c.site.pc < 1842 → ∃ d0 : Control.D, d0 = d.c ∧
      EvK P L g (warpW L g) d0 e := fun hr' => by
    obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
    have hcd := control_of_data hst
    rw [hσ] at hcd
    have hσst := Option.some.inj (Option.some.inj hcd)
    obtain ⟨d0, n0, hσe, -, ⟨-, hE⟩, -⟩ := wg0_state hJ hi hev hpc' (by rw [hpd]; exact hr')
    rw [hσe] at hσst
    simp [eraseThread, V5.SiteMachine.eraseSum, eraseValuePart, eraseFrag, wg0Erase] at hσst
    exact ⟨d0, hσst.1, hE⟩
  refine ⟨hpd, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨d0, rfl, hE⟩ := key (sel_range (Or.inl hs))
    exact kind_tc hE hub hs
  · obtain ⟨d0, rfl, hE⟩ := key (sel_range (Or.inr hs))
    exact kind_rd hE hub hs

end Wg0.Data

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {X : Execution} {g : Nat}

namespace Wg0.Data

/-- **The data step**: the state after the event at index `j` is the data step of the state before
it, for a control step `c'`. -/
theorem w0_data_step {j : Nat} {ev : Event} (hev : X.get (g, j) = some ev) {d : D}
    {s : (threadD P L g).D} (hst : valueStateAt P L X g j = some (some s))
    (hd : s.1 = .inr ⟨.inl .wg0, d⟩)
    {s' : (threadD P L g).D} (hst' : valueStateAt P L X g (j + 1) = some (some s'))
    {d' : D} (hd' : s'.1 = .inr ⟨.inl .wg0, d'⟩) :
    ∃ c', Control.succ P L g (warpW L g) d.c ev = some (some c') ∧ d' = dataNext L d c' ev := by
  obtain ⟨q, n⟩ := s
  obtain rfl : q = .inr ⟨.inl .wg0, d⟩ := hd
  rw [valueState_succ (P := P) (L := L) hev, hst] at hst'
  obtain ⟨d'', hn', hs''⟩ := role_next_role (R := valueParts P L g) hst'
  rw [hd'] at hs''
  simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hs''
  subst hs''
  change Wg0.Data.succ P L g (warpW L g) d ev = _ at hn'
  simp only [Wg0.Data.succ] at hn'
  cases hc : Control.succ P L g (warpW L g) d.c ev with
  | none => rw [hc] at hn'; cases hn'
  | some o =>
    rw [hc] at hn'
    cases o with
    | none => cases hn'
    | some c' =>
      simp only [Option.map_some] at hn'
      exact ⟨c', rfl, (Option.some.inj (Option.some.inj hn')).symm⟩

end Wg0.Data

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The empty trace is valid. -/
theorem w0Valid_empty (sc : ℝ) : W0Valid sc [] := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    simp only [List.length_nil, nonpos_iff_eq_zero] at hj <;> subst hj <;>
    simp [W0Now, W0Early, W0EpiOk, w0Fin, w0Scan, w0SkWord, w0EpiPe, w0EpiO, w0SkRaw, w0Last,
      w0NegInf]

/-- An event below pc 103 is quiet. -/
theorem w0Quiet_of_lt {e : Event} (h : e.pc < 103) : W0Quiet e :=
  ⟨⟨⟨by unfold w0ArrSPc; omega, by unfold w0ArrLPc; omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, by omega, by omega, by omega, fun k hk hc => by omega⟩,
    ⟨by omega, by simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false]; omega⟩,
    ⟨by omega, by omega⟩⟩

namespace Wg0.Data

private theorem hasPw_smr : ∀ j ∈ List.range 8, hasPw j .smr = false := by decide

/-- A state at the `setmaxnreg` holds no loaded word yet. -/
theorem ldOk_smr {d : D} (hs : d.c.site = .smr) : LdOk d := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun j hj h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  all_goals first
    | (rw [hs, hasPw_smr j (List.mem_range.mpr hj)] at h; exact absurd h (by decide))
    | (simp [hasLo, hasHi, hasMw, hasPm, hasO, hasPe, accPcs, hs, Site.pc] at h)

/-- The state a startup state enters warpgroup 0 at is at the `setmaxnreg`. -/
theorem enter_smr {b : Startup.D} {d : D}
    (h : enterTable (startupCode P L g) (valuePartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) b = .inr ⟨.inl .wg0, d⟩) :
    d.c.site = .smr := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h
    rfl
  · cases h

/-- The state a startup state enters warpgroup 0 at holds no loaded word yet. -/
theorem ldOk_enter {b : Startup.D} {d : D}
    (h : enterTable (startupCode P L g) (valuePartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) b = .inr ⟨.inl .wg0, d⟩) : LdOk d :=
  ldOk_smr (enter_smr h)

/-- **The words a state has loaded are the lane's**: `LdOk` and the words of the data machine are
the trace's (`InvW`, `InvE`). -/
theorem w0Loaded_of {l : List Event} {d : D} (hL : LdOk d) (hW : InvW l d) (hE : InvE l d) :
    W0Loaded l d.c.site.pc := by
  obtain ⟨hlo, hhi, hmw, hpw, hpm, hO, hpe⟩ := hL
  have e1 := hW.lo
  have e2 := hW.hi
  have e3 := hW.mw
  have e5 := hW.pm
  rw [← w0Fin_snd] at e1 e2 e3 e5
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun j hj h1 h2 => ?_, fun h1 h2 => ?_,
    fun h => ?_, fun h => ?_⟩
  · have hl := hlo (by simp only [hasLo]; simp; omega)
    have hh := hhi (by simp only [hasHi]; simp; omega)
    exact ⟨e1 ▸ hl, e2 ▸ hh⟩
  · exact e3 ▸ hmw (by simp only [hasMw]; simp; omega)
  · have := hW.pw j
    rw [← w0Fin_snd] at this
    exact this ▸ hpw j hj (by simp only [hasPw]; simp; omega)
  · exact e5 ▸ hpm (by simp only [hasPm]; simp; omega)
  · have := hE.o
    rw [← w0Fin_snd] at this
    exact this ▸ hO (by simpa [hasO, accPcs] using h)
  · have := hE.pe
    rw [← w0Fin_snd] at this
    refine this ▸ hpe ?_
    simp only [hasPe, Bool.and_eq_true, decide_eq_true_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega

private theorem site_tc_of_pc {s : Site}
    (h : s.pc = 278 ∨ s.pc = 280 ∨ s.pc = 283 ∨ s.pc = 285 ∨ s.pc ∈ w0OPcs) :
    (∃ a k, s = .sld a k) ∨ (∃ k, s = .rld k) ∨ ∃ k, s = .old k := by
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨false, 0, site_pc_inj (by rw [h]; rfl)⟩
  · exact Or.inl ⟨false, 1, site_pc_inj (by rw [h]; rfl)⟩
  · exact Or.inl ⟨true, 0, site_pc_inj (by rw [h]; rfl)⟩
  · exact Or.inl ⟨true, 1, site_pc_inj (by rw [h]; rfl)⟩
  · rcases site_pc_oPcs h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inl ⟨k, hk⟩)
    · exact Or.inr (Or.inr ⟨k, hk⟩)

private theorem site_rd_of_pc {s : Site} (h : s.pc = 289 ∨ s.pc = 572 ∨ s.pc = 1157) :
    s = .vm ∨ (∃ k, s = .pld k) ∨ s = .mld ∨ s = .eld := by
  rcases h with h | h | h
  · exact Or.inl (site_pc_inj (by rw [h]; rfl))
  · exact Or.inr (Or.inr (Or.inl (site_pc_inj (by rw [h]; rfl))))
  · exact Or.inr (Or.inr (Or.inr (site_pc_1157 h)))

end Wg0.Data

/-- **A live thread state is live before**: the thread machine of a followed lane never dies
silently, so a live state at `k` has live states at every earlier index. -/
theorem threadLive_le (hFw : Follow P L X) (hg : g < L.threads) {k i : Nat}
    (h : ThreadLive P L X g k) (hi : i ≤ k) : ThreadLive P L X g i := by
  obtain ⟨σ, hσ⟩ := h
  exact V5.Frame.stateAt_live (fun g' k' hg' => (follow_iff.mp hFw g' hg' k').1) hg hσ hi

open Wg0 Wg0.Data in
/-- **A lane's prefixes are valid up to a live event**, and the data machine's states hold their
loaded words (`LdOk`). -/
theorem w0_upto (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hP : W0Payloads P L X) (hg : g < L.threads)
    {k : Nat} {ek : Event} (hek : X.get (g, k) = some ek)
    (hσ : ThreadLive P L X g k) :
    ∀ n ≤ k, W0Valid P.scale ((X.tr g).take n) ∧
      ∀ s, valueStateAt P L X g n = some (some s) → ∀ d,
        s.1 = .inr ⟨.inl .wg0, d⟩ → LdOk d := by
  have hbef := noUbBefore_of_get hX hek
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hek).1
  have hsc := hp.scalePos
  have hget : ∀ n, n ≤ k → ∃ e, X.get (g, n) = some e := fun n hn =>
    ⟨_, List.getElem?_eq_getElem (l := X.tr g) (i := n) (by omega)⟩
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨w0Valid_empty _, fun s hs d hd => ?_⟩
    obtain rfl := Option.some.inj (Option.some.inj (valueState_zero.symm.trans hs))
    exact ldOk_enter (b := (startupCode P L g).init) hd
  | succ n ih =>
    intro hnk
    obtain ⟨hv, hLd⟩ := ih (by omega)
    obtain ⟨en, hen⟩ := hget n (by omega)
    have hub : ∀ f, en.kind ≠ .ub f := hbef.ne (by omega) hen
    have hTL : ∀ i, i ≤ k → ThreadLive P L X g i := fun i hi => threadLive_le hFw hg hσ hi
    obtain ⟨⟨q0, n0⟩, hst, hslot, hpre, hI, hPrev, hB⟩ :=
      followW_st hp hX hFw hw hen (hTL n (by omega)) (w0_scale_rd hp) hv n le_rfl
    have hv1 : W0Valid P.scale ((X.tr g).take (n + 1)) := by
      rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
      · obtain rfl : q0 = .inl b := hb
        obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX hen hst hub
        have h1 := startup_pc (d := b) (n := n0) hinv
        have h2 : en.pc = (thread P L g).pc (.inl b, n0) := valueThread_event_pc hp hX hen hst hub
        rw [trace_take_succ hen]
        exact W0Valid.snoc_quiet hsc (w0Quiet_of_lt (by omega)) hv
      · obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
        obtain ⟨hpcd, kT, kR⟩ := w0_state_ev hp hX hFw hen hub hst rfl
        obtain ⟨hIW, -, -, -, hIE, -⟩ := hI d rfl
        have hb' : W0Bound ((X.tr g).take n) en.pc := fun a ha h103 => by
          rw [hpcd]; exact (hB d rfl).1 a ha h103
        have hld : W0Loaded ((X.tr g).take n) en.pc := by
          rw [hpcd]; exact w0Loaded_of (hLd _ hst d rfl) hIW hIE
        refine w0_valid_snoc hp hX hFw hw hP hg hen hub (hbef.mono (by omega)) hv hb' hld
          (fun h => ?_) (fun h => ?_)
        · obtain ⟨x, vals, hk⟩ := kT (site_tc_of_pc (by rw [← hpcd]; exact h))
          exact ⟨x, vals, _, hk⟩
        · exact kR (site_rd_of_pc (by rw [← hpcd]; exact h))
    refine ⟨hv1, fun s' hs' d' hd' => ?_⟩
    have hs'' : (threadD P L g).next (q0, n0) en = some (some s') := by
      rw [valueState_succ (P := P) (L := L) hen, hst] at hs'
      exact hs'
    rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
    · obtain rfl : q0 = .inl b := hb
      obtain ⟨b', -, hb'⟩ := role_next_start (R := valueParts P L g) hs''
      rw [valueEnter_eq] at hb'
      exact ldOk_enter (hb'.symm.trans hd')
    · obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
      obtain ⟨c', hc', hde⟩ := w0_data_step hen hst rfl hs' hd'
      obtain ⟨hpcd, kT, kR⟩ := w0_state_ev hp hX hFw hen hub hst rfl
      obtain ⟨en1, hen1⟩ := hget (n + 1) hnk
      obtain ⟨s1, hs1, -, -, hI1, -⟩ :=
        followW_st hp hX hFw hw hen1 (hTL (n + 1) hnk) (w0_scale_rd hp) hv1 (n + 1) le_rfl
      obtain rfl := Option.some.inj (Option.some.inj (hs1.symm.trans hs'))
      obtain ⟨-, hOk', -⟩ := hI1 d' hd'
      subst hde
      exact ldOk_step (hLd _ hst d rfl) hc' hOk' hpcd kT kR (hP g n en hg hw hen)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The steps before a live event of warpgroup 0 are strict

`w0_wctx`: the context of a window (`WCtx`) at an event before a live event, from the valid prefix
(`w0_upto`), the data machine's invariants and the event's typed word; so the step into the next
state is strict (`w0_prev`, `stepConds_of`) and the next event fires from a strictly good state of
its site's template (`valueThread_strict_site`). -/

/-! # Non-coherent reads of warpgroup 0 are at the three length and sink loads

`nc_site_pc`: an event of the template of a state at a site of warpgroup 0 that is a
non-coherent read is at the pc of the sink load or of one of the two length loads: the only
sites of warpgroup 0 among the kernel's `ncLoads`, and a template fires such a read only at
a site the assumption allows (`fires_not_nc`). -/

/-! # The payload registers of every site of a state of the data machine

`payAll_of`: at a state with the context of a window (`WCtx`: the data state's invariants, the
valid trace through the event, the words the block has loaded), the registers its facts name hold
the payload words the site's store, Tensor Memory store or vote reads (`PayAll`). The table of the
store instructions' registers is decided once (`needs_*`); the values are the sites' lemmas
(`pay_pst` to `pay_ost2`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- The registers an instruction reads for its payload and its predicate. -/
@[expose]
def needsPair (ins : Instr) : List (Nat × Nat) × List Nat := (needsOf ins, predNeeds ins)

theorem needs_pst : ∀ k < 8, (kernel.code[403 + 10 * k]?).map needsPair =
    some ([(4031 + k, 16)], []) := by decide +kernel

theorem needs_ost : ∀ k < 4, (kernel.code[704 + k]?).map needsPair =
    some ((List.range 4).map fun i => (1115 + 12 * k + 3 * i, 4), []) := by decide +kernel

theorem needs_rst : ∀ k < 4, (kernel.code[[814, 915, 1016, 1117].getD k 0]?).map needsPair =
    some ((List.range 64).map fun j => (1264 + 129 * k + j, 4), []) := by decide +kernel

theorem needs_ost2 : ∀ a : Fin 4, ∀ k < 8, (kernel.code[ost2Base a + k]?).map needsPair =
    some ((List.range 4).map fun i => (eStart a + 3 * (4 * k + i), 4), []) := by
  decide +kernel

theorem needs_mst : (kernel.code[566]?).map needsPair = some ([(1109, 4)], []) := by
  decide +kernel

theorem needs_vote : (kernel.code[578]?).map needsPair = some ([], [109]) := by decide +kernel

theorem needs_est : (kernel.code[1155]?).map needsPair = some ([(1727, 4)], []) := by
  decide +kernel

theorem needs_lse : (kernel.code[1178]?).map needsPair = some ([(1733, 4)], []) := by
  decide +kernel

/-- The payload from a table entry. -/
theorem pay_of_tbl {t : TState} {ins : Instr} {pc : Nat} {ns : List (Nat × Nat)} {ps : List Nat}
    (hc : kernel.code[pc]? = some ins) (ht : (kernel.code[pc]?).map needsPair = some (ns, ps))
    (h1 : ∀ r n, (r, n) ∈ ns → ∃ v, t.regs r = some v ∧ v.bytes = n)
    (h2 : ∀ r, r ∈ ps → ∃ p, t.regs r = some (.pred p)) : PayAll t ins := by
  rw [hc] at ht
  simp only [Option.map_some, Option.some.injEq, needsPair, Prod.mk.injEq] at ht
  exact payAll_of_needs (fun r n hm => h1 r n (by rw [← ht.1]; exact hm))
    (fun r hm => h2 r (by rw [← ht.2]; exact hm))

/-- **The payload registers of a site** hold what its store, Tensor Memory store or vote reads. -/
theorem payAll_of (c : WCtx L g sc l d e) {t : TState} {ins : Instr}
    (hF : Holds t.regs (dF L d)) (hc : kernel.code[d.c.site.pc]? = some ins) : PayAll t ins := by
  by_cases hp : paySite d.c.site = false
  · exact pay_of_free hp hc
  have hs : ∃ s, d.c.site = s := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hs
  rw [hs] at hc hp
  cases s with
  | pst k =>
    refine pay_of_tbl hc (needs_pst k.val k.isLt) (fun r n hm => ?_) (fun r hm => by simp at hm)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact pay_pst c k hs hF
  | mst =>
    refine pay_of_tbl hc needs_mst (fun r n hm => ?_) (fun r hm => by simp at hm)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact pay_mst c hs hF
  | vote =>
    refine pay_of_tbl hc needs_vote (fun r n hm => by simp at hm) (fun r hm => ?_)
    simp only [List.mem_singleton] at hm
    subst hm
    exact pay_vote c hs hF
  | est =>
    refine pay_of_tbl hc needs_est (fun r n hm => ?_) (fun r hm => by simp at hm)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact pay_est c hs hF
  | lse =>
    refine pay_of_tbl hc needs_lse (fun r n hm => ?_) (fun r hm => by simp at hm)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact pay_lse c hs hF
  | ost k =>
    refine pay_of_tbl hc (needs_ost k.val k.isLt) (fun r n hm => ?_) (fun r hm => by simp at hm)
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
    obtain ⟨i, hi, rfl, rfl⟩ := hm
    exact pay_ost c k hs hF i hi
  | rst k =>
    refine pay_of_tbl hc (needs_rst k.val k.isLt) (fun r n hm => ?_) (fun r hm => by simp at hm)
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
    obtain ⟨j, hj, rfl, rfl⟩ := hm
    exact pay_rst c k hs hF j hj
  | ost2 a k =>
    refine pay_of_tbl hc (needs_ost2 a k.val k.isLt) (fun r n hm => ?_)
      (fun r hm => by simp at hm)
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hm
    obtain ⟨i, hi, rfl, rfl⟩ := hm
    exact pay_ost2 c a k hs hF i hi
  | _ => simp [paySite] at hp

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

theorem nc_sites : ∀ s ∈ allSites, ncLoads.contains s.pc = true →
    s.pc = 156 ∨ s.pc = 168 ∨ s.pc = 181 := by
  decide +kernel

theorem nc_any (p : Nat) : Assumptions.all.any (·.ncLoads p) = ncLoads.contains p := by
  simp [Assumptions.all, Assumptions.ncReadOnly, Assumption.ncReadOnly, Assumptions.idealArith,
    Assumptions.approx, Assumptions.mulBf16x2, Assumptions.cvtBf16x2, Assumptions.cvtUe8m0,
    Assumptions.lg2Exact, Assumptions.paramPointers, Assumptions.storeDrain,
    Assumptions.sharedBits, Assumptions.commitOrder, Assumptions.pvCommitOrderSites,
    Assumption.commitOrderAt]

/-- **A non-coherent read of a warpgroup-0 site** is at the sink or a length load. -/
theorem nc_site_pc {L : Launch} {g : Nat} {t : TState} {op : Op} {e : Event} {o : Option TState}
    {s : Site} (hpc : t.pc = s.pc) (hf : Fires s.pc (eventTmpl Assumptions.all L g t op) e o)
    {x : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc x bs) :
    s.pc = 156 ∨ s.pc = 168 ∨ s.pc = 181 := by
  apply nc_sites s (mem_allSites s)
  by_contra hn
  have hA : Assumptions.all.any (·.ncLoads t.pc) = false := by
    rw [nc_any, hpc]
    simpa using hn
  exact V5.Cert.fires_not_nc hA hf hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0.Data

variable {k : Nat}

/-- **The context of the window at an event before the live event `k`.** -/
theorem w0_wctx (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hP : W0Payloads P L X) (hg : g < L.threads)
    {k : Nat} {ek : Event} (hek : X.get (g, k) = some ek)
    (hσ : ThreadLive P L X g k) {j : Nat} (hj : j < k) {ej : Event}
    (hej : X.get (g, j) = some ej) {dj : D} {nj : (threadD P L g).D}
    (hstj : valueStateAt P L X g j = some (some nj))
    (hd : nj.1 = .inr ⟨.inl .wg0, dj⟩) : WCtx L g P.scale ((X.tr g).take j) dj ej := by
  obtain ⟨q0, n0⟩ := nj
  obtain rfl : q0 = .inr ⟨.inl .wg0, dj⟩ := hd
  have hub : ∀ f, ej.kind ≠ .ub f := (noUbBefore_of_get hX hek).ne hj hej
  obtain ⟨hv, hLd⟩ := w0_upto hp hX hFw hw hP hg hek hσ j (by omega)
  obtain ⟨hv1, -⟩ := w0_upto hp hX hFw hw hP hg hek hσ (j + 1) (by omega)
  obtain ⟨s, hs, -, -, hI, -⟩ := followW_st hp hX hFw hw hej
    (threadLive_le hFw hg hσ (by omega : j ≤ k)) (w0_scale_rd hp) hv j le_rfl
  obtain rfl := Option.some.inj (Option.some.inj (hs.symm.trans hstj))
  obtain ⟨hIW, hOk, hCar, -, hIE, hSk⟩ := hI dj rfl
  obtain ⟨hpcd, -, -⟩ := w0_state_ev hp hX hFw hej hub hstj rfl
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := valueThread_fired_site hp hX hej hstj hub
  have hel : dj.c.el < Control.elems dj.c.site := hinv
  refine ⟨w0_scale_rd hp, hIW, hOk, hCar, hSk, hIE, hpcd, hel, ?_, hP g j ej hg hw hej, ?_⟩
  · rw [← trace_take_succ hej]
    exact hv1
  · rw [hpcd]
    exact w0Loaded_of (hLd _ hstj dj rfl) hIW hIE

/-- **A non-coherent read before the live event is at the sink or a length load.** -/
theorem w0_nc_before (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j : Nat} {ej : Event} (hej : X.get (g, j) = some ej)
    (hub : ∀ f, ej.kind ≠ .ub f) {nj : (threadD P L g).D}
    (hstj : valueStateAt P L X g j = some (some nj)) {dj : D}
    (hd : nj.1 = .inr ⟨.inl .wg0, dj⟩) :
    ∀ x bs, ej.kind = .nc x bs → ej.pc = 156 ∨ ej.pc = 168 ∨ ej.pc = 181 := by
  intro x bs hk
  obtain ⟨hpcd, -, -⟩ := w0_state_ev hp hX hFw hej hub hstj hd
  obtain ⟨q0, n0⟩ := nj
  obtain rfl : q0 = .inr ⟨.inl .wg0, dj⟩ := hd
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := valueThread_fired_site hp hX hej hstj hub
  obtain ⟨hpc, -⟩ := hat
  rw [hpcd]
  exact nc_site_pc hpc hf hk

/-- **The event at a live state fires from a strictly good state of its site's template.** -/
theorem w0_strict_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hP : W0Payloads P L X) (hg : g < L.threads)
    {k : Nat} {ek : Event} (hek : X.get (g, k) = some ek) (hσ : ThreadLive P L X g k)
    {st : (threadD P L g).D} (hstk : valueStateAt P L X g k = some (some st)) :
    ∃ (t : TState) (o : Option TState) (ins : Instr), (threadD P L g).Good (some st) t ∧
      kernel.code[(threadD P L g).pc st]? = some ins ∧
      Fires ((threadD P L g).pc st) (eventTmpl Assumptions.all L g t ins.op) ek o := by
  refine valueThread_strict_site hp hX hek hstk (fun j dj ej hj hej hdj hnext => ?_)
  have hjk : j < k := by omega
  have hej' : X.get (g, j) = some ej := hej
  have hub : ∀ f, ej.kind ≠ .ub f := (noUbBefore_of_get hX hek).ne hjk hej'
  obtain ⟨hv, -⟩ := w0_upto hp hX hFw hw hP hg hek hσ j (by omega)
  obtain ⟨s, hs, hslot, -⟩ := followW_st hp hX hFw hw hej'
    (threadLive_le hFw hg hσ (by omega : j ≤ k)) (w0_scale_rd hp) hv j le_rfl
  obtain rfl := Option.some.inj (Option.some.inj (hs.symm.trans hdj))
  intro t u ins hat hi hc hf
  exact Wg0.w0_prev hp ⟨hg, cta_lt hp hg⟩ hslot (fun dd hdd =>
    Wg0.stepConds_of (w0_wctx hp hX hFw hw hP hg hek hσ hjk hej' hdj hdd)
      (w0_nc_before hp hX hFw hej' hub hdj hdd)) ins hat hi hc hf

/-- The events before `k` counted by a class of undefined-behaviour events are none. -/
theorem countP_ub_zero (hal : NoUbBefore X g k) {c : Event → Bool}
    (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl) : ((X.tr g).take k).countP c = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => by
    obtain ⟨j, hj, hjf⟩ := get_lt_of_mem_take hf
    obtain ⟨fl, hk⟩ := hc f hcl
    obtain ⟨pc, kd⟩ := f
    simp only at hk
    subst hk
    exact hal j hj pc fl hjf

/-- **A live state of warpgroup 0 before its event**: the lane is in warps 0 to 3, the reference
invariant holds at the prefix's counts, with the launch facts. -/
theorem w0_alive_facts (hFw : Follow P L X) (hg : g < L.threads) {k : Nat}
    (hal : NoUbBefore X g k) {d : Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg0, d⟩, n))) :
    warp L g < 4 ∧ Wg0.RefCore L g d (fun c => ((X.tr g).take k).countP (Wg0.cls c)) ∧
      Wg0.LaunchOk P L g d := by
  have hJ := (follow_iff.mp hFw g hg k).2 _ hσ
  obtain ⟨-, ⟨hR, -⟩, -, hg2⟩ := hJ
  have hg3 : wgOf L g = 0 := hg2
  have hw : warp L g < 4 := by
    simp only [wgOf, tidOf] at hg3
    simp only [warp]
    omega
  have hc : (fun c => n (.wg0 c)) = fun c => ((X.tr g).take k).countP (Wg0.cls c) :=
    funext fun c => state_count hσ (.wg0 c)
  have hu : n .ub = 0 := (state_count hσ .ub).trans
    (countP_ub_zero hal (fun f h => by obtain ⟨pc, kd⟩ := f; cases kd <;> simp [Proof.cls] at h ⊢))
  have hR' := hR hu
  rw [hc] at hR'
  obtain ⟨hC, hL, -⟩ := hR' (countP_ub_zero hal (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | wait l q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf] at h
    | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf] at h
    | _ => simp [Wg0.cls, Wg0.kindOf] at h))
  exact ⟨hw, hC, hL⟩

set_option maxRecDepth 100000 in
private theorem pay_pc_quiet : ∀ s ∈ allSites, paySite s = true → s ≠ .vote →
    (s.pc ≠ 103 ∧ s.pc ≠ 156 ∧ s.pc ≠ 200 ∧ s.pc ≠ 1122 ∧ s.pc ≠ 280 ∧ s.pc ≠ 283 ∧ s.pc ≠ 278 ∧
      s.pc ≠ 285 ∧ s.pc ≠ 289 ∧ s.pc ≠ 572 ∧ s.pc ≠ 578 ∧ s.pc ≠ 1157) ∧
    (∀ k ∈ List.range 8, s.pc ≠ 477 + 5 * k) ∧ w0OPcs.contains s.pc = false := by
  decide +kernel

/-- **The event at a payload site keeps the trace valid** whatever its kind: the vote's clause
needs only the words loaded, the other payload sites' pcs are none of the words' (the event may be
undefined behaviour). -/
theorem w0_valid_pay {sc : ℝ} {l : List Event} {e : Event} {s : Site} (hsc : 0 < sc)
    (hs : paySite s = true) (hpc : e.pc = s.pc) (hv : W0Valid sc l) (hld : W0Loaded l e.pc) :
    W0Valid sc (l ++ [e]) := by
  by_cases hvt : s = .vote
  · have h578 : e.pc = 578 := by rw [hpc, hvt]; rfl
    exact w0Core_vote h578 (hld.score (by omega) (by omega)).1 (hld.score (by omega) (by omega)).2
      (hld.mask (by omega) (by omega)) (fun k0 hk0 => hld.pair k0 hk0 (by omega) (by omega))
      (hld.peerMax (by omega) (by omega)) hv
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13, h14⟩ :=
    pay_pc_quiet s (mem_allSites s) hs hvt
  rw [← hpc] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact W0Valid.snoc_quiet hsc ⟨⟨⟨by unfold w0ArrSPc; omega, by unfold w0ArrLPc; omega⟩,
    ⟨h5, h6⟩, ⟨h7, h8⟩, h9, h10, h11, fun k hk hc => h13 k (List.mem_range.mpr hk) hc⟩,
    ⟨h12, by simpa using h14⟩, ⟨h1, h2⟩⟩ hv

/-- The state at index `0` is at the `setmaxnreg`. -/
theorem site_zero {st : (threadD P L g).D}
    (hst : valueStateAt P L X g 0 = some (some st)) {d : D}
    (hd : st.1 = .inr ⟨.inl .wg0, d⟩) : d.c.site = .smr := by
  obtain rfl := Option.some.inj (Option.some.inj (valueState_zero.symm.trans hst))
  exact enter_smr (b := (startupCode P L g).init) hd

/-- **The control machine stops only at the exit**: a step without a successor is the exit's, for
an event of the site's kind that is no undefined behaviour (the nc reads' words rebuild). -/
theorem succ_none_exit {c : Control.D} {e : Event} {w : BitVec 64}
    (h : Control.succ P L g w c e = none) (hK : EvK P L g w c e) (hub : ∀ f, e.kind ≠ .ub f)
    (hnc : (c.site = .sink ∨ c.site = .lenA ∨ c.site = .lenB) →
      ∀ x bs, e.kind = .nc x bs → ∃ v, rebuild 3 bs = .ok v) : e.kind = .exit := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  unfold EvK at hK
  have hub0 : ¬ ∃ f, e.kind = .ub f := fun ⟨f, hf⟩ => hub f hf
  cases s <;> (try (rename_i x; fin_cases x)) <;> (try (rename_i x; fin_cases x)) <;>
    simp only [Control.succ, Option.some_ne_none, NcEv, PollEv, TcLdEv, RdAt, hub0,
      or_false] at h hK
  all_goals first
    | exact hK
    | (exfalso; obtain ⟨a, bs, hk⟩ := hK; simp [Control.dataRd, hk] at h; done)
    | (exfalso; obtain ⟨ok, hk⟩ := hK; simp [Control.poll, hk] at h; done)
    | (exfalso; obtain ⟨vals, hk⟩ := hK; simp [Control.tcLoad, hk] at h; done)
    | (exfalso; obtain ⟨-, a, bs, hk⟩ := hK; simp [hk] at h; split at h <;> simp at h)
    | (exfalso; split at h <;> cases h)
    | (exfalso; obtain ⟨a, bs, hk⟩ := hK
       obtain ⟨v, hv⟩ := hnc (by simp) a bs hk
       simp only [Control.ncWord, hk, hv] at h
       split at h <;> first | (rename_i heq; cases heq; done) | simp at h)

end Wg0.Data

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
