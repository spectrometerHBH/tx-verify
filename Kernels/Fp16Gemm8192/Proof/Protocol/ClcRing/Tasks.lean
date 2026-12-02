-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Lemmas.Kernel.ExitChain
public import Lemmas.Kernel.SharedLifetime
public import Lemmas.Exec.Order.OrderBaseCausality
public import Lemmas.Protocol.ClcOwner
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Values
import Kernels.Fp16Gemm8192.Proof.Support

public section

/-! # The exit protocol -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The selector of a CTA's first consumer thread. -/
@[expose] def firstSel (c : Nat) : Fin 10 := if c % 2 = 0 then 6 else 8

/-- The response a read decodes to is the one `ReaderValues` gives for it. -/
theorem read_response {r rr : ClcResponse} {bs : List (Option Byte)}
    (hb : bs = (Value.clc r).toBytes.map some) (hr : responseOf bs = some rr) : rr = r := by
  rw [hb, responseOf_clc] at hr
  exact (Option.some.inj hr).symm

/-- The requests of cluster `c`'s leader, numbered by its earlier requests, are at most the
number of a response that claims no CTA. -/
theorem issues_le_failed (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {c ki pc : Nat} {sp : Clc.Spec} {tg : List Nat}
    {cta : Nat} (hei : X.get (producer L X c, ki) = some ⟨pc, .clcIssue sp tg⟩) (hct : cta ∈ tg)
    (hcc : cta / 2 = c) {i : EvId} {s : Clc.Spec} {tg' : List Nat} {r : ClcResponse}
    (hi : X.ClcIssue i s tg') (hcta' : ∃ c' ∈ tg', c' / 2 = c) (hres : (X.clc i).resolved = some r)
    (hfail : ¬ Loader.claims r) :
    issuesBefore L X c (producer L X c) ki ≤ issuesBefore L X c i.1 i.2 := by
  have hblock := hpre.block
  set h := producer L X c
  have hpsel : consumerSel L c 2 h = true := producer_sel hpre c
  have hpsel1 := hpsel
  simp only [consumerSel, decide_eq_true_eq] at hpsel1
  have hhcta : h / L.block = 2 * c := by simpa [ctaOf] using hpsel1.1
  have hh := Frame.lt_of_get hX hei
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hei (by simp)
  obtain ⟨b, hb, hby, -, -, -⟩ := (ht.ring_event hh hei hσ).clc _ _ rfl
  obtain ⟨rg, sl, f⟩ := b
  simp only [Bar.Valid] at hb
  cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  obtain ⟨⟨sd, rfl⟩, -⟩ := hby
  obtain ⟨hcount, hreads⟩ := ht.sched_issue hh hei hσ rfl
  obtain ⟨hpi, hmb, -, -⟩ := issue_facts (c := c) hpre hX ht hei hct hcc
  obtain ⟨⟨hi1, hi2⟩, pci', hei'⟩ : (i.1, i.2) = i ∧ ∃ pc', X.get (i.1, i.2) =
    some ⟨pc', .clcIssue s tg'⟩ := by
    obtain ⟨pc', he'⟩ := hi
    exact ⟨rfl, pc', he'⟩
  obtain ⟨c', hc', hcc'⟩ := hcta'
  obtain ⟨hpi', hmb', -, -⟩ := issue_facts (c := c) hpre hX ht hei' hc' hcc'
  by_contra hlt
  push Not at hlt
  -- the leader polled the response numbered `issuesBefore i` before this request
  have hcnt : issuesBefore L X c h ki ≤
      okPolls (Bar.loc L (2 * c) ⟨.clc, 0, true⟩) ((X.tr h).take ki) := by
    unfold issuesBefore
    rw [← hhcta]
    exact hcount
  obtain ⟨w, pcw, pw, acqw, scw, hw, hew, hcw⟩ := nth_poll (X := X) (g := h) (j := ki)
    (m := Bar.loc L (2 * c) ⟨.clc, 0, true⟩) (o := issuesBefore L X c i.1 i.2) (by omega)
  obtain ⟨pcr, src, bs, rr, hr, hfoot, hrr, hcl⟩ :=
    hreads w pcw pw acqw scw hw (by rw [hhcta]; exact hew)
  obtain ⟨i2, s2, tg2, r2, -, -, -, hord2, ho2, hres2, hbytes2⟩ :=
    hv c h w pcw pw acqw scw (by rw [hhcta]; omega) (by rw [hhcta]; exact hew)
  rw [hhcta] at hord2
  have hb2 := hbytes2 pcr src bs hr hfoot
  obtain rfl := read_response hb2 hrr
  -- that response is the one `i` resolved, by the numbering of requests
  obtain ⟨s2', tg2', ⟨pc2, he2⟩, hct2, -⟩ := ho2.2.2.choose_spec.clc
  obtain ⟨hp2, hmb2, -, -⟩ := issue_facts (c := c) hpre hX ht he2 hct2 (by rw [hhcta]; omega)
  have hiq : i2 = i := by
    obtain ⟨i21, i22⟩ := i2
    simp only at hp2 he2 hord2
    have h1 : i21 = i.1 := hp2.trans hpi'.symm
    subst h1
    have := issues_inj (L := L) (c := c) he2 hei' (by simp [clcIssuesTo, hmb2])
      (by simp [clcIssuesTo, hmb']) (hord2.trans hcw)
    rw [this]
  subst hiq
  rw [hres] at hres2
  cases hres2
  exact hfail hcl

/-- **The exit protocol.** -/
theorem exitNotified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) : ExitNotified L X := by
  intro ⟨h, ki⟩ s tg c ⟨pci, hei⟩ hct hexit
  have hblock := hpre.block
  have hgrid := hpre.grid
  set cl := c / 2 with hcl
  obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := cl) hpre hX ht hei hct rfl
  have hcg : c < L.grid :=
    ((hX.clc.2.2.2.1 (h, ki) s tg ⟨pci, hei⟩).2.2 c).mp hct |>.2.2.2.2.2.2.1
  -- the CTA's first consumer thread and its exit
  set g0 := c * L.block with hg0
  have hg0t : g0 < L.threads := by
    simp only [Launch.threads, hg0, hblock] at *; omega
  have hg0c : g0 / L.block = c := by simp only [hg0, hblock]; omega
  obtain ⟨pcx, hlast⟩ := hexit g0 hg0t hg0c
  have hlen : (X.tr g0).length - 1 < (X.tr g0).length := by
    have := List.getLast?_eq_some_iff.mp hlast
    obtain ⟨ys, hys⟩ := this
    rw [hys]; simp
  set k0 := (X.tr g0).length - 1
  have hex : X.get (g0, k0) = some ⟨pcx, .exit⟩ := by
    change (X.tr g0)[k0]? = _
    rw [← List.getLast?_eq_getElem?]; exact hlast
  obtain ⟨d0, hσ0⟩ := Frame.event_state ht.sound hX ht.tracked hex (by simp)
  obtain ⟨jf, pcf, pf, acqf, scf, pcr, src, bs, rr, hjf, hwf, hrf, hfoot, hrr, hfail⟩ :=
    ht.consumer_exit hg0t hex hσ0 rfl (by simp only [hg0, hblock]; omega)
  have hcta0 : g0 / L.block = 2 * cl + ctaOf (firstSel c) := by
    rw [hg0c]; simp only [firstSel]; split_ifs <;> simp [ctaOf] <;> omega
  have hg0cl : g0 / L.block / 2 = cl := by rw [hg0c, hcl]
  obtain ⟨i_f, s_f, tg_f, r_f, -, -, -, hord_f, ho_f, hres_f, hbytes_f⟩ :=
    hv cl g0 jf pcf pf acqf scf hg0cl hwf
  rw [hcta0] at hord_f
  obtain rfl := read_response (hbytes_f pcr src bs hrf hfoot) hrr
  -- every request is numbered at most the failed one
  obtain ⟨s_f', tg_f', hif, hct_f, -⟩ := ho_f.2.2.choose_spec.clc
  have hle := issues_le_failed hpre hX ht hv (c := cl) (hp ▸ hei) hct rfl hif
    ⟨_, hct_f, hg0cl⟩ hres_f hfail
  rw [← hp] at hle
  have hord' : issuesBefore L X cl h ki <
    okPolls (Bar.loc L (2 * cl + ctaOf (firstSel c)) ⟨.clc, 0, true⟩)
      ((X.tr g0).take (jf + 1)) := by
    have h1 : issuesBefore L X cl i_f.1 i_f.2 =
        okPolls (Bar.loc L (2 * cl + ctaOf (firstSel c)) ⟨.clc, 0, true⟩) ((X.tr g0).take jf) :=
      hord_f
    rw [V5.okPolls, List.take_add_one, List.countP_append]
    have : (X.tr g0)[jf]? =
      some ⟨pcf, .wait (Bar.loc L (2 * cl + ctaOf (firstSel c)) ⟨.clc, 0, true⟩)
        pf true acqf scf⟩ := by rw [← hcta0]; exact hwf
    rw [this]
    simp only [Option.toList_some, List.countP_singleton]
    rw [okPoll_wait rfl]
    simp only [Bool.true_and, decide_true, ↓reduceIte]
    change _ < okPolls _ _ + 1
    omega
  -- the reader's poll numbered by this request observed it
  obtain ⟨jo, pco, po, acqo, sco, hjo, heo, hco⟩ := nth_poll hord'
  obtain ⟨i_o, s_o, tg_o, -, -, -, -, hord_o, ho_o, -, -⟩ :=
    hv cl g0 jo pco po acqo sco hg0cl (by rw [hcta0]; exact heo)
  rw [hcta0] at hord_o
  have hiq : i_o = (h, ki) := by
    obtain ⟨s_o', tg_o', ⟨pc_o, he_o⟩, hct_o, -⟩ := ho_o.2.2.choose_spec.clc
    obtain ⟨hp_o, hmb_o, -, -⟩ := issue_facts (c := cl) hpre hX ht he_o hct_o hg0cl
    obtain ⟨i1, i2⟩ := i_o
    simp only at hp_o he_o hord_o
    have h1 : i1 = h := hp_o.trans hp.symm
    subst h1
    have := issues_inj (L := L) (c := cl) he_o hei (by simp [clcIssuesTo, hmb_o])
      (by simp [clcIssuesTo, hmb]) (hord_o.trans hco)
    rw [this]
  subst hiq
  obtain ⟨-, -, wso, hobo⟩ := ho_o
  obtain ⟨s', tg', hi', -, hnot, hbefore⟩ := hobo.clc
  have hbefore := hbefore.before
  rw [hg0c] at hnot hbefore
  refine ⟨hnot, (g0, k0), pcx, hg0t, hg0c, hex, ?_⟩
  obtain ⟨ex, hspin⟩ := ht.wait_spins (Frame.lt_of_get hX heo) heo
  exact CompletedBefore.of_before hbefore
    (.single (DepStep.of_resumes L (Resumes.of_spin heo hspin rfl (by omega) hlen)))
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # A request happens before every observer of its notification -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The leader's issue at `ki` is by a scheduler: its state there is a scheduler's. -/
theorem issue_sched (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {h ki pc : Nat} {sp : Clc.Spec} {tg : List Nat}
    (hei : X.get (h, ki) = some ⟨pc, .clcIssue sp tg⟩) :
    ∃ sd, Frame.stateAt (code L) X h ki = some (some (.inr (.sched sd))) := by
  have hblock := hpre.block
  have hh := Frame.lt_of_get hX hei
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hei (by simp)
  obtain ⟨b, hb, hby, hmb, hresp, hcl⟩ := (ht.ring_event hh hei hσ).clc _ _ rfl
  obtain ⟨rg, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  obtain rfl : s = 0 := by omega
  obtain ⟨⟨sd, rfl⟩, -⟩ := hby
  exact ⟨sd, hσ⟩

/-- The arrival units before an arrival on a response barrier are its thread's earlier
arrivals: every arrival there is that thread's and does not fault. -/
theorem resp_units (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {f : Fin 2} {ix : Nat} {x : Record Ref}
    (hix : (X.objects ((slot L c).full f))[ix]? = some x) {g jj : Nat}
    (hid : x.id = .thread (g, jj))
    (hsel : consumerSel L c ⟨2 + f.val, by have := f.isLt; omega⟩ g = true)
    {e : Event} (he : X.get (g, jj) = some e)
    (hσ : ∃ r, Frame.stateAt (code L) X g jj = some (some (.inr r)) ∧ roleWarp (g % L.block / 32) r)
    (hke : ObjectKind e.kind) :
    unitsBefore (X.objects ((slot L c).full f)) ix =
      arrivals ((slot L c).full f) ((X.tr g).take jj) := by
  have hch := (hX.tma.2.2.1 ((slot L c).full f)).1
  have hclean := fault_free hpre hX ht ((slot L c).full_mem f)
  have hunit : ∀ r ∈ (X.objects ((slot L c).full f)).take ix, ∀ c' tx, r.fault = none →
      r.action = .arrive c' tx → c' = 1 := fun r hr c' tx _ ha =>
    (resp_unitTx hpre hX ht (2 * c + f.val)).arrive r (List.mem_of_mem_take hr)
      (hclean r (List.mem_of_mem_take hr)) c' tx ha |>.1
  unfold unitsBefore
  rw [arrivalUnits_eq_length hunit, ← List.countP_eq_length_filter]
  have hwin := hX.object_thread_arrival_count_window (m := (slot L c).full f) (g := g) (k := jj)
    ((X.objects ((slot L c).full f)).take ix) (fun _ hq => List.mem_of_mem_take hq)
    (hch.1.sublist ((List.take_sublist ix _).map _))
    (fun q j hq hqid => hX.object_thread_take_mem_iff hix hid hq hqid)
  unfold arrivals
  rw [← hwin]
  refine List.countP_congr fun q hq => ?_
  have hqm := List.mem_of_mem_take hq
  rw [countedArrive_iff, threadArrival_iff]
  constructor
  · rintro ⟨hf, c', tx, ha⟩
    obtain ⟨g', jj', _, _, _, _, hqid, hqe, rfl, rfl, hsel', hσ'⟩ := resp_arrival hX ht hqm ha
    have hgg : g' = g := sel_eq hpre hX ht hsel hsel' he hqe hσ hke trivial
      ⟨_, hσ', ht.role_warp (Frame.lt_of_get hX hqe) (idx_le hqe) hσ'⟩
    subst hgg
    exact ⟨objectThreadSelected_iff.mpr ⟨_, hqid⟩, _, _, ha⟩
  · rintro ⟨-, c', tx, ha⟩
    exact ⟨hclean q hqm, c', tx, ha⟩

/-- **A request happens before every observer of its notification on its own CTA's response
barrier, from the observer's next event on.** -/
theorem issue_baseCausality_observer (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i : EvId} {s : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i s tg)
    {w : EvId} (ho : ClcObserved L X i (i.1 / L.block) w) :
    ∀ f2, w.2 < f2 → f2 < (X.tr w.1).length → baseCausality L X i (w.1, f2) := by
  classical
  obtain ⟨h, ki⟩ := i
  obtain ⟨wt, wk⟩ := w
  intro f2 hw2 hf2
  obtain ⟨hcw, hwlt, ws0, n0, m0, ⟨rfl, s', targets, ⟨pc', hei'⟩, hctaT, hnot, rfl⟩,
    ⟨⟨pcw, parw, hew⟩, hnbw⟩⟩ := ho
  obtain ⟨pc, hei⟩ := hi
  have key := Option.some.inj (hei.symm.trans hei')
  simp only [Event.mk.injEq, Kind.clcIssue.injEq] at key
  obtain ⟨-, rfl, rfl⟩ := key
  obtain ⟨c, hcdef⟩ : ∃ c, h / L.block / 2 = c := ⟨_, rfl⟩
  obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := c) hpre hX ht hei hctaT hcdef
  have hselh : consumerSel L c 2 h = true := hp ▸ producer_sel hpre c
  have hcta2 : h / L.block = 2 * c := by
    have h1 := hselh
    simp only [consumerSel, decide_eq_true_eq] at h1
    simp [ctaOf] at h1
    omega
  have hobj : ({ s.mbar with cta := h / L.block } : Loc) = (slot L c).full 0 := by
    rw [hmb, hcta2]
    rfl
  rw [hobj] at hnbw
  obtain ⟨ic, jw, rc, rwr, phase, hic, hrcid, -, hjw, hwid, -, hwwait, hlt, hphc, hobsw, -⟩ :=
    hnbw
  have hrcact := (item_rec hpre hX ht (f := 0) hic hrcid).1
  have hch := (hX.tma.2.2.1 ((slot L c).full 0)).1
  have hni := objects_noInval hX ht ((slot L c).full 0)
  have hclean := fault_free hpre hX ht ((slot L c).full_mem 0)
  -- the notification is the completion of the request numbered `phase`
  obtain ⟨s0, hid0, hph0, -⟩ := completion_ordinal hpre hX ht hic
    (hclean rc (List.mem_of_getElem? hic)) hrcact
  have hs0 : s0 = phase := Option.some.inj (hph0.symm.trans hphc)
  subst hs0
  have hki : reqIdx L X c s0 = ki := by
    rw [hrcid] at hid0
    simp only [item, Ref.async.injEq, Prod.mk.injEq] at hid0
    exact hid0.1.2.symm
  have hp' : h = producer L X c := hp
  subst hp'
  rw [← hki] at hei
  have hn : issuesBefore L X c (producer L X c) (reqIdx L X c s0) = s0 := issuesBefore_reqIdx hei
  -- the observer's wait found phase `s0 + 1`; the phase `s0` holds one arrival
  obtain ⟨stw, pw, hstw, -, -, hcomp⟩ := hch.okPoll hjw hwwait
  have hstw1 : stw.phase = s0 + 1 := by
    simp only [observedAt, hjw, Option.bind_some, hcomp] at hobsw
    split_ifs at hobsw with hpos
    cases hobsw
    omega
  have hjwl : jw ≤ (X.objects ((slot L c).full 0)).length := (List.getElem?_eq_some_iff.mp hjw).1.le
  have hu := resp_unitTx hpre hX ht (2 * c + 0)
  have hcard := hch.card_unit_arrivals_phase hni (n := 1) (q := s0)
    (fun k r c' tx hk hf ha => (hu.arrive r (List.mem_of_getElem? hk) hf c' tx ha).1)
    (fun k st _ hst => hu.expected k st hst) (incrementsBefore_zero hX ht _) hjwl hstw (by omega)
  obtain ⟨ix, hixm⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
  obtain ⟨-, x, tx, hxi, hxa, hxf, hphx⟩ := Finset.mem_filter.mp hixm
  obtain ⟨g, jj, pcx, rel, scx, sdx, hidx, heidx, -, rfl, hselg, hσx⟩ :=
    resp_arrival hX ht (List.mem_of_getElem? hxi) hxa
  have hgg : g = producer L X c := sel_eq hpre hX ht hselh hselg hei heidx
    ⟨_, (issue_sched hpre hX ht hei).choose_spec, ht.role_warp (Frame.lt_of_get hX hei) (idx_le hei)
      (issue_sched hpre hX ht hei).choose_spec⟩ trivial trivial
    ⟨_, hσx, ht.role_warp (Frame.lt_of_get hX heidx) (idx_le heidx) hσx⟩
  subst hgg
  -- the leader's arrival opening phase `s0` follows `s0` earlier arrivals of its own
  obtain ⟨stx, hstx⟩ := ring_state_at (b := ⟨.clc, 0, true⟩) hpre hX ht Nat.one_pos hxi
    (ring_pos (b := ⟨.clc, 0, true⟩) hpre hX ht Nat.one_pos hxi (by rw [hxa]; intro m h; cases h))
  have hstx : stateBefore (X.objects ((slot L c).full 0)) ix = some stx := hstx
  have hphs : stx.phase = s0 := by
    have : phaseAt (X.objects ((slot L c).full 0)) ix = some stx.phase := by simp [phaseAt, hstx]
    rw [hphx] at this
    exact (Option.some.inj this).symm
  have hux := hch.unit_arrival_phase hni hxi hstx hxa hxf
  rw [hu.expected ix stx hstx, hphs,
    incrementsBefore_eq_zero _ (incrementsBefore_zero hX ht _)] at hux
  have hunits := resp_units hpre hX ht hxi hidx hselg heidx
    ⟨_, hσx, ht.role_warp (Frame.lt_of_get hX heidx) (idx_le heidx) hσx⟩ trivial
  have harr : arrivals ((slot L c).full 0) ((X.tr (producer L X c)).take jj) = s0 := by
    omega
  have hkind : (⟨pcx, .arrive ((slot L c).full 0) 16 1 rel scx⟩ : Event).kind =
      .arrive (Bar.loc L ((producer L X c) / L.block) ⟨.clc, 0, true⟩) 16 1 rel scx := by
    simp [hcta2]
    rfl
  have hfield := ht.lead_arrive_after_issue (Frame.lt_of_get hX heidx) heidx hσx
    (show Loader.leader L (producer L X c) = true by simp [Loader.leader, hcta2]) hkind
  rw [hcta2] at hfield
  have harr' : arrivals (Bar.loc L (2 * c) ⟨.clc, 0, true⟩) ((X.tr (producer L X c)).take jj) =
      s0 := harr
  have hltk : reqIdx L X c s0 < jj := by
    by_contra hle
    have hsub := List.Sublist.countP_le (p := clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩))
      (List.take_sublist_take_left (l := X.tr (producer L X c)) (show jj ≤ reqIdx L X c s0 by
        omega))
    have hiss : issuesBefore L X c (producer L X c) (reqIdx L X c s0) =
        ((X.tr (producer L X c)).take (reqIdx L X c s0)).countP
          (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩)) := rfl
    omega
  -- the release and the acquire
  obtain ⟨hrelt, hrels⟩ := (ht.sync_flags (Frame.lt_of_get hX heidx) heidx
    (Frame.event_state ht.sound hX ht.tracked heidx (by simp)).choose_spec).2 _ _ _ _ _ rfl
  subst hrelt hrels
  obtain ⟨dw, hσw⟩ := Frame.event_state ht.sound hX ht.tracked hew (by simp)
  obtain ⟨-, hacqs⟩ := (ht.sync_flags hwlt hew hσw).1 _ _ _ _ _ rfl
  subst hacqs
  rw [hobj] at hew
  have hsc1 : SameCluster L (producer L X c) wt := ⟨Frame.lt_of_get hX heidx, hwlt, by rw [hcw]⟩
  have hsc2 : SameCluster L wt (producer L X c) := ⟨hwlt, Frame.lt_of_get hX heidx, by rw [hcw]⟩
  have hub := MbarRing.Slot.updateBeforeWait_of_phase hch hni hxi hxf hjw
    (hch.waited_no_fault hjw hwwait) hwwait hphx hobsw
  rw [hidx, hwid] at hub
  have hms : MSync L X (producer L X c, reqIdx L X c s0) (wt, f2) :=
    ⟨(producer L X c, jj), (wt, wk), (slot L c).full 0, .cluster, .cluster, ⟨16, 1, pcx, heidx⟩,
      ⟨⟨pcw, parw, hew⟩, hub⟩, ⟨hsc1, hsc2⟩, rfl, hw2, hf2, rfl, by omega⟩
  rw [hki] at hms
  exact Relation.TransGen.single (Or.inr (Or.inr (Or.inl hms)))
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The order of a cluster's requests -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
theorem issueBeforeObservers (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : IssueBeforeObservers L X :=
  fun _ _ _ _ hi ho => issue_baseCausality_observer hpre hX ht hi ho

theorem requestsBeforeFailure (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) : RequestsBeforeFailure L X := by
  intro ⟨h, ki⟩ s tg ⟨h', ki'⟩ s' tg' r' ⟨pc, hei⟩ ⟨pc', hei'⟩ ⟨c0, hc0, c1, hc1, hcc⟩ hres hnone
  set c := c0 / 2
  obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := c) hpre hX ht hei hc0 rfl
  obtain ⟨hp', hmb', -, -⟩ := issue_facts (c := c) hpre hX ht hei' hc1 hcc.symm
  have hfail : ¬ Loader.claims r' := by simp [Loader.claims, hnone]
  have hle := issues_le_failed hpre hX ht hv (c := c) (hp ▸ hei) hc0 rfl ⟨pc', hei'⟩
    ⟨c1, hc1, hcc.symm⟩ hres hfail
  simp only at hle
  subst hp
  subst hp'
  have hlen' : ki' < (X.tr (producer L X c)).length := len_of_get hei'
  rcases Nat.lt_or_ge ki ki' with hlt | hge
  · exact .inr (.single (.inl (po_of_not_access rfl hlt hlen' (by simp [hei', Event.acc]))))
  · rcases Nat.lt_or_eq_of_le hge with hgt | heq
    · exfalso
      have hlen : ki < (X.tr (producer L X c)).length := len_of_get hei
      have := issues_inj (L := L) (c := c) hei hei' (by simp [clcIssuesTo, hmb])
        (by simp [clcIssuesTo, hmb'])
        (le_antisymm hle (by
          unfold issuesBefore
          exact (List.take_sublist_take_left (l := X.tr (producer L X c)) hgt.le).countP_le
            (p := clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩))))
      omega
    · subst heq
      exact .inl rfl
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The number of a cluster's tasks -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A response that claims a CTA is a successful response, naming a valid task. -/
theorem claims_valid (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {i : EvId}
    {s : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i s tg) {r : ClcResponse}
    (hr : (X.clc i).resolved = some r) (hc : Loader.claims r) :
    ∃ t, X.clcState.response (Clc.requestId i) = some (some t) ∧ t < 512 := by
  obtain ⟨task, htask, rfl⟩ := (hX.clc.2.2.2.1 i s tg hi).1.result r hr
  cases task with
  | none => exact absurd hc (by simp [Loader.claims, Clc.responseOf])
  | some t =>
    have hv := (Clc.owned_of_reachable hX.clc.1).response_valid _ t htask
    have hlt := hv.2.1
    rw [hpre.oneDimLaunch.1.2.2.2.1, hpre.grid, hpre.cluster] at hlt
    exact ⟨t, htask, by omega⟩

/-- The leader's `n`-th earlier request, for `n` below a request's number, was answered with a
valid task. -/
theorem request_valid (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {c ki pc : Nat} {sp : Clc.Spec}
    {tg : List Nat} (hei : X.get (producer L X c, ki) = some ⟨pc, .clcIssue sp tg⟩) {n : Nat}
    (hn : n < issuesBefore L X c (producer L X c) ki) :
    ∃ i t, (∃ s tg', X.ClcIssue i s tg') ∧ i.1 = producer L X c ∧ issuesBefore L X c i.1 i.2 = n ∧
      X.clcState.response (Clc.requestId i) = some (some t) ∧ t < 512 := by
  set h := producer L X c
  have hpsel : consumerSel L c 2 h = true := producer_sel hpre c
  simp only [consumerSel, decide_eq_true_eq] at hpsel
  have hhcta : h / L.block = 2 * c := by simpa [ctaOf] using hpsel.1
  have hh := Frame.lt_of_get hX hei
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hei (by simp)
  obtain ⟨b, hb, hby, -, -, -⟩ := (ht.ring_event hh hei hσ).clc _ _ rfl
  obtain ⟨rg, sl, f⟩ := b
  simp only [Bar.Valid] at hb
  cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  obtain ⟨⟨sd, rfl⟩, -⟩ := hby
  obtain ⟨hcount, hreads⟩ := ht.sched_issue hh hei hσ rfl
  have hcnt : issuesBefore L X c h ki ≤
      okPolls (Bar.loc L (2 * c) ⟨.clc, 0, true⟩) ((X.tr h).take ki) := by
    unfold issuesBefore
    rw [← hhcta]
    exact hcount
  obtain ⟨w, pcw, pw, acqw, scw, hw, hew, hcw⟩ := nth_poll (X := X) (g := h) (j := ki)
    (m := Bar.loc L (2 * c) ⟨.clc, 0, true⟩) (o := n) (by omega)
  obtain ⟨pcr, src, bs, rr, hr, hfoot, hrr, hcl⟩ :=
    hreads w pcw pw acqw scw hw (by rw [hhcta]; exact hew)
  obtain ⟨i2, s2, tg2, r2, -, -, -, hord2, ho2, hres2, hbytes2⟩ :=
    hv c h w pcw pw acqw scw (by rw [hhcta]; omega) (by rw [hhcta]; exact hew)
  rw [hhcta] at hord2
  obtain rfl := read_response (hbytes2 pcr src bs hr hfoot) hrr
  obtain ⟨s2', tg2', hi2, hct2, -⟩ := ho2.2.2.choose_spec.clc
  obtain ⟨pc2, he2⟩ := hi2
  obtain ⟨hp2, -, -, -⟩ := issue_facts (c := c) hpre hX ht he2 hct2 (by rw [hhcta]; omega)
  obtain ⟨t, hres, htl⟩ := claims_valid hpre hX ⟨pc2, he2⟩ hres2 hcl
  refine ⟨i2, t, ⟨s2', tg2', pc2, he2⟩, hp2, ?_, hres, htl⟩
  rw [hp2]
  unfold issuesBefore
  rw [← hp2]
  exact hord2.trans hcw

/-- **A request has at most as many earlier requests as the grid has clusters.** -/
theorem issues_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {c ki pc : Nat} {sp : Clc.Spec}
    {tg : List Nat} (hei : X.get (producer L X c, ki) = some ⟨pc, .clcIssue sp tg⟩) :
    issuesBefore L X c (producer L X c) ki ≤ 512 := by
  set n0 := issuesBefore L X c (producer L X c) ki
  have hex : ∀ n, n < n0 → ∃ t, ∃ i, (∃ s tg', X.ClcIssue i s tg') ∧ i.1 = producer L X c ∧
      issuesBefore L X c i.1 i.2 = n ∧ X.clcState.response (Clc.requestId i) = some (some t) ∧
      t < 512 := fun n hn => by
    obtain ⟨i, t, h⟩ := request_valid hpre hX ht hv hei hn
    exact ⟨t, i, h⟩
  let f : Nat → Nat := fun n => if hn : n < n0 then Classical.choose (hex n hn) else 0
  have hf : ∀ n (hn : n < n0), ∃ i, (∃ s tg', X.ClcIssue i s tg') ∧ i.1 = producer L X c ∧
      issuesBefore L X c i.1 i.2 = n ∧ X.clcState.response (Clc.requestId i) = some (some (f n)) ∧
      f n < 512 := fun n hn => by
    simp only [f, hn, ↓reduceDIte]
    exact Classical.choose_spec (hex n hn)
  have hmaps : Set.MapsTo f (Finset.range n0 : Set Nat) (Finset.range 512 : Set Nat) := by
    intro n hn
    obtain ⟨i, -, -, -, -, hlt⟩ := hf n (Finset.mem_range.mp hn)
    exact Finset.mem_range.mpr hlt
  have hinj : Set.InjOn f (Finset.range n0 : Set Nat) := by
    intro n hn m hm hnm
    obtain ⟨i, ⟨s, tg1, pci, hei1⟩, hpi, hni, hri, -⟩ := hf n (Finset.mem_range.mp hn)
    obtain ⟨j, ⟨s', tg2, pcj, hej⟩, hpj, hnj, hrj, -⟩ := hf m (Finset.mem_range.mp hm)
    rw [hnm] at hri
    have hid := (Clc.owned_of_reachable hX.clc.1).response_inj hri hrj
    simp only [Clc.requestId, Nat.pair_eq_pair] at hid
    obtain ⟨i1, i2⟩ := i
    obtain ⟨j1, j2⟩ := j
    simp only at hid hni hnj
    obtain ⟨rfl, rfl⟩ := hid
    exact hni.symm.trans hnj
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using this

/-- **Every thread polls its CTA's response barrier successfully at most once per task of its
cluster**: at most once more than the grid has clusters. -/
theorem polls_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) (g : Nat) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ≤ 513 := by
  by_contra hlt
  push Not at hlt
  have hlen : (X.tr g).take (X.tr g).length = X.tr g := List.take_length
  obtain ⟨w, pcw, pw, acqw, scw, -, hew, hcw⟩ := nth_poll (X := X) (g := g) (j := (X.tr g).length)
    (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (o := 513) (by rw [hlen]; omega)
  obtain ⟨i, s, tg, r, ⟨pci, hei⟩, hic, -, hord, ho, -, -⟩ :=
    hv (g / L.block / 2) g w pcw pw acqw scw rfl hew
  obtain ⟨s', tg', ⟨pc', he'⟩, hct', -⟩ := ho.2.2.choose_spec.clc
  rw [hei] at he'
  cases he'
  obtain ⟨hp, -, -, -⟩ := issue_facts (c := g / L.block / 2) hpre hX ht hei hct' rfl
  obtain ⟨i1, i2⟩ := i
  simp only at hp hei hord
  subst hp
  have hle := issues_le hpre hX ht hv hei
  unfold issuesBefore at hle
  omega
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Distinct tensor stores write distinct output bytes -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy TensorDescriptor
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The tile of cluster task `t`, as the consumers compute it from the task's first CTA. -/
@[expose] def tileOf (t : Nat) : Nat × Nat := (t / 256 % 2 * 8 + t % 8, t / 8 % 32)

theorem tileOf_inj {t t' : Nat} (ht : t < 512) (ht' : t' < 512) (h : tileOf t = tileOf t') :
    t = t' := by
  simp only [tileOf, Prod.mk.injEq] at h
  omega

/-- The arbitration state's responses name valid tasks of distinct requests. -/
theorem owned (hX : Consistent L kernel Prod mem0 X) : Clc.Owned (Clc.ValidTask L) X.clcState :=
  Clc.owned_of_reachable hX.clc.1

/-- **The task a request is answered with.** A request whose response names a first CTA `x` was
answered with the cluster task `t = x / 2 < 512`. -/
theorem request_task (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {i : EvId}
    {s : Clc.Spec} {tg : List Nat} (hi : X.ClcIssue i s tg) {r : ClcResponse}
    (hr : (X.clc i).resolved = some r)
    (hx : (r.firstCta.map fun c => c.1.toNat).getD Loader.none32 ≠ Loader.none32) :
    ∃ t, t < 512 ∧ X.clcState.response (Clc.requestId i) = some (some t) ∧
      (r.firstCta.map fun c => c.1.toNat).getD Loader.none32 = 2 * t := by
  obtain ⟨task, htask, rfl⟩ := (hX.clc.2.2.2.1 i s tg hi).1.result r hr
  rcases task with _ | t
  · exact absurd (by simp [Clc.responseOf]) hx
  have hv := (owned hX).response_valid _ t htask
  have ht : t < 512 := by
    obtain ⟨-, h1, -⟩ := hv
    rw [hpre.oneDimLaunch.1.2.2.2.1, hpre.grid, hpre.cluster] at h1
    omega
  refine ⟨t, ht, htask, ?_⟩
  simp only [Clc.responseOf, Option.map_some, Option.getD_some, BitVec.toNat_ofNat,
    Launch.oneDim_ctaidOf hpre.oneDimLaunch.1, clusterStart_eq hpre]
  omega

/-- The tile of a consumer's task is the tile of a cluster task: its cluster's own for the first
task, the answer of its cluster's request numbered `E - 1` for task `E > 0`. -/
theorem tile_task (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {g k E m n : Nat} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (h : Consumer.TileAt L g ((X.tr g).take k) E m n) :
    ∃ t, t < 512 ∧ (m, n) = tileOf t ∧
      ((E = 0 ∧ t = g / L.block / 2) ∨
        (0 < E ∧ ∃ i s tg, X.ClcIssue i s tg ∧ i.1 / L.block = 2 * (g / L.block / 2) ∧
          issuesBefore L X (g / L.block / 2) i.1 i.2 = E - 1 ∧
          X.clcState.response (Clc.requestId i) = some (some t))) := by
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hC : g / L.block < 1024 := by
    rw [← hgrid]
    exact (Nat.div_lt_iff_lt_mul (by rw [hblock]; decide)).mpr hg
  rcases h with
    ⟨rfl, rfl, rfl⟩ | ⟨x, hE, ⟨j, pc, p, acq, sc, pcr, a, bs, rr, hj, hcj, hj1, hrr, hxe⟩,
      hx, rfl, rfl⟩
  · refine ⟨g / L.block / 2, by omega, ?_, .inl ⟨rfl, rfl⟩⟩
    simp only [tileOf, Loader.claimM, Loader.claimN, Prod.mk.injEq]
    split_ifs <;> omega
  · have hj1l : j + 1 < k := by
      have := (List.getElem?_eq_some_iff.mp hj1).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt (by omega)] at hj
    rw [List.getElem?_take_of_lt hj1l] at hj1
    rw [List.take_take, Nat.min_eq_left (by omega)] at hcj
    have hjg : X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq
        sc⟩ := hj
    have hjg1 : X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ := hj1
    obtain ⟨i, s, tg, r, hi, hic, -, hcnt, hobs, hres, hread⟩ :=
      hv (g / L.block / 2) g j pc p acq sc rfl hjg
    obtain ⟨pcr', a', bs', hget', hfoot⟩ := ht.poll_read hg hjg (len_of_get hjg1)
    rw [hjg1] at hget'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at hget'
    obtain ⟨-, rfl, rfl⟩ := hget'
    have hbs := hread pcr a bs hjg1 hfoot
    subst hbs
    rw [responseOf_clc] at hrr
    cases hrr
    obtain ⟨t, htl, htask, hxt⟩ := request_task hpre hX hi hres (hxe ▸ hx)
    refine ⟨t, htl, ?_, .inr ⟨hE, i, s, tg, hi, hic, ?_, htask⟩⟩
    · rw [hxe, hxt]
      simp only [tileOf, Loader.claimM, Loader.claimN, Prod.mk.injEq]
      split_ifs <;> omega
    · simp only [issuesBefore]
      rw [hcnt, hcj]

/-- A store's slot is in the box of the output map. -/
theorem store_slot {b : Nat} {cls : AllocationClass} {origin : Fin 2 → Int} {sb : Loc}
    {x y z : Nat} {l : Loc}
    (h : TensorStore.writeLoc ⟨⟨1, Fp16Gemm8192.mapD b cls, origin, sb, none⟩, none⟩ x y z =
      some l) :
    x < 32 ∧ y < 128 ∧ z < 2 := by
  unfold TensorStore.writeLoc TensorTransfer.slotAt at h
  split_ifs at h with hx hy hz
  · simp only [Fp16Gemm8192.mapD, encodeTiled, TensorTile.count, TensorTile.step, TensorTile.rows,
      TensorTile.rowsOf, Format.bytes] at hx hy hz
    simp at hx hy hz
    omega
  all_goals simp at h

/-- **Where a tensor store writes**: the element byte of its slice's column `x` and its group's row
`y` of its task's tile. -/
theorem store_loc (hpre : Pre P L mem0) (ht : ThreadFacts L X) {g k pc a : Nat}
    {sp : TensorStore.Spec} {c : Consumer.D} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) {x y z : Nat} {l : Loc}
    (hl : TensorStore.writeLoc sp x y z = some l) :
    ∃ s : Fin 8, c.site = .tma s ∧ Consumer.first L g = true ∧ c.m < 16 ∧ c.n < 32 ∧ x < 32 ∧
      y < 128 ∧ z < 2 ∧
      l = (elementLoc P.dBase (outputRow c.m (g / L.block % 2) (Consumer.tidOf L g / 32 / 4) y)
        (outputCol c.n s x)).at z ∧
      Consumer.TileAt L g ((X.tr g).take k) (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
        ((X.tr g).take k) - 1) c.m c.n := by
  obtain ⟨s, hs, hfirst, hm, hn, hrows, hred, horig, htile⟩ := ht.store_tile hg he hσ
  obtain ⟨hp, hmap⟩ := ht.store_map hg he hσ rfl
  rw [hpre.paramD] at hp
  obtain rfl : P.dMap = a := (Prod.mk.inj (Option.some.inj hp)).2
  rw [hpre.mapD] at hmap
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := sp
  simp only at hrows hred horig hmap hl
  subst hrows hred
  simp only [Option.some.injEq, Sigma.mk.injEq] at hmap
  obtain ⟨rfl, hdesc⟩ := hmap
  cases hdesc
  have hq : Consumer.tidOf L g / 32 / 4 < 2 := by
    have := ht.role_warp hg (len_of_get he).le hσ
    simp only [roleWarp] at this
    show g % L.block / 32 / 4 < 2
    omega
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have horigin : origin = outputOrigin (taskOfTile c.m c.n) (g / L.block % 2)
      (Consumer.tidOf L g / 32 / 4) s.val := by
    funext i
    rw [horig i]
    simp only [outputOrigin, tensorOrigin, tileM_taskOfTile _ hn, tileN_taskOfTile _ hn,
      outputCol, outputRow]
    split_ifs <;> push_cast <;> omega
  subst horigin
  obtain ⟨hx, hy, hz⟩ := store_slot hl
  have hw := output_writeLoc (base := P.dBase) (cls := P.dClass) (shared := sb)
    (taskOfTile_lt hm hn) hr hq s.isLt hx hy hz
  rw [hw, tileM_taskOfTile _ hn, tileN_taskOfTile _ hn] at hl
  exact ⟨s, hs, hfirst, hm, hn, hx, hy, hz, (Option.some.inj hl).symm, htile⟩

theorem countP_take_le {α : Type} {xs : List α} {p : α → Bool} {m n : Nat} (h : m ≤ n) :
    (xs.take m).countP p ≤ (xs.take n).countP p :=
  List.Sublist.countP_le (List.take_sublist_take_left h)

/-- A consumer's TMA store of slice `s` has made `16 E + 2 s + 2` output barrier arrivals, for its
`E + 1` successful response polls. -/
theorem tma_outBars (ht : ThreadFacts L X) {g k : Nat} {e : Event} {c : Consumer.D} {s : Fin 8}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) (hs : c.site = .tma s) :
    Consumer.outBars L g ((X.tr g).take k) + 16 =
      16 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) + 2 * s.val + 2 ∧
    1 ≤ Consumer.outBars L g ((X.tr g).take k) := by
  obtain ⟨q, h1, h2⟩ := ht.cons_bar_phase hg hσ
  have h3 := ht.cons_clc hg he hσ
  obtain ⟨h2k, ⟨pcb, hbar⟩, -⟩ := ht.cons_tma_prev hg (len_of_get he) hσ hs
  have hm := countP_take_le (xs := X.tr g) (p := Consumer.isOutBar L g)
    (show k - 2 + 1 ≤ k by omega)
  have hstep : ((X.tr g).take (k - 2 + 1)).countP (Consumer.isOutBar L g) =
      ((X.tr g).take (k - 2)).countP (Consumer.isOutBar L g) + 1 := by
    have hbar' : (X.tr g)[k - 2]? = some ⟨pcb, .bar (Consumer.outId L g) (some 128)⟩ := hbar
    rw [List.take_add_one, hbar', Option.toList_some, List.countP_append]
    simp [Consumer.isOutBar]
  simp only [Consumer.D.clcHold, Consumer.tileOpen, Consumer.D.inEpi, Consumer.D.outPhase, hs]
    at h1 h2 h3
  unfold Consumer.outBars at h2 ⊢
  omega

/-- Two TMA stores of one slice by one thread, after equally many successful response polls, are
one event: an output barrier arrival comes between two of them. -/
theorem tma_inj (ht : ThreadFacts L X) {g k k' : Nat} {pc pc' a a' : Nat}
    {sp sp' : TensorStore.Spec} {c c' : Consumer.D} {s : Fin 8} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩)
    (he' : X.get (g, k') = some ⟨pc', .tensorStore a' sp'⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some (.inr (.cons c))))
    (hσ' : Frame.stateAt (code L) X g k' = some (some (.inr (.cons c')))) (hs : c.site = .tma s)
    (hs' : c'.site = .tma s)
    (hp : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k')) : k = k' := by
  have hb := (tma_outBars ht hg he hσ hs).1
  have hb' := (tma_outBars ht hg he' hσ' hs').1
  have key : ∀ {k k' : Nat} {pc a : Nat} {sp : TensorStore.Spec} {c' : Consumer.D},
      X.get (g, k) = some ⟨pc, .tensorStore a sp⟩ →
      Frame.stateAt (code L) X g k' = some (some (.inr (.cons c'))) → c'.site = .tma s → k < k' →
      k' < (X.tr g).length →
      Consumer.outBars L g ((X.tr g).take k) < Consumer.outBars L g ((X.tr g).take k') := by
    intro k k' pc a sp c' he hσ' hs' hlt hk'
    obtain ⟨h2, ⟨pcb, hbar⟩, ⟨pcf, hfen⟩⟩ := ht.cons_tma_prev hg hk' hσ' hs'
    have hne1 : k ≠ k' - 1 := by
      rintro rfl
      rw [he] at hfen
      cases hfen
    have hne2 : k ≠ k' - 2 := by
      rintro rfl
      rw [he] at hbar
      cases hbar
    have hm1 := countP_take_le (xs := X.tr g) (p := Consumer.isOutBar L g)
      (show k ≤ k' - 2 by omega)
    have hm2 := countP_take_le (xs := X.tr g) (p := Consumer.isOutBar L g)
      (show k' - 2 + 1 ≤ k' by omega)
    have hstep : ((X.tr g).take (k' - 2 + 1)).countP (Consumer.isOutBar L g) =
        ((X.tr g).take (k' - 2)).countP (Consumer.isOutBar L g) + 1 := by
      have hbar' : (X.tr g)[k' - 2]? = some ⟨pcb, .bar (Consumer.outId L g) (some 128)⟩ := hbar
      rw [List.take_add_one, hbar', Option.toList_some, List.countP_append]
      simp [Consumer.isOutBar]
    unfold Consumer.outBars
    omega
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := key he hσ' hs' h (len_of_get he')
    omega
  · exact h
  · have := key he' hσ hs h (len_of_get he)
    omega

/-- **Distinct tensor stores write distinct output bytes.** -/
theorem outputUnique (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) : OutputUnique X := by
  intro i j a a' s s' x y z x' y' z' l hi hj hl hl'
  have hblock := hpre.block
  obtain ⟨g, k⟩ := i
  obtain ⟨g', k'⟩ := j
  obtain ⟨pci, hei⟩ := hi
  obtain ⟨pcj, hej⟩ := hj
  have hg := Frame.lt_of_get hX hei
  have hg' := Frame.lt_of_get hX hej
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hei (by simp)
  obtain ⟨c, rfl⟩ := (ht.access_region hg hei hσ).2.2 a s rfl
  obtain ⟨d', hσ'⟩ := Frame.event_state ht.sound hX ht.tracked hej (by simp)
  obtain ⟨c', rfl⟩ := (ht.access_region hg' hej hσ').2.2 a' s' rfl
  obtain ⟨s0, hs0, hf0, hm0, hn0, hx0, hy0, hz0, hl0, htile⟩ := store_loc hpre ht hg hei hσ hl
  obtain ⟨s1, hs1, hf1, hm1, hn1, hx1, hy1, hz1, hl1, htile'⟩ := store_loc hpre ht hg' hej hσ' hl'
  -- the byte fixes the tile, the CTA rank, the warp group, the slice and the slot
  have ha := congrArg Loc.addr (hl0.symm.trans hl1)
  simp only [elementLoc, Loc.at, outputRow, outputCol] at ha
  have hs0l := s0.isLt
  have hs1l := s1.isLt
  have hr0 : g / L.block % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hr1 : g' / L.block % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hq0 : Consumer.tidOf L g / 32 / 4 < 2 := by
    have := ht.role_warp hg (len_of_get hei).le hσ
    simp only [roleWarp] at this
    show g % L.block / 32 / 4 < 2
    omega
  have hq1 : Consumer.tidOf L g' / 32 / 4 < 2 := by
    have := ht.role_warp hg' (len_of_get hej).le hσ'
    simp only [roleWarp] at this
    show g' % L.block / 32 / 4 < 2
    omega
  have hcol : 256 * c.n + 32 * s0.val + x = 256 * c'.n + 32 * s1.val + x' ∧ z = z' ∧
      512 * c.m + 256 * (g / L.block % 2) + 128 * (Consumer.tidOf L g / 32 / 4) + y =
        512 * c'.m + 256 * (g' / L.block % 2) + 128 * (Consumer.tidOf L g' / 32 / 4) + y' := by
    omega
  obtain ⟨hcol, rfl, hrow⟩ := hcol
  obtain ⟨hm, hr, hq, rfl⟩ := outputRow_injective hr0 hq0 hy0 hr1 hq1 hy1
    (by simp only [outputRow]; omega)
  obtain ⟨hn, hs, rfl⟩ := outputCol_injective hs0l hx0 hs1l hx1 (by simp only [outputCol]; omega)
  have hs01 : s0 = s1 := Fin.ext hs
  subst hs01
  -- the tile fixes the cluster task, hence the cluster and the task's number
  obtain ⟨t, htl, htt, hcase⟩ := tile_task hpre hX ht hv hg (len_of_get hei).le htile
  obtain ⟨t', htl', htt', hcase'⟩ := tile_task hpre hX ht hv hg' (len_of_get hej).le htile'
  have htt0 : t = t' := tileOf_inj htl htl' (by rw [← htt, ← htt', hm, hn])
  subst htt0
  have hlaunch : ∀ {h : Nat} {i : EvId} {s : Clc.Spec} {tg : List Nat}, h < L.threads →
      X.tr h ≠ [] → X.ClcIssue i s tg → h / L.block / 2 = t →
      X.clcState.response (Clc.requestId i) = some (some t) → False := by
    intro h i s tg hh hne hi hct hres
    have hown := hX.clc.2.2.2.2 ⟨i, s, tg, hi⟩ h hh hne
    simp only [clusterOfCta_eq hpre] at hown
    rw [hct] at hown
    exact (owned hX).response_not_launched hres hown
  have hne : ∀ {h kk : Nat} {e : Event}, X.get (h, kk) = some e → X.tr h ≠ [] := by
    intro h kk e he hn
    have := len_of_get he
    simp only [hn, List.length_nil] at this
    omega
  have hcl : g / L.block / 2 = g' / L.block / 2 ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) - 1 =
        okPolls (Bar.loc L (g' / L.block) ⟨.clc, 0, true⟩) ((X.tr g').take k') - 1 := by
    rcases hcase with ⟨hE, hct⟩ | ⟨hE, i1, t1, tg1, hi1, hic1, hcnt1, hres1⟩ <;>
      rcases hcase' with ⟨hE', hct'⟩ | ⟨hE', i2, t2, tg2, hi2, hic2, hcnt2, hres2⟩
    · exact ⟨hct.symm.trans hct', hE.trans hE'.symm⟩
    · exact (hlaunch hg (hne hei) hi2 hct.symm hres2).elim
    · exact (hlaunch hg' (hne hej) hi1 hct'.symm hres1).elim
    · have hreq := (owned hX).response_inj hres1 hres2
      simp only [Clc.requestId, Nat.pair_eq_pair] at hreq
      obtain ⟨hi12, hk12⟩ := hreq
      have hcc : g / L.block / 2 = g' / L.block / 2 := by
        rw [hi12] at hic1
        omega
      refine ⟨hcc, ?_⟩
      rw [hcc, hi12, hk12] at hcnt1
      omega
  obtain ⟨hcc, hE⟩ := hcl
  -- the thread: the CTA of the cluster by its rank, the group's first thread
  have hgg : g = g' := by
    have hcta : g / L.block = g' / L.block := by omega
    simp only [Consumer.first, decide_eq_true_eq, Nat.or_eq_zero_iff] at hf0 hf1
    have h1 := Nat.div_add_mod g L.block
    have h2 := Nat.div_add_mod g' L.block
    simp only [Consumer.tidOf] at hq hf0 hf1
    rw [hcta] at h1
    omega
  subst hgg
  obtain ⟨hb, hb1⟩ := tma_outBars ht hg hei hσ hs0
  obtain ⟨hb', hb1'⟩ := tma_outBars ht hg hej hσ' hs1
  have hkk := tma_inj ht hg hei hej hσ hσ' hs0 hs1 (by omega)
  subst hkk
  exact ⟨rfl, rfl, rfl, rfl⟩
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Every cluster task's tile is stored -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy TensorDescriptor
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A request is its cluster's leader scheduler's, from the leader CTA, on that CTA's response
barrier. -/
theorem issue_leader (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {h ki pc : Nat} {sp : Clc.Spec} {tg : List Nat}
    (he : X.get (h, ki) = some ⟨pc, .clcIssue sp tg⟩) :
    h / L.block = 2 * (h / L.block / 2) ∧ h = producer L X (h / L.block / 2) ∧
      sp.mbar = Bar.loc L (2 * (h / L.block / 2)) ⟨.clc, 0, true⟩ := by
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hh := Frame.lt_of_get hX he
  have hC : h / L.block < 1024 := by
    rw [← hgrid]
    exact (Nat.div_lt_iff_lt_mul (by rw [hblock]; decide)).mpr hh
  have hmem := ht.clc_multicast h ki pc sp tg he (2 * (h / L.block / 2)) (by omega) (by omega)
  obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := h / L.block / 2) hpre hX ht he hmem (by omega)
  have hsel := producer_sel (X := X) hpre (h / L.block / 2)
  rw [← hp] at hsel
  simp only [consumerSel, decide_eq_true_eq] at hsel
  have h0 : ctaOf 2 = 0 := by decide
  rw [h0] at hsel
  exact ⟨by omega, hp, hmb⟩

/-- A response naming a valid task claims a CTA. -/
theorem claims_task (hpre : Pre P L mem0) {i : EvId} {t : Nat} (ht : t < 512) :
    Loader.claims (Clc.responseOf L i (some t)) := by
  simp only [Loader.claims, Clc.responseOf, Option.map_some, Option.getD_some,
    Launch.oneDim_ctaidOf hpre.oneDimLaunch.1, clusterStart_eq hpre]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t * 2 < 2 ^ 32)]
  unfold Loader.none32
  omega

/-- A trace without undefined behaviour has none in its prefixes. -/
theorem take_no_ub {g k : Nat} (hub : ∀ j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) :
    ∀ e ∈ (X.tr g).take k, ∀ f, e.kind ≠ .ub f := by
  intro e he f hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hjl : j < ((X.tr g).take k).length := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_take] at hjl
  rw [List.getElem?_take_of_lt (by omega)] at hj
  apply hub j e.pc f
  change (X.tr g)[j]? = _
  rw [hj, ← hk]

/-- **A TMA store's number**: a first thread's TMA store of slice `s` of its task `E` (after `E + 1`
successful response polls) is its `(8 E + s)`-th. -/
theorem tma_ordinal (ht : ThreadFacts L X) {g k pc a : Nat} {sp : TensorStore.Spec}
    {c : Consumer.D} {s : Fin 8} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) (hs : c.site = .tma s)
    (hub : ∀ j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) :
    storeIssues ((X.tr g).take k) + 8 =
      8 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) + s.val := by
  obtain ⟨hT1, hT2⟩ := ht.cons_tmas hg hσ
  have hM := hT2 (take_no_ub hub)
  simp only [hT1 s (.inr hs), ↓reduceIte, Consumer.D.tmaPend, hs, Nat.add_zero] at hM
  obtain ⟨-, hO⟩ := (ht.cons_out hg he hσ).1
  simp only [Consumer.D.outLag, hs] at hO
  have hb := (tma_outBars ht hg he hσ hs).1
  omega

/-- **An exited first thread's stores**: for each of its tasks `E` and slice `s`, its TMA store of
slice `s` after `E + 1` successful response polls. -/
theorem exit_store (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g pc : Nat}
    (hg : g < L.threads)
    (hw : g % L.block / 32 < 8) (hf : Consumer.first L g = true)
    (hub : ∀ j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩)
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) {E : Nat}
    (hE : E < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) (s : Fin 8) :
    ∃ k pc a sp c, X.get (g, k) = some ⟨pc, .tensorStore a sp⟩ ∧
      Frame.stateAt (code L) X g k = some (some (.inr (.cons c))) ∧ c.site = .tma s ∧
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) = E + 1 := by
  have htot := ht.cons_exit_tmas hg hw hf hub hlast
  have hsl := s.isLt
  obtain ⟨j, ev, hj, hp, hc⟩ := MbarRing.Slot.exists_nth_countP isTensorStore (xs := X.tr g)
    (c := 8 * E + s.val) (by unfold storeIssues at htot; omega)
  obtain ⟨epc, ek⟩ := ev
  obtain ⟨a, sp, rfl⟩ : ∃ a sp, ek = .tensorStore a sp := by
    unfold isTensorStore at hp
    split at hp
    · rename_i a sp hk
      exact ⟨a, sp, hk⟩
    · cases hp
  have hej : X.get (g, j) = some ⟨epc, .tensorStore a sp⟩ := hj
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hej (by simp)
  obtain ⟨c, rfl⟩ := (ht.access_region hg hej hσ).2.2 a sp rfl
  obtain ⟨s', hs', -⟩ := (ht.cons_out hg hej hσ).2.2.1 a sp rfl
  have hord := tma_ordinal ht hg hej hσ hs' hub
  unfold storeIssues at hord
  rw [hc] at hord
  have hs'l := s'.isLt
  have hss : s' = s := Fin.ext (by omega)
  subst hss
  exact ⟨j, epc, a, sp, c, hej, hσ, hs', by omega⟩

/-- A request's number in its cluster: its leader scheduler's earlier requests. -/
abbrev reqNo (L : Launch) (X : Execution) (i : EvId) : Nat :=
  issuesBefore L X (i.1 / L.block / 2) i.1 i.2

/-- Two requests of one cluster with the same number are one event. -/
theorem request_eq (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i j : EvId} {s s' : Clc.Spec} {tg tg' : List Nat}
    (hi : X.ClcIssue i s tg) (hj : X.ClcIssue j s' tg')
    (hc : i.1 / L.block / 2 = j.1 / L.block / 2) (hn : reqNo L X i = reqNo L X j) : i = j := by
  obtain ⟨pci, hei⟩ := hi
  obtain ⟨pcj, hej⟩ := hj
  obtain ⟨-, hpi, hmi⟩ := issue_leader hpre hX ht hei
  obtain ⟨-, hpj, hmj⟩ := issue_leader hpre hX ht hej
  obtain ⟨g, k⟩ := i
  obtain ⟨g', k'⟩ := j
  simp only at hc hpi hpj hmi hmj hn
  have hgg : g = g' := by rw [hpi, hpj, hc]
  subst hgg
  have hk := issues_inj (X := X) (L := L) (c := g / L.block / 2) hei hej
    (by simp [clcIssuesTo, hmi]) (by simp [clcIssuesTo, hmj]) (by simpa using hn)
  rw [hk]

/-- The response a request was answered with, read after a successful poll, names the request's
task. -/
theorem read_task (hX : Consistent L kernel Prod mem0 X) {i : EvId} {s : Clc.Spec} {tg : List Nat}
    (hi : X.ClcIssue i s tg) {t : Nat}
    (hres : X.clcState.response (Clc.requestId i) = some (some t))
    {r : ClcResponse} (hr : (X.clc i).resolved = some r) : r = Clc.responseOf L i (some t) := by
  obtain ⟨task, htask, rfl⟩ := (hX.clc.2.2.2.1 i s tg hi).1.result r hr
  rw [hres] at htask
  cases htask
  rfl

/-- **An exited first thread processed its cluster's answered tasks**: a request of its cluster
answered with a task numbers fewer requests than the thread's successful response polls, less one.
-/
theorem exit_task (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) (hag : AllResponsesAgree L X) {g pc : Nat}
    (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) {i : EvId} {s : Clc.Spec} {tg : List Nat}
    (hi : X.ClcIssue i s tg) (hic : i.1 / L.block / 2 = g / L.block / 2) {t : Nat} (htl : t < 512)
    (hres : X.clcState.response (Clc.requestId i) = some (some t)) :
    reqNo L X i + 1 < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  obtain ⟨-, j0, pcw, p, acq, sc, pcr, a, bs, rr, hj0, hj1, hfoot, hrr, hnc, hcnt⟩ :=
    ht.cons_exit_tiles hg hw hlast
  by_contra hlt
  set n := okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j0) with hn
  obtain ⟨pci, hei⟩ := hi
  obtain ⟨hcta, hprod, hmb⟩ := issue_leader hpre hX ht hei
  rcases Nat.lt_or_ge n (reqNo L X i) with hlt' | hge
  · -- the leader scheduler read, at its `n`-th poll before the request, a claiming response
    have hh := Frame.lt_of_get hX hei
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hei (by simp)
    obtain ⟨b, hb, hby, -⟩ := (ht.ring_event hh hei hσ).clc _ _ rfl
    obtain ⟨rg, sl, f⟩ := b
    simp only [Bar.Valid] at hb
    cases rg <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
    obtain ⟨⟨sd, rfl⟩, -⟩ := hby
    obtain ⟨hle, hreads⟩ := ht.sched_issue hh hei hσ rfl
    have hreq : ((X.tr i.1).take i.2).countP
        (clcIssuesTo (Bar.loc L (i.1 / L.block) ⟨.clc, 0, true⟩)) = reqNo L X i := by
      simp only [reqNo, issuesBefore]
      rw [← hcta]
    obtain ⟨j1, ev, hj, hp, hc⟩ := MbarRing.Slot.exists_nth_countP
      (okPoll (Bar.loc L (i.1 / L.block) ⟨.clc, 0, true⟩)) (xs := (X.tr i.1).take i.2) (c := n)
      (by unfold okPolls at hle; omega)
    have hj1l : j1 < i.2 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hj1l] at hj
    rw [List.take_take, Nat.min_eq_left hj1l.le] at hc
    obtain ⟨p1, acq1, sc1, hk1⟩ := okPoll_wait_form hp
    have he1 : X.get (i.1, j1) = some ⟨ev.pc, .wait (Bar.loc L (i.1 / L.block) ⟨.clc, 0, true⟩) p1
        true acq1 sc1⟩ := by
      change (X.tr i.1)[j1]? = _
      rw [hj, ← hk1]
    obtain ⟨pcr1, src1, bs1, rr1, hr1, hf1, hrr1, hcl1⟩ := hreads j1 _ _ _ _ hj1l he1
    have hbs := hag (g / L.block / 2) g i.1 j0 j1 pcw ev.pc p p1 pcr pcr1 acq acq1 sc sc1 a src1 bs
      bs1 rfl hic hj0 he1 (hc.trans hn).symm hj1 hfoot hr1 hf1
    subst hbs
    rw [hrr] at hrr1
    cases hrr1
    exact hnc hcl1
  · -- the thread's latest poll reads the response of the request itself
    have hnq : n = reqNo L X i := by omega
    obtain ⟨i2, s2, tg2, r2, hi2, hic2, -, hcnt2, -, hres2, hread⟩ :=
      hv (g / L.block / 2) g j0 pcw p acq sc rfl hj0
    have hbs := hread pcr a bs hj1 hfoot
    subst hbs
    rw [responseOf_clc] at hrr
    cases hrr
    have heq : i2 = i := by
      refine request_eq hpre hX ht hi2 ⟨pci, hei⟩ (by omega) ?_
      have hc2 : i2.1 / L.block / 2 = g / L.block / 2 := by omega
      have h2 : reqNo L X i2 = n := by
        simp only [reqNo, issuesBefore]
        rw [hc2]
        exact hcnt2
      exact h2.trans hnq
    subst heq
    rw [read_task hX ⟨pci, hei⟩ hres hres2] at hnc
    exact hnc (claims_task hpre htl)

/-- **Where a TMA store writes**, slot by slot: the element byte of its slice's column `x` and its
group's row `y` of its tile. -/
theorem store_writeLoc (hpre : Pre P L mem0) (ht : ThreadFacts L X) {g k pc a : Nat}
    {sp : TensorStore.Spec} {c : Consumer.D} {s : Fin 8} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) (hs : c.site = .tma s) :
    ∀ x y z, x < 32 → y < 128 → z < 2 → TensorStore.writeLoc sp x y z = some ((elementLoc P.dBase
      (outputRow c.m (g / L.block % 2) (Consumer.tidOf L g / 32 / 4) y)
      (outputCol c.n s x)).at z) := by
  intro x y z hx hy hz
  obtain ⟨s', hs', -, hm, hn, hrows, hred, horig, -⟩ := ht.store_tile hg he hσ
  rw [hs] at hs'
  cases hs'
  obtain ⟨hp, hmap⟩ := ht.store_map hg he hσ rfl
  rw [hpre.paramD] at hp
  obtain rfl : P.dMap = a := (Prod.mk.inj (Option.some.inj hp)).2
  rw [hpre.mapD] at hmap
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := sp
  simp only at hrows hred horig hmap ⊢
  subst hrows hred
  simp only [Option.some.injEq, Sigma.mk.injEq] at hmap
  obtain ⟨rfl, hdesc⟩ := hmap
  cases hdesc
  have hq : Consumer.tidOf L g / 32 / 4 < 2 := by
    have := ht.role_warp hg (len_of_get he).le hσ
    simp only [roleWarp] at this
    show g % L.block / 32 / 4 < 2
    omega
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have horigin : origin = outputOrigin (taskOfTile c.m c.n) (g / L.block % 2)
      (Consumer.tidOf L g / 32 / 4) s.val := by
    funext i
    rw [horig i]
    simp only [outputOrigin, tensorOrigin, tileM_taskOfTile _ hn, tileN_taskOfTile _ hn,
      outputCol, outputRow]
    split_ifs <;> push_cast <;> omega
  subst horigin
  have hw := output_writeLoc (base := P.dBase) (cls := P.dClass) (shared := sb)
    (taskOfTile_lt hm hn) hr hq s.isLt hx hy hz
  rw [hw, tileM_taskOfTile _ hn, tileN_taskOfTile _ hn]

/-- The first thread of warp group `q` of rank `r` of cluster `c`. -/
abbrev leadOf (L : Launch) (c r q : Nat) : Nat := (2 * c + r) * L.block + 128 * q

/-- **Every slot of every tile is a TMA store's**, in a complete execution without undefined
behaviour. -/
theorem outputCover (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) (hag : AllResponsesAgree L X)
    (hd : Complete L X) (hub : ¬ HasUb X) : OutputCover P L X := by
  intro t htl r hr q hq s
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hcs := hpre.cluster
  have hub' : ∀ g j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩ := fun g j pc f h => hub ⟨_, _, _, h⟩
  -- the lead thread of group `q` of rank `r` of cluster `c`
  have hlead : ∀ c, c < 512 → leadOf L c r q < L.threads ∧ leadOf L c r q % L.block / 32 < 8 ∧
      Consumer.first L (leadOf L c r q) = true ∧ leadOf L c r q / L.block = 2 * c + r ∧
      leadOf L c r q / L.block / 2 = c ∧ leadOf L c r q / L.block % 2 = r ∧
      Consumer.tidOf L (leadOf L c r q) / 32 / 4 = q ∧
      L.clusterOfCta (leadOf L c r q / L.block) = c := by
    intro c hc
    have h1 : leadOf L c r q / L.block = 2 * c + r := by simp only [leadOf, hblock]; omega
    have h2 : leadOf L c r q % L.block = 128 * q := by simp only [leadOf, hblock]; omega
    refine ⟨?_, by rw [h2]; omega, ?_, h1, by omega, by omega, ?_, ?_⟩
    · simp only [Launch.threads, leadOf, hblock, hgrid]
      omega
    · simp only [Consumer.first, Consumer.tidOf, h2, decide_eq_true_eq]
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide
    · simp only [Consumer.tidOf, h2]
      omega
    · rw [clusterOfCta_eq hpre, h1]
      omega
  -- a cluster `c` whose lead thread exited processed task `t` as its task `E`
  have hstore : ∀ c E pc, c < 512 → (X.tr (leadOf L c r q)).getLast? = some ⟨pc, .exit⟩ →
      E < okPolls (Bar.loc L (leadOf L c r q / L.block) ⟨.clc, 0, true⟩) (X.tr (leadOf L c r q)) →
      (∀ t', t' < 512 → (E = 0 ∧ t' = c ∨ 0 < E ∧ ∃ i s tg, X.ClcIssue i s tg ∧
        i.1 / L.block = 2 * c ∧ issuesBefore L X c i.1 i.2 = E - 1 ∧
        X.clcState.response (Clc.requestId i) = some (some t')) → t' = t) →
      ∃ g k pc a sp c', X.get (g, k) = some ⟨pc, .tensorStore a sp⟩ ∧
        Frame.stateAt (code L) X g k = some (some (.inr (.cons c'))) ∧ c'.site = .tma s ∧
        c'.m = tileM t ∧ c'.n = tileN t ∧ g / L.block % 2 = r ∧ Consumer.tidOf L g / 32 / 4 = q ∧
        ∀ x y z, x < 32 → y < 128 → z < 2 → TensorStore.writeLoc sp x y z =
          some ((elementLoc P.dBase (outputRow (tileM t) r q y)
            (outputCol (tileN t) s.val x)).at z) := by
    intro c E pc hc hlast hE hcase
    obtain ⟨hg, hw, hf, -, hcc, hrk, hgq, -⟩ := hlead c hc
    obtain ⟨k, pcs, a, sp, c', he, hσ, hs, hk⟩ := exit_store hX ht hg hw hf (hub' _) hlast hE s
    obtain ⟨-, -, -, hm, hn, -, -, -, htile⟩ := ht.store_tile hg he hσ
    obtain ⟨t', htl', htt, hcase'⟩ := tile_task hpre hX ht hv hg (len_of_get he).le htile
    rw [hk, Nat.add_sub_cancel, hcc] at hcase'
    have htt' := hcase t' htl' hcase'
    subst htt'
    simp only [tileOf, Prod.mk.injEq] at htt
    have hmt : c'.m = tileM t' := by simp only [tileM]; omega
    have hnt : c'.n = tileN t' := by simp only [tileN]; omega
    refine ⟨_, k, pcs, a, sp, c', he, hσ, hs, hmt, hnt, hrk, hgq, fun x y z hx hy hz => ?_⟩
    rw [store_writeLoc hpre ht hg he hσ hs x y z hx hy hz, hmt, hnt, hrk, hgq]
  obtain ⟨hg0, hw0, -, -, -, -, -, hcl0⟩ := hlead t htl
  rcases hd.1 _ hg0 with ⟨-, r0, hown⟩ | ⟨pc0, hlast0⟩
  · -- task `t` was canceled by one request, of a cluster `c` that ran
    rw [hcl0] at hown
    have hresp := (owned hX).owner_response r0 t hown
    obtain ⟨i, sp, tg, rfl, hi⟩ := hX.clc.2.1 _ _ hresp
    obtain ⟨pci, hei⟩ := hi
    have hh := Frame.lt_of_get hX hei
    obtain ⟨hcta, -, -⟩ := issue_leader hpre hX ht hei
    set c := i.1 / L.block / 2 with hcdef
    have hc : c < 512 := by
      have : i.1 / L.block < 1024 := by
        rw [← hgrid]
        exact (Nat.div_lt_iff_lt_mul (by rw [hblock]; decide)).mpr hh
      omega
    obtain ⟨hg, hw, -, -, hcc, -, -, hclc⟩ := hlead c hc
    have hne : X.tr i.1 ≠ [] := by
      intro hn
      have := len_of_get hei
      simp only [hn, List.length_nil] at this
      omega
    have hlaunch := hX.clc.2.2.2.2 ⟨i, sp, tg, pci, hei⟩ i.1 hh hne
    have hcli : L.clusterOfCta (i.1 / L.block) = c := by
      rw [clusterOfCta_eq hpre]
    rw [hcli] at hlaunch
    rcases hd.1 _ hg with ⟨-, r1, hown1⟩ | ⟨pc1, hlast1⟩
    · rw [hclc, hlaunch] at hown1
      cases hown1
    have hET := exit_task hpre hX ht hv hag hg hw hlast1 ⟨pci, hei⟩ (by rw [hcc]) htl hresp
    refine hstore c (reqNo L X i + 1) pc1 hc hlast1 hET fun t' htl' hcase => ?_
    rcases hcase with ⟨h0, -⟩ | ⟨-, i', s', tg', hi', hic', hn', hres'⟩
    · omega
    · have h1 : reqNo L X i' = issuesBefore L X c i'.1 i'.2 := by
        simp only [reqNo]
        rw [show i'.1 / L.block / 2 = c by omega]
      have heq : i' = i := request_eq hpre hX ht hi' ⟨pci, hei⟩ (by omega)
        (by rw [h1, hn', Nat.add_sub_cancel])
      subst heq
      rw [hresp] at hres'
      exact (Option.some.inj (Option.some.inj hres')).symm
  · -- cluster `t` ran its own task first
    obtain ⟨-, j, -, -, -, -, -, -, -, -, -, -, -, -, -, hcnt⟩ :=
      ht.cons_exit_tiles hg0 hw0 hlast0
    refine hstore t 0 pc0 htl hlast0 (by omega) fun t' _ hcase => ?_
    rcases hcase with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rfl
    · omega
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
