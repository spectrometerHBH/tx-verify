-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Protocol.Region
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Lemmas.Exec.Order.OrderNotAccess
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Sources
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Values
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Order
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Observes
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Values
import Kernels.Fp16Gemm8192.Proof.Support

public section

section
/-! # The accessors of the kernel's shared memory regions

Every access covering a byte of a CTA's shared window lies in one region of the window, and is one
of the region's accessors (`regions`):

* the input stages (`IsInputStage`): the tensor loads write them, the MMAs read them as operands
  (`InputRing.write_at`, `InputRing.read_at`);
* the staging buffers (`IsStaging`): the consumers' staging stores write them, their TMA stores
  read them (`OutputRing.store_info`, `OutputRing.tma_info`);
* the CLC response buffer (`IsResponse`): the cancellation requests targeting the CTA write it, the
  threads read it (the request's response address, `RingEvent.clc`);
* the Tensor Memory base word (`IsBase`): the allocation writes it, a consumer reads it back.

A thread's own accesses are placed by the state it fires from (`ThreadFacts.access_region`), an
asynchronous operation's by its issuing event; no bulk copy is issued (`RingEvent.bulk`). The three
accessor premises follow: only tensor loads and MMA reads access the input stages
(`inputAccessors`), only consumer stores and TMA store reads the staging buffers
(`stagingAccessors`), and only cancellation responses targeting a CTA write its response buffer
(`responseWriters`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Region

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A staging byte of a consumer of the first two warp groups. -/
theorem staging_of {l : Loc} {t b : Nat} (hs : l.space = .shared) (ht : t < 256) (hb : b < 2)
    (hlo : L.sharedBase + Consumer.stagingBase t b ≤ l.addr)
    (hhi : l.addr < L.sharedBase + Consumer.stagingBase t b + 8192) : IsStaging L l := by
  simp only [Consumer.stagingBase] at hlo hhi
  have : t / 32 / 4 < 2 := by omega
  exact ⟨hs, by omega, by omega⟩

/-- **The regions of the shared window and their accessors.** An access covering a shared byte is
a tensor load's write or an MMA read of an input stage byte, a consumer's staging store or TMA
store read of a staging byte, a thread's read or a cancellation response's write of a response
buffer byte (of a request targeting the byte's CTA), or a thread's access of a base word byte. -/
theorem regions (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {ref : Ref} {a : Acc} {w : Bool} {l : Loc} (h : X.Intent ref a w) (hc : a.Covers l)
    (hs : l.space = .shared) :
    (IsInputStage L l ∧ ((∃ i x y k, ref = .async i (.write (.load x y k))) ∨
      ∃ i isB idx, ref = .async i (.mmaRead isB idx))) ∨
    (IsStaging L l ∧ ((∃ e pc bs c, ref = .thread e ∧ X.get e = some ⟨pc, .wr a bs⟩ ∧
        V5.Frame.stateAt (code L) X e.1 e.2 = some (some (.inr (.cons c)))) ∨
      ∃ i x y k c, ref = .async i (.read (.store x y k)) ∧
        V5.Frame.stateAt (code L) X i.1 i.2 = some (some (.inr (.cons c))))) ∨
    (IsResponse L l ∧ ((∃ e, ref = .thread e ∧ w = false) ∨
      ∃ i s tg, ref = .async i (.write (.cta l.cta)) ∧ X.ClcIssue i s tg ∧ l.cta ∈ tg)) ∨
    (IsBase L l ∧ ∃ e, ref = .thread e) := by
  obtain ⟨hsp, hct, hlo, hhi⟩ := hc
  rcases Execution.shared_intent h ⟨hsp, hct, hlo, hhi⟩ hs with
    ⟨⟨g, k⟩, rfl, hacc⟩ | ⟨i, isB, idx, rfl⟩ | ⟨⟨gi, ki⟩, x, y, kk, rfl⟩ | ⟨i, x, y, kk, rfl⟩ |
    ⟨⟨gi, ki⟩, c, s, tg, rfl, hi, hm, rfl⟩ | ⟨i, q, sc, rfl, hcopy⟩ | ⟨i, rfl, hpf⟩
  · -- A thread's access.
    rcases hacc with ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨old, new, pc, hget⟩
    · have hg := V5.Frame.lt_of_get hX hget
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
      rcases (ht.access_region hg hget hσ).1 a bs rfl with ⟨hl, hz⟩ | ⟨hl, hz⟩
      · simp only [hl, hz] at hlo hhi
        exact .inr (.inr (.inl ⟨⟨hs, hlo, by omega⟩, .inl ⟨_, rfl, rfl⟩⟩))
      · simp only [hl, hz] at hlo hhi
        exact .inr (.inr (.inr ⟨⟨hs, hlo, hhi⟩, _, rfl⟩))
    · have hg := V5.Frame.lt_of_get hX hget
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
      rcases (ht.access_region hg hget hσ).2.1 a bs rfl with ⟨c, rfl⟩ | ⟨hl, hz⟩
      · obtain ⟨kk, i, el, -, -, -, htid, h1, h2⟩ :=
          OutputRing.store_info hX ht hget hσ ⟨hsp, hct, hlo, hhi⟩
        have hb := OutputRing.stagingOff_bounds (t := Consumer.tidOf L g) (b := kk.val % 2)
          i.isLt el.isLt
        refine .inr (.inl ⟨staging_of (b := kk.val % 2) hs htid (Nat.mod_lt _ (by decide))
          (by omega) (by omega), .inl ⟨_, pc, bs, c, rfl, hget, hσ⟩⟩)
      · simp only [hl, hz] at hlo hhi
        exact .inr (.inr (.inr ⟨⟨hs, hlo, hhi⟩, _, rfl⟩))
    · exact (Safety.no_rmw hX ht hget).elim
  · -- An MMA operand read.
    obtain ⟨-, -, -, -, s, jj, b, -, -, -, -, -, hl, -⟩ :=
      InputRing.read_at hpre ht hX ⟨a, w, h, ⟨hsp, hct, hlo, hhi⟩⟩
    refine .inl ⟨?_, .inr ⟨i, isB, idx, rfl⟩⟩
    rw [hl]
    have hb := b.isLt
    have hj := jj.isLt
    exact InputRing.stageByte_input s.isLt (by split <;> omega) (by omega)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · -- A tensor store's read.
    obtain ⟨-, sp, addr, ⟨pc, hget⟩, -, -⟩ := id h
    have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨c, rfl⟩ := (ht.access_region hg hget hσ).2.2 addr sp rfl
    obtain ⟨-, -, -, -, st, -, -, -, -, -, -, htid, h1, h2, -⟩ :=
      OutputRing.tma_info hX ht hσ h ⟨hsp, hct, hlo, hhi⟩
    exact .inr (.inl ⟨staging_of (b := st.val % 2) hs htid (Nat.mod_lt _ (by decide)) h1 h2,
      .inr ⟨(gi, ki), x, y, kk, c, rfl, hσ⟩⟩)
  · -- A tensor load's write.
    obtain ⟨-, -, -, s, j, -, -, hx, hy, hz, hl, -⟩ :=
      InputRing.write_at ht hX ⟨a, w, h, ⟨hsp, hct, hlo, hhi⟩⟩
    rw [hl]
    exact .inl ⟨InputRing.stageByte_input s.isLt j.isLt hx hy hz, .inl ⟨i, x, y, kk, rfl⟩⟩
  · -- A cancellation response's write.
    obtain ⟨pc, hget⟩ := hi
    have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨⟨rg, sl, f⟩, -, hby, -, hresp, -⟩ := (ht.ring_event hg hget hσ).clc s tg rfl
    have hoff : Bar.responseOff ⟨rg, sl, f⟩ = 144 := by
      cases rg <;> cases f <;> simp only [Bar.clcBy] at hby
      rfl
    simp only [hresp, hoff] at hlo hhi hct
    subst hct
    exact .inr (.inr (.inl ⟨⟨hs, hlo, by omega⟩, .inr ⟨(gi, ki), s, tg, rfl, ⟨pc, hget⟩, hm⟩⟩))
  · -- No linear copy and no bulk prefetch is issued.
    exact (Safety.no_copy hX ht hcopy).elim
  · exact (Safety.no_bulkPrefetch hX ht hpf).elim

/-- **Only tensor loads write the input stages and only MMA operand reads read them.** -/
theorem inputAccessors (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : InputAccessors L X := by
  intro ref a w l h hc hl
  rcases regions hpre hX ht h hc hl.1 with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · exact h'
  all_goals (exfalso; obtain ⟨-, h1, h2⟩ := hl; obtain ⟨-, h3, h4⟩ := h'; omega)

/-- **Only consumer staging stores and TMA store reads access the staging buffers.** -/
theorem stagingAccessors (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : StagingAccessors L X := by
  intro ref a w l h hc hl
  rcases regions hpre hX ht h hc hl.1 with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · exfalso; obtain ⟨-, h1, h2⟩ := hl; obtain ⟨-, h3, h4⟩ := h'; omega
  · exact h'
  all_goals (exfalso; obtain ⟨-, h1, h2⟩ := hl; obtain ⟨-, h3, h4⟩ := h'; omega)

/-- **Only cancellation responses targeting a CTA write its response buffer.** -/
theorem responseWriters (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ResponseWriters L X := by
  intro cta k hk w a bs hw hc
  rcases regions hpre hX ht (Execution.MemWrites.intent hw) hc rfl with
    ⟨⟨-, h1, -⟩, -⟩ | ⟨⟨-, h1, -⟩, -⟩ | ⟨-, ⟨-, -, hf⟩ | ⟨i, s, tg, rfl, hi, hm⟩⟩ | ⟨⟨-, -, h2⟩, -⟩
  · simp only at h1; omega
  · simp only at h1; omega
  · cases hf
  · exact ⟨i, s, tg, rfl, hi, hm⟩
  · simp only at h2; omega

end Region

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The Tensor Memory base word is ordered

Only threads access the base word (`regions`). A thread's write of it is not a consumer's, whose
writes are its staging stores (`ThreadFacts.cons_out`): it is CTA thread 0's allocation write,
event 21, which happens before every role event of its cluster (`ThreadFacts.base_write`). A
thread's read of it is a role event (`ThreadFacts.read_role`). So two writes of a CTA's base word
are one event, and a write happens before every read (`baseOrdered`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Region

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread's access of a base word byte: CTA thread 0's write at event 21, happening before
every role event of its cluster, or a read from a role state. -/
theorem base_access (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g k : Nat}
    {a : Acc} {w : Bool} {l : Loc} (h : X.Access (g, k) a w) (hc : a.Covers l)
    (hl : IsBase L l) :
    l.cta = g / L.block ∧
      ((w = true ∧ g % L.block = 0 ∧ k = 21 ∧ ∀ h j ev r, X.get (h, j) = some ev →
          V5.Frame.stateAt (code L) X h j = some (some (.inr r)) → SameCluster L g h →
            baseCausality L
              X (g, k)
            (h, j)) ∨
        (w = false ∧ (∃ ev, X.get (g, k) = some ev) ∧
          ∃ r, V5.Frame.stateAt (code L) X g k = some (some (.inr r)))) := by
  obtain ⟨hsp, hct, hlo, hhi⟩ := hc
  obtain ⟨-, hb1, hb2⟩ := hl
  rcases h with ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨old, new, pc, hget⟩
  rotate_right
  · exact (Safety.no_rmw hX ht hget).elim
  · have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    rcases (ht.access_region hg hget hσ).1 a bs rfl with ⟨hloc, -⟩ | ⟨hloc, -⟩
    · rw [hloc] at hlo
      simp only at hlo
      omega
    · rw [hloc] at hct
      obtain ⟨r, rfl⟩ := ht.read_role hg hget hσ rfl
      exact ⟨hct, .inr ⟨rfl, ⟨_, hget⟩, r, hσ⟩⟩
  · have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    have hnc : ∀ c, d ≠ .inr (.cons c) := by
      rintro c rfl
      obtain ⟨-, hst, -⟩ := ht.cons_out hg hget hσ
      obtain ⟨s0, i0, el0, -, hloc, -⟩ := hst a bs rfl
      rw [hloc] at hlo
      simp only [Consumer.stagingOff] at hlo
      omega
    rcases (ht.access_region hg hget hσ).2.1 a bs rfl with ⟨c, rfl⟩ | ⟨hloc, -⟩
    · exact absurd rfl (hnc c)
    · rw [hloc] at hct
      obtain ⟨h0, h21, hhb⟩ := ht.base_write hg hget hσ rfl hnc
      exact ⟨hct, .inl ⟨rfl, h0, h21, hhb⟩⟩

/-- **The base word is ordered.** -/
theorem baseOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : BaseOrdered L X := by
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have thread_of : ∀ {ref : Ref} {c : Acc} {w : Bool}, X.Intent ref c w → c.Covers l →
      ∃ g k, ref = .thread (g, k) ∧ X.Access (g, k) c w := by
    intro ref c w h hc
    rcases regions hpre hX ht h hc hl.1 with ⟨⟨-, h1, -⟩, -⟩ | ⟨⟨-, h1, -⟩, -⟩ |
        ⟨⟨-, h1, -⟩, -⟩ | ⟨-, ⟨g, k⟩, rfl⟩
    all_goals try (exfalso; obtain ⟨-, -, h2⟩ := hl; omega)
    exact ⟨g, k, rfl, h⟩
  obtain ⟨g, k, rfl, hae⟩ := thread_of he ha
  obtain ⟨g', k', rfl, haf⟩ := thread_of hf hb
  obtain ⟨hcg, hce⟩ := base_access hX ht hae ha hl
  obtain ⟨hcg', hcf⟩ := base_access hX ht haf hb hl
  have hsame : ∀ {u v : Nat}, u < L.threads → v < L.threads → l.cta = u / L.block →
      l.cta = v / L.block → SameCluster L u v :=
    fun hu hv h1 h2 => ⟨hu, hv, by rw [← h1, ← h2]⟩
  rcases hce with ⟨rfl, h0, h21, hhb⟩ | ⟨rfl, ⟨ev, hev⟩, r, hr⟩ <;>
    rcases hcf with ⟨rfl, h0', h21', hhb'⟩ | ⟨rfl, ⟨ev', hev'⟩, r', hr'⟩
  · exfalso
    apply hne
    have hg : g = g' := by
      have h1 := Nat.div_add_mod g L.block
      have h2 := Nat.div_add_mod g' L.block
      rw [h0] at h1
      rw [h0'] at h2
      rw [← hcg, ← hcg'] at *
      omega
    rw [hg, h21, h21']
  · obtain ⟨evw, hevw⟩ : ∃ ev, X.get (g, k) = some ev := by
      rcases hae with ⟨bs, ⟨pc, h⟩, -⟩ | ⟨bs, ⟨pc, h⟩, -⟩ | ⟨o, n, pc, h⟩ <;> exact ⟨_, h⟩
    exact .inl (.inl
      (hhb g' k' ev' r' hev' hr'
        (hsame (V5.Frame.lt_of_get hX hevw) (V5.Frame.lt_of_get hX hev') hcg hcg')))
  · obtain ⟨evw, hevw⟩ : ∃ ev, X.get (g', k') = some ev := by
      rcases haf with ⟨bs, ⟨pc, h⟩, -⟩ | ⟨bs, ⟨pc, h⟩, -⟩ | ⟨o, n, pc, h⟩ <;> exact ⟨_, h⟩
    exact .inr (.inl
      (hhb' g k ev r hev hr (hsame (V5.Frame.lt_of_get hX hevw) (V5.Frame.lt_of_get hX hev)
        hcg' hcg)))
  · rcases hw with h | h <;> cases h

end Region

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The CLC response buffer is ordered

A response buffer byte of CTA `C` is read by threads of `C`, each right after a successful poll of
`C`'s response barrier (`ThreadFacts.read_poll`), and written by the cancellation requests
targeting `C` (`regions`), all the leader scheduler's of the cluster, numbered by its earlier
requests (`ClcRing.issue_facts`). A reader's poll numbered `p` observes request `p`
(`ReaderValues`).

* A request numbered `n ≤ p` is observed by the reader's poll numbered `n`, before its read
  (`read_write_ordered`).
* A request numbered `n > p` is issued after the reader's read reached a proxy fence of `C`: a
  selected reader's fence before its acknowledgement of response `p`, which the leader polled
  before requesting again (`sel_later`); a consumer's fence before its group's arrival of ordinal
  `p`, whose first thread acknowledged it (`cons_later`).
* Of two requests numbered `n < n'`, the first is observed in `C` by the loader of `C`, whose
  acknowledgement of response `n` precedes the second (`write_write_ordered`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy ClcRing

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Region

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The leader's request numbered after a selected reader's poll comes after the reader's read
reached a proxy fence: the fence before the reader's acknowledgement of that response. -/
theorem sel_later (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {b : Fin 10} {g j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hsel : consumerSel L c b g = true)
    (he : X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    {pcr : Nat} {src : Acc} {bs : List (Option Byte)}
    (hrd : X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩) {h ki pci cta : Nat} {s : Clc.Spec}
    {tg : List Nat} (hei : X.get (h, ki) = some ⟨pci, .clcIssue s tg⟩) (hct : cta ∈ tg)
    (hcc : cta / 2 = c)
    (hgt : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) <
      issuesBefore L X c h ki)
    {l : Loc} (hls : l.space = .shared) (hlc : l.cta = g / L.block) :
    ProxyBefore L X (g, j + 1) (h, ki) l := by
  have hblock := hpre.block
  have hg := V5.Frame.lt_of_get hX he
  have hsel1 := hsel
  simp only [consumerSel, decide_eq_true_eq] at hsel1
  have hctab := ctaOf_lt b
  obtain ⟨a, ea, hea, ⟨tx, n, rel, scc, hka⟩, harr, hms⟩ :=
    ack_sync hpre hX ht hsel he trivial (wait_role hX ht hg he rfl) hei hct hcc hgt
  have hka' : ea.kind = .arrive (Bar.loc L (2 * c) ⟨.clc, 0, false⟩) tx n rel scc := by
    rw [hka]; rfl
  obtain ⟨r', hσr, -⟩ := arrive_role hX ht hg hea hka' Nat.one_pos
  obtain ⟨jf, f, hjf, hfe, hfk, hfc⟩ := ht.ack_fenced hg hea hσr
    (show ea.kind = .arrive (Bar.loc L (2 * (g / L.block / 2)) ⟨.clc, 0, false⟩) tx n rel scc by
      rw [hka']
      have : 2 * (g / L.block / 2) = 2 * c := by omega
      rw [this])
  have hab := ht.arrival_budget (b := ⟨.clc, 0, false⟩) (cta := 2 * c) hg hea hσr hka'
    Nat.one_pos
  simp only [Bar.gate, Bar.gateSlack] at hab
  change arrivals ((slot L c).empty 0) ((X.tr g).take a) + 1 ≤ _ at hab
  rw [harr] at hab
  have hjf1 : j + 1 < jf := by
    rcases Nat.lt_or_ge (j + 1) jf with h1 | h1
    · exact h1
    · exfalso
      rcases Nat.lt_or_eq_of_le h1 with h2 | h2
      · have := okPolls_mono (X := X) (g := g) (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
          (show jf ≤ j by omega)
        omega
      · subst h2
        rw [hrd] at hfe
        cases hfe
        cases hfk
  obtain ⟨hp, -, -, -⟩ := issue_facts (c := c) hpre hX ht hei hct hcc
  have hhc : h / L.block = 2 * c := by rw [hp]; exact producer_cta hpre c
  refine ⟨(g, jf), some (.shared .cta), none, ⟨f.pc, ?_⟩, hg, ⟨hls, hlc⟩,
    ⟨hg, V5.Frame.lt_of_get hX hei, ?_⟩, ?_, ?_⟩
  · rw [hfe]
    cases f
    simp only at hfk
    rw [hfk]
  · simp only [clusterOfCta_eq hpre]
    omega
  · exact .single (.inl (po_of_not_access rfl hjf1 (len_of_get hfe)
      (Execution.get_not_access hfe hfk (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))))
  · exact (Relation.TransGen.single (.inl (po_of_not_access rfl hjf (len_of_get hea)
      (Execution.get_not_access hea hka' (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))))).tail
      (.inr (.inr (.inl hms)))

/-- The leader's request numbered after a consumer's poll comes after the consumer's read reached
a proxy fence: the fence before its group's arrival of that ordinal. -/
theorem cons_later (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g j : Nat} (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    {pcr : Nat} {src : Acc} {bs : List (Option Byte)}
    (hrd : X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩) {h ki pci : Nat} {s : Clc.Spec}
    {tg : List Nat} (hei : X.get (h, ki) = some ⟨pci, .clcIssue s tg⟩) (hct : g / L.block ∈ tg)
    (hgt : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) <
      issuesBefore L X (g / L.block / 2) h ki)
    {l : Loc} (hls : l.space = .shared) (hlc : l.cta = g / L.block) :
    ProxyBefore L X (g, j + 1) (h, ki) l := by
  have hblock := hpre.block
  have hq2 : Consumer.tidOf L g / 32 / 4 < 2 := by
    show g % L.block / 32 / 4 < 2
    omega
  obtain ⟨in_, pcn, hIBn, hcountn, hbn⟩ := grp_group hpre hX ht hg hw hei hct rfl hgt
    (OutputRing.ResponsesAgreeBelow.of_all
      (allResponsesAgree hpre hX ht (responseWriters hpre hX ht)) _)
  obtain ⟨cn, hσn, hsiten⟩ := group_arrival_site hX ht hq2 hIBn hg
  have hcl := ht.cons_clc hg hIBn hσn
  have hclc1 : cn.clcHold = 1 := by simp [Consumer.D.clcHold, hsiten]
  rw [hclc1, hcountn] at hcl
  obtain ⟨jf, fe, hjfl, hfe, hfk, hokf⟩ := ht.cons_clc_fence hg hIBn hσn hsiten
  have hjf1 : j + 1 < jf := by
    rcases Nat.lt_or_ge (j + 1) jf with h1 | h1
    · exact h1
    · exfalso
      rcases Nat.lt_or_eq_of_le h1 with h2 | h2
      · have hmono := okPolls_mono (X := X) (g := g)
          (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (show jf ≤ j by omega)
        omega
      · subst h2
        rw [hrd] at hfe
        cases hfe
        cases hfk
  obtain ⟨hp, -, -, -⟩ := issue_facts hpre hX ht hei hct rfl
  have hhc : h / L.block = 2 * (g / L.block / 2) := by rw [hp]; exact producer_cta hpre _
  refine ⟨(g, jf), some (.shared .cta), none, ⟨fe.pc, ?_⟩, hg, ⟨hls, hlc⟩,
    ⟨hg, V5.Frame.lt_of_get hX hei, ?_⟩,
    .single (.inl (po_of_not_access rfl hjf1 (len_of_get hfe)
      (Execution.get_not_access hfe hfk (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)))), hbn jf hjfl⟩
  · rw [hfe]
    cases fe
    simp only at hfk
    rw [hfk]
  · simp only [clusterOfCta_eq hpre]
    omega

/-- The selector of a reader that is not a consumer: its role's warp in its CTA. -/
theorem reader_sel (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g j pc p : Nat}
    {acq : Bool} {sc : MbarScope}
    (hg : g < L.threads)
    (he : X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    (hw : 8 ≤ g % L.block / 32) : ∃ b, consumerSel L (g / L.block / 2) b g = true := by
  obtain ⟨ro, hσ, hwr⟩ := wait_role hX ht hg he rfl
  rcases ro with l | mm | sd | cc
  · have hwl : g % L.block / 32 = 11 := hwr
    exact ⟨_, consumerSel_of L (loadB ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩)
      (by
        rw [(loadB_facts _).1]
        show g / L.block = 2 * (g / L.block / 2) + g / L.block % 2
        omega) (by rw [(loadB_facts _).2.1]; exact hwl)
      (by rw [(loadB_facts _).2.2]; simp)⟩
  · have hwm : mm.w = g % L.block / 32 ∧ (g % L.block / 32 = 8 ∨ g % L.block / 32 = 9) := hwr
    rcases Nat.mod_two_eq_zero_or_one (g / L.block) with h0 | h1
    · exact ⟨_, consumerSel_of L (mmaB ⟨g % L.block / 32 - 8, by have := hwm.2; omega⟩)
        (by rw [(mmaB_facts _).1]; omega)
        (by
          rw [(mmaB_facts _).2.1]
          show g % L.block / 32 = 8 + (g % L.block / 32 - 8)
          have := hwm.2
          omega)
        (by rw [(mmaB_facts _).2.2]; simp)⟩
    · exact absurd rfl (ht.mma_odd_quiet hg he hσ ⟨mm, rfl⟩ h1 p true acq sc)
  · have hws : g % L.block / 32 = 10 := hwr
    exact ⟨_, consumerSel_of L (schedB ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩)
      (by
        rw [(schedB_facts _).1]
        show g / L.block = 2 * (g / L.block / 2) + g / L.block % 2
        omega) (by rw [(schedB_facts _).2.1]; exact hws)
      (by rw [(schedB_facts _).2.2]; simp)⟩
  · have : g % L.block / 32 < 8 := hwr
    omega

/-- **A read and a request writing its buffer are ordered**: the poll numbered `n` observes request
`n ≤ p` before the read; request `n > p` follows the read's proxy fence. -/
theorem read_write_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {g j pc p : Nat} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    {pcr : Nat} {src : Acc} {bs : List (Option Byte)}
    (hrd : X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩) {i : EvId} {s : Clc.Spec} {tg : List Nat}
    (hi : X.ClcIssue i s tg) (hct : g / L.block ∈ tg) {l : Loc}
    (hcov : AsyncCovers X i (.write (.cta (g / L.block))) l) (hls : l.space = .shared)
    (hlc : l.cta = g / L.block) :
    modelCausality L X l (.async i (.write (.cta (g / L.block)))) (.thread (g, j + 1)) ∨
      modelCausality L X l (.thread (g, j + 1)) (.async i (.write (.cta (g / L.block)))) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨h, ki⟩ := i
  obtain ⟨pci, hei⟩ := hi
  obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := g / L.block / 2) hpre hX ht hei hct rfl
  -- the request a poll observes, by its number
  have obs : ∀ {w pcw pw acqw scw}, X.get (g, w) =
    some ⟨pcw, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pw
      true acqw scw⟩ → okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take w) =
        issuesBefore L X (g / L.block / 2) h ki → ClcObserved L X (h, ki) (g / L.block) (g, w) := by
    intro w pcw pw acqw scw hew hcw
    obtain ⟨⟨h0, k0⟩, s0, tg0, r0, ⟨pc0, he0⟩, -, -, hcnt0, hobs0, -⟩ :=
      hv (g / L.block / 2) g w pcw pw acqw scw rfl hew
    have hct0 := clcObs_mem hobs0 ⟨pc0, he0⟩
    obtain ⟨hp0, hmb0, -, -⟩ := issue_facts (c := g / L.block / 2) hpre hX ht he0 hct0 rfl
    have hh : h0 = h := hp0.trans hp.symm
    subst hh
    have hk := issues_inj (c := g / L.block / 2) he0 hei (by simp [clcIssuesTo, hmb0])
      (by simp [clcIssuesTo, hmb])
      (hcnt0.trans hcw)
    subst hk
    exact hobs0
  rcases Nat.lt_or_ge (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j))
      (issuesBefore L X (g / L.block / 2) h ki) with hgt | hle
  · -- a later request
    right
    refine ⟨hcov, ?_⟩
    by_cases hw : g % L.block / 32 < 8
    · exact .inl (cons_later hpre hX ht hg hw hrd hei hct hgt hls hlc)
    · obtain ⟨b, hsel⟩ := reader_sel hX ht hg he (by omega)
      exact .inl (sel_later hpre hX ht hsel he hrd hei hct rfl hgt hls hlc)
  · left
    obtain ⟨w, pcw, pw, acqw, scw, hwj, hew, hcw⟩ : ∃ w pcw pw acqw scw, w ≤ j ∧
        X.get (g, w) =
          some ⟨pcw, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pw true acqw scw⟩ ∧
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take w) =
          issuesBefore L X (g / L.block / 2) h ki := by
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨w, pcw, pw, acqw, scw, hw, hew, hcw⟩ := nth_poll (X := X) (g := g) (j := j)
          (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) hlt
        exact ⟨w, pcw, pw, acqw, scw, hw.le, hew, hcw⟩
      · exact ⟨j, pc, p, acq, sc, le_rfl, he, heq.symm⟩
    refine ⟨hcov, (g, w), .inr ⟨_, (obs hew hcw).2.2.choose_spec,
      clcObs_scopes hX ht (obs hew hcw)⟩,
      .inl (.single (.inl (po_of_source_not_access rfl (by omega) (len_of_get hrd)
      (by simp [hew, Event.acc]))))⟩

/-- **Two requests writing a buffer are ordered**: the earlier is observed in the buffer's CTA by
its loader, whose acknowledgement of it precedes the later. -/
theorem write_write_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {C h ki ki' pci pci' : Nat} {s s' : Clc.Spec}
    {tg tg' : List Nat} (hei : X.get (h, ki) = some ⟨pci, .clcIssue s tg⟩)
    (hei' : X.get (h, ki') = some ⟨pci', .clcIssue s' tg'⟩) (hct : C ∈ tg) (hct' : C ∈ tg')
    (hlt : issuesBefore L X (C / 2) h ki < issuesBefore L X (C / 2) h ki') {l : Loc}
    (hcov : AsyncCovers X (h, ki) (.write (.cta C)) l)
    (hcov' : AsyncCovers X (h, ki') (.write (.cta C)) l) :
    modelCausality L X l (.async (h, ki) (.write (.cta C)))
        (.async (h, ki') (.write (.cta C))) := by
  have hblock := hpre.block
  set c := C / 2 with hc
  obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := c) hpre hX ht hei hct rfl
  -- the loader of `C` acknowledged response `n` before request `n'`
  obtain ⟨g, a, ea, hsel, hea, ⟨tx, n, rel, scc, hka⟩, harr, hms⟩ :=
    ack_sync_sel (b := loadB ⟨C % 2, Nat.mod_lt _ (by norm_num)⟩) hpre hX ht hei' hct' rfl hlt
  have hsel1 := hsel
  simp only [consumerSel, decide_eq_true_eq, (loadB_facts _).1] at hsel1
  have hgC : g / L.block = C := by omega
  have hg := V5.Frame.lt_of_get hX hea
  have hka' : ea.kind = .arrive (Bar.loc L (2 * c) ⟨.clc, 0, false⟩) tx n rel scc := by
    rw [hka]; rfl
  obtain ⟨da, hσa⟩ := V5.Frame.event_state ht.sound hX ht.tracked hea
    (by rintro pc f rfl; cases hka)
  have hab := ht.arrival_budget (b := ⟨.clc, 0, false⟩) (cta := 2 * c) hg hea hσa hka'
    Nat.one_pos
  simp only [Bar.gate, Bar.gateSlack] at hab
  change arrivals ((slot L c).empty 0) ((X.tr g).take a) + 1 ≤ _ at hab
  rw [harr, hgC] at hab
  obtain ⟨w, pcw, pw, acqw, scw, hwa, hew, hcw⟩ := nth_poll (X := X) (g := g) (j := a)
    (m := Bar.loc L C ⟨.clc, 0, true⟩) (o := issuesBefore L X c h ki) (by omega)
  rw [← hgC] at hew hcw
  obtain ⟨⟨h0, k0⟩, s0, tg0, r0, ⟨pc0, he0⟩, -, -, hcnt0, hobs0, -⟩ :=
    hv c g w pcw pw acqw scw (by omega) hew
  have hct0 := clcObs_mem hobs0 ⟨pc0, he0⟩
  obtain ⟨hp0, hmb0, -, -⟩ := issue_facts (c := c) hpre hX ht he0 hct0 (by omega)
  have hh : h0 = h := hp0.trans hp.symm
  subst hh
  have hk := issues_inj (c := c) he0 hei (by simp [clcIssuesTo, hmb0]) (by simp [clcIssuesTo, hmb])
    (hcnt0.trans hcw)
  subst hk
  rw [hgC] at hobs0
  exact ⟨.inl ⟨V5.Frame.lt_of_get hX hei, V5.Frame.lt_of_get hX hei, rfl⟩,
    .direct ⟨hcov, hcov', .inl ⟨(g, w), .inr ⟨_, hobs0.2.2.choose_spec, clcObs_scopes hX ht hobs0⟩,
    (Relation.TransGen.single (.inl (po_of_not_access rfl hwa (len_of_get hea)
      (Execution.get_not_access hea hka (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h))))).tail
      (.inr (.inr (.inl hms)))⟩⟩⟩

/-- The accessors of a response buffer byte: a thread's read right after its successful response
poll, or a request's write targeting the byte's CTA. -/
theorem response_access (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {ref : Ref} {a : Acc} {w : Bool} {l : Loc} (h : X.Intent ref a w)
    (hc : a.Covers l) (hl : IsResponse L l) :
    (∃ g j pc p acq sc pcr bs, ref = .thread (g, j + 1) ∧ w = false ∧ l.cta = g / L.block ∧
      X.get (g, j) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩) ∨
    (∃ h ki pci s tg, ref = .async (h, ki) (.write (.cta l.cta)) ∧
      X.get (h, ki) = some ⟨pci, .clcIssue s tg⟩ ∧ l.cta ∈ tg) := by
  rcases regions hpre hX ht h hc hl.1 with ⟨⟨-, h1, -⟩, -⟩ | ⟨⟨-, h1, -⟩, -⟩ |
      ⟨-, ⟨⟨g, k⟩, rfl, rfl⟩ | ⟨⟨h', ki⟩, s, tg, rfl, ⟨pci, hei⟩, hm⟩⟩ | ⟨⟨-, -, h2⟩, -⟩
  · exfalso; obtain ⟨-, -, h2⟩ := hl; omega
  · exfalso; obtain ⟨-, -, h2⟩ := hl; omega
  · left
    rcases h with ⟨bs, ⟨pc, hget⟩, -⟩ | ⟨bs, -, h'⟩ | ⟨old, new, pc, hget⟩
    rotate_right
    · exact (Safety.no_rmw hX ht hget).elim
    · have hg := V5.Frame.lt_of_get hX hget
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
      obtain ⟨-, hct, hlo, hhi⟩ := hc
      rcases ht.read_poll hg hget hσ rfl with hb | ⟨hk, pcw, pw, acqw, scw, hew⟩
      · obtain ⟨-, h1, -⟩ := hl
        rcases (ht.access_region hg hget hσ).1 a bs rfl with ⟨hl', hs'⟩ | ⟨hl', hs'⟩
        · rw [hl'] at hb
          simp at hb
        · rw [hb, hs'] at hhi
          simp only at hhi
          omega
      · have hcta : l.cta = g / L.block := by
          rcases (ht.access_region hg hget hσ).1 a bs rfl with ⟨hl', -⟩ | ⟨hl', -⟩ <;>
            rw [hct, hl']
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact ⟨g, j, pcw, pw, acqw, scw, pc, bs, rfl, rfl, hcta, hew, hget⟩
    · cases h'
  · exact .inr ⟨h', ki, pci, s, tg, rfl, hei, hm⟩
  · exfalso; obtain ⟨-, h1, -⟩ := hl; omega

/-- **The CLC response buffer is ordered.** -/
theorem responseOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ResponseOrdered L X := by
  have hv := readerValues hpre hX ht (responseWriters hpre hX ht)
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have hcovW : ∀ {i : EvId} {c : Acc} {w : Bool} {C : Nat},
      X.Intent (.async i (.write (.cta C))) c w → c.Covers l →
        AsyncCovers X i (.write (.cta C)) l :=
    fun h hc => ⟨_, _, h, hc⟩
  rcases response_access hpre hX ht he ha hl with
      ⟨g, j, pc, p, acq, sc, pcr, bs, rfl, rfl, hlc, hpoll, hrd⟩ |
      ⟨h, ki, pci, s, tg, rfl, hei, hct⟩ <;>
    rcases response_access hpre hX ht hf hb hl with
      ⟨g', j', pc', p', acq', sc', pcr', bs', rfl, rfl, hlc', hpoll', hrd'⟩ |
      ⟨h', ki', pci', s', tg', rfl, hei', hct'⟩
  · rcases hw with h | h <;> cases h
  · rw [hlc] at hct' hf ⊢
    exact (read_write_ordered hpre hX ht hv hpoll hrd ⟨pci', hei'⟩ hct' (hcovW hf hb) hl.1
      hlc).symm
  · rw [hlc'] at hct he ⊢
    exact read_write_ordered hpre hX ht hv hpoll' hrd' ⟨pci, hei⟩ hct (hcovW he ha) hl.1 hlc'
  · obtain ⟨hp, hmb, -, -⟩ := issue_facts (c := l.cta / 2) hpre hX ht hei hct rfl
    obtain ⟨hp', hmb', -, -⟩ := issue_facts (c := l.cta / 2) hpre hX ht hei' hct' rfl
    have hh : h' = h := hp'.trans hp.symm
    subst hh
    rcases Nat.lt_trichotomy (issuesBefore L X (l.cta / 2) h' ki)
        (issuesBefore L X (l.cta / 2) h' ki') with hlt | heq | hgt
    · exact .inl (write_write_ordered hpre hX ht hv hei hei' hct hct' hlt (hcovW he ha)
        (hcovW hf hb))
    · exfalso
      apply hne
      rw [issues_inj (c := l.cta / 2) hei hei' (by simp [clcIssuesTo, hmb])
        (by simp [clcIssuesTo, hmb']) heq]
    · exact .inr (write_write_ordered hpre hX ht hv hei' hei hct' hct hgt (hcovW hf hb)
        (hcovW he ha))

end Region

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The shared window of a launched CTA

An access covering a shared byte is in the window of a launched CTA (`access_cta`): a thread's
access is in its own CTA's window, a tensor load writes and a tensor store reads its issuer's CTA,
an MMA reads one of the CTA pair of its leader CTA, a cancellation response is written to a target
of its request. With the regions of the window (`regions`), every shared access is in one of them
(`sharedWindow`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

namespace Region

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A launched thread's CTA is launched. -/
theorem cta_lt (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) : g / L.block < L.grid :=
  (Nat.div_lt_iff_lt_mul (by rw [hpre.block]; decide)).mpr hg

/-- **A shared byte an access covers is in a launched CTA.** -/
theorem access_cta (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {ref : Ref} {a : Acc} {w : Bool} {l : Loc} (h : X.Intent ref a w)
    (hc : a.Covers l) (hs : l.space = .shared) : l.cta < L.grid := by
  have hgrid := hpre.grid
  obtain ⟨hsp, hct, hlo, hhi⟩ := hc
  rcases Execution.shared_intent h ⟨hsp, hct, hlo, hhi⟩ hs with
    ⟨⟨g, k⟩, rfl, hacc⟩ | ⟨i, isB, idx, rfl⟩ | ⟨⟨gi, ki⟩, x, y, kk, rfl⟩ | ⟨i, x, y, kk, rfl⟩ |
    ⟨⟨gi, ki⟩, c, s, tg, rfl, hi, hm, rfl⟩ | ⟨i, q, sc, rfl, hcopy⟩ | ⟨i, rfl, hpf⟩
  · rcases hacc with ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨old, new, pc, hget⟩
    · have hg := V5.Frame.lt_of_get hX hget
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
      rcases (ht.access_region hg hget hσ).1 a bs rfl with ⟨hl, -⟩ | ⟨hl, -⟩ <;>
        rw [hct, hl] <;> exact cta_lt hpre hg
    · have hg := V5.Frame.lt_of_get hX hget
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
      rcases (ht.access_region hg hget hσ).2.1 a bs rfl with ⟨c, rfl⟩ | ⟨hl, -⟩
      · obtain ⟨-, hst, -⟩ := ht.cons_out hg hget hσ
        obtain ⟨s0, i0, el0, -, hl, -⟩ := hst a bs rfl
        rw [hct, hl]
        exact cta_lt hpre hg
      · rw [hct, hl]
        exact cta_lt hpre hg
    · exact (Safety.no_rmw hX ht hget).elim
  · obtain ⟨dst, sp, acc, mask, s0, jj, b0, hi, -, h2, -, hidx, hl, -⟩ :=
      InputRing.read_at hpre ht hX ⟨a, w, h, ⟨hsp, hct, hlo, hhi⟩⟩
    obtain ⟨pc, hget⟩ := hi
    have hg := cta_lt hpre (V5.Frame.lt_of_get hX hget)
    rw [hl]
    simp only [InputRing.stageByte]
    have : idx / 32 / 128 < 2 := by omega
    omega
  · obtain ⟨-, sp, addr, ⟨pc, hget⟩, -, -⟩ := id h
    have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨c, rfl⟩ := (ht.access_region hg hget hσ).2.2 addr sp rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hl, -⟩ :=
      OutputRing.tma_info hX ht hσ h ⟨hsp, hct, hlo, hhi⟩
    rw [hl]
    exact cta_lt hpre hg
  · obtain ⟨pc, a0, sp, s0, j0, hget, -, -, -, -, hl, -⟩ :=
      InputRing.write_at ht hX ⟨a, w, h, ⟨hsp, hct, hlo, hhi⟩⟩
    rw [hl]
    exact cta_lt hpre (V5.Frame.lt_of_get hX hget)
  · rw [hct]
    exact ((hX.clc.2.2.2.1 _ s tg hi).2.2 c).mp hm |>.2.2.2.2.2.2.1
  · exact (Safety.no_copy hX ht hcopy).elim
  · exact (Safety.no_bulkPrefetch hX ht hpf).elim

/-- **The shared window.** Every access of a shared byte is in a launched CTA's window, in one of
its regions. -/
theorem sharedWindow (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : SharedWindow L X := by
  intro ref a w l h hc hs
  refine ⟨access_cta hpre hX ht h hc hs, ?_⟩
  rcases regions hpre hX ht h hc hs with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))
  · exact .inr (.inl h')
  · exact .inl h'

end Region

end

end PTX.Kernels.Fp16Gemm8192.Proof
end
