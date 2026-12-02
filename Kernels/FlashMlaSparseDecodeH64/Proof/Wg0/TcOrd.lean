-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static

section

public section

/-! # Warpgroup 0's barrier ordinals: every step

A site that is not a barrier site fires no barrier event (`evK_noBar`); a barrier site fires one
event on barrier 9, 10, 11 or 12 (`evK_bar`, `barW_cases`), so the ledger's barrier count grows by
one exactly at the barrier sites (`bump_noBar`, `bump_bar`). The successor's ordinal is the state's
plus one at a barrier site (`succ_barOrd`, by the sites; at the block's end `arrS_barOrd`, from the
block's words), so the barrier facts are kept (`bar_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The warp pair's barrier is barrier 10 or 11. -/
theorem barW_cases (w : BitVec 64) : (barW w).toNat = 10 ∨ (barW w).toNat = 11 := by
  have h : andi w 1 = andi (BitVec.ofNat 64 (w.toNat % 2)) 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [andi, r32, truncBits, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with h2 | h2 <;>
    simp only [barW, h, h2] <;> decide

/-- The block number of the first block. -/
theorem i32_one_toNat : (i32 1).toNat = 1 := by decide

/-- **A site other than the barrier sites fires no barrier event.** -/
theorem evK_noBar {d : D} {e : Event} (hs : d.site.isBar = false) (hu : ∀ f, e.kind ≠ .ub f)
    (hev : EvK P L g w d e) : Execution.isBar e = false := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hu
  cases s <;> simp only [Site.isBar, Bool.true_eq_false] at hs <;>
    simp only [EvK, GWrAt, RdAt, WrAt, GenWrAt, NcEv, TcLdEv, TcStEv, ArrEv, PollEv] at hev <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp_all [Execution.isBar]

/-- A step on a non-barrier event keeps the barrier counts. -/
theorem bump_noBar {n : Cnt → Nat} {e : Event} (hb : Execution.isBar e = false) (id : Nat) :
    V5.SiteMachine.bump cls n e (.bar id) = n (.bar id) := by
  obtain ⟨pc, k⟩ := e
  simp only [V5.SiteMachine.bump, cls]
  cases k with
  | wait m q ok a sc => cases ok <;> simp_all [kindOf]
  | tc k => cases k <;> simp_all [kindOf]
  | _ => simp_all [kindOf, Execution.isBar]

/-- A step on a barrier event of id `i` counts one on `i`. -/
theorem bump_barId {n : Cnt → Nat} {e : Event} (hpc : inRole e = true) {i : Nat}
    {c : Option Nat} {md : BarMode} (hk : e.kind = .bar i c md) (id : Nat) :
    V5.SiteMachine.bump cls n e (.bar id) = n (.bar id) + if id = i then 1 else 0 := by
  simp [V5.SiteMachine.bump, cls, kindOf, hk, hpc, eq_comm]

/-- **The barrier facts after a barrier event** of a barrier site. -/
theorem bump_bar {d : D} {n : Cnt → Nat} {e : Event} (hpc : inRole e = true)
    (hu : ∀ f, e.kind ≠ .ub f) (hev : EvK P L g w d e) (hb : Execution.isBar e = true)
    (hz : ∀ id, id ≠ 9 → id ≠ 10 → id ≠ 11 → id ≠ 12 → n (.bar id) = 0) :
    (∀ id, id ≠ 9 → id ≠ 10 → id ≠ 11 → id ≠ 12 → V5.SiteMachine.bump cls n e (.bar id) = 0) ∧
      barTot (V5.SiteMachine.bump cls n e) = barTot n + 1 := by
  have hW := barW_cases w
  rcases evK_bar hu hev hb with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩ <;>
    refine ⟨fun id h9 h10 h11 h12 => ?_, ?_⟩ <;>
    simp only [barTot, bump_barId hpc hk] <;> (try rw [hz id h9 h10 h11 h12]) <;>
    split_ifs <;> omega

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The successor's ordinal** is the state's, plus one after a barrier site (every site but the
block's end). -/
theorem succ_barOrd {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (hs : d.site ≠ .arrS) (hn : succ P L g w d e = some (some d')) :
    barOrd d' = barOrd d + if d.site.isBar then 1 else 0 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  revert hs
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  case arrS => exact fun h => absurd rfl h
  all_goals
    intro _
    simp only [succ, dataRd, tcLoad, ncWord, poll, elemNext, afterSmr, afterSink, hb,
      Bool.false_eq_true, ↓reduceIte, afterA, finish, afterOst, nextChunk, afterObar, afterEld,
      loopEntry, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ, Fin.zero_eta, Fin.mk_one] at hn
    repeat' split at hn
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at hn) <;> subst hn <;>
      simp_all [barOrd, Site.reg, Site.bidx, Site.isBar, rounds, i32_one_toNat]

/-- **The ordinal at the block's end**: block `r`'s three barriers are passed, so the next
block's barrier 9 or the epilogue's first is the `3 (r + 1)`-th. -/
theorem arrS_barOrd {d d' : D} {n : Cnt → Nat} {e : Event} (hs : d.site = .arrS)
    (hJ : RefCore L g d n) (hn : succ P L g w d e = some (some d')) :
    barOrd d' = barOrd d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hs
  subst hs
  simp only [RefCore, Site.reg, Site.idx, Control.D.words, RefAt] at hJ
  obtain ⟨r, hl, -⟩ := hJ
  obtain ⟨-, hR, hrR, hbi, hcnt, -⟩ := hl
  dsimp only at hR hrR hbi hcnt
  subst hbi hcnt
  obtain ⟨he, hc, hn1⟩ := cnt_next hrR hR
  have hr1 : (W (r + 1)).toNat = r + 1 := toNat_W (by omega)
  simp only [succ] at hn
  by_cases hlast : r + 1 = rounds l0 l1
  · simp only [advance, he, decide_eq_true hlast, ↓reduceIte, hc, hn1] at hn
    simp only [hlast, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hn
    obtain rfl := some_some_eq hn
    simp only [barOrd, Site.reg, Site.bidx, hr1, ← hlast]
    omega
  · simp only [advance, he, hlast, decide_false, Bool.false_eq_true, ↓reduceIte, hc, hn1, ne_eq,
      not_false_eq_true, decide_true, bi_next (by omega : r < 2 ^ 26)] at hn
    obtain rfl := some_some_eq hn
    have hr2 : (W (r + 1 + 1)).toNat = r + 1 + 1 := toNat_W (by omega)
    simp only [barOrd, Site.reg, Site.bidx, hr1, hr2]
    omega

set_option linter.unusedTactic false in
/-- **Every step keeps the barrier facts.** -/
theorem bar_step {d d' : D} {n : Cnt → Nat} {e : Event}
    (hb : scmp .ge .s (r2W L g) (pw P.b) = false) (hpc : inRole e = true)
    (hu : ∀ f, e.kind ≠ .ub f) (hJ : RefCore L g d n) (hB : BarOk d n) (hev : EvK P L g w d e)
    (hn : succ P L g w d e = some (some d')) : BarOk d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hz, ht⟩ := hB
  have ho : barOrd d' = barOrd d + if d.site.isBar then 1 else 0 := by
    by_cases hs : d.site = .arrS
    · rw [arrS_barOrd hs hJ hn, show d.site.isBar = false by rw [hs]; rfl]
      rfl
    · exact succ_barOrd hb hs hn
  cases hsb : d.site.isBar
  · have hnb := evK_noBar hsb hu hev
    simp only [hsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ho
    refine ⟨fun id h9 h10 h11 h12 => ?_, ?_⟩
    · rw [bump_noBar hnb]
      exact hz id h9 h10 h11 h12
    · simp only [barTot, bump_noBar hnb]
      rw [ho, ← ht]
      rfl
  · have hbe : Execution.isBar e = true := by
      cases hx : Execution.isBar e
      · obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
        obtain ⟨pc, k⟩ := e
        simp only at hsb hx hu
        cases s <;> simp only [Site.isBar, Bool.false_eq_true] at hsb <;>
          simp only [EvK] at hev <;> (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
          simp_all [Execution.isBar]
      · rfl
    obtain ⟨h1, h2⟩ := bump_bar hpc hu hev hbe hz
    simp only [hsb, ↓reduceIte] at ho
    exact ⟨h1, by rw [h2, ho, ht]⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's two length loads read the row's lengths

-- domain: consistent

At a length load (`lenA`, pc 168; `lenB`, pc 181) the launch facts (`LaunchOk`) say the pointer
is set, so the event the state fires is the `.nc` read of the row's four bytes (`len_read`), and
in a consistent execution the read returns the row's length word (`rebuild_topk`,
`rebuild_extra`): `LenOk`, proved by `lenOk`. With it the machine never stops (`succ_live`): the
length loads continue with the launch's words (`succ_lenA`, `succ_lenB`), and no other site
stops; every step keeps the launch facts (`launch_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- **The length reads of a step**: a `.nc` read at a length load returns the launch's word. -/
@[expose]
def LenOk (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  ∀ a bs, e.kind = .nc a bs →
    (d.site = .lenA → rebuild 3 bs = .ok (b32 (P.topkLen (ctaidY L g)))) ∧
      (d.site = .lenB → rebuild 3 bs = .ok (b32 (P.extraTopkLen (ctaidY L g))))

section
variable {X : Execution} {i : EvId} {d : D} {e : Event}
  (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hget : X.get i = some e)
include hp hX hget

/-- **A length load reads the launch's word**, from the state's launch facts and the site the
event fires from. -/
theorem lenOk (hl : LaunchOk P L g d)
    (hsite : (∀ f, e.kind ≠ .ub f) → ∃ t ins o, (Control.sites P L g w).AtD d t ∧
      (Control.sites P L g w).inv d ∧ kernel.code[(Control.sites P L g w).pc d]? = some ins ∧
      Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    LenOk P L g d e := by
  intro a bs hk
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := hsite fun f h => by rw [hk] at h; cases h
  have hrow := (ctaid_lt hp g).2
  obtain ⟨hlA, hlB, -, -⟩ := hl
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨x, hx⟩ := len_ptr (hlA hs)
    obtain ⟨bs', hk', hpcE⟩ := topk_read hp hx hs hat hinv hc hf
    obtain rfl : bs' = bs := by rw [hk] at hk'; cases hk'; rfl
    exact rebuild_topk hp hX hrow hx hget ⟨hk', hpcE⟩
  · obtain ⟨x, hx⟩ := len_ptr (hlB hs)
    obtain ⟨bs', hk', hpcE⟩ := extra_read hp hx hs hat hinv hc hf
    obtain rfl : bs' = bs := by rw [hk] at hk'; cases hk'; rfl
    exact rebuild_extra hp hX hrow hx hget ⟨hk', hpcE⟩

end

/-- A length load's read of the launch's word continues with that word. -/
theorem ncWord_launch {f : BitVec 64 → D} {e : Event} {n : Nat}
    (h : ∀ a bs, e.kind = .nc a bs → rebuild 3 bs = .ok (b32 n)) :
    ncWord e f ≠ some none := by
  unfold ncWord
  split
  · rename_i a bs hk
    rw [h a bs hk]
    simp [b32]
  · simp

set_option linter.unusedSimpArgs false in
/-- **The machine does not stop** at a step whose length reads are the launch's. -/
theorem succ_live {d : D} {e : Event} (hok : LenOk P L g d e) : succ P L g w d e ≠ some none := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s with
  | lenA => exact ncWord_launch fun a bs hk => (hok a bs hk).1 rfl
  | lenB => exact ncWord_launch fun a bs hk => (hok a bs hk).2 rfl
  | _ =>
    intro h
    simp only [succ, dataRd, tcLoad, poll] at h
    repeat' split at h
    all_goals simp_all

/-- A length load the machine follows read a 32-bit word. -/
theorem ncWord_some {f : BitVec 64 → D} {e : Event} {d' : D} (h : ncWord e f = some (some d')) :
    ∃ a bs x, e.kind = .nc a bs ∧ rebuild 3 bs = .ok (.bits 32 x) ∧ d' = f x := by
  unfold ncWord at h
  split at h
  · rename_i a bs hk
    split at h
    · rename_i x hr
      exact ⟨a, bs, x, hk, hr, (Option.some.inj (Option.some.inj h)).symm⟩
    all_goals simp at h
  · simp at h

/-- **Every step keeps the launch facts**: the length loads set the launch's words. -/
theorem launch_step (hp : Pre P L m) {d d' : D} {e : Event} (hL : LaunchOk P L g d)
    (hok : LenOk P L g d e) (hn : succ P L g w d e = some (some d')) : LaunchOk P L g d' := by
  have hb := batch_in hp g
  by_cases hsA : d.site = .lenA
  · simp only [succ, hsA] at hn
    obtain ⟨a, bs, x, hk, hr, rfl⟩ := ncWord_some hn
    rw [(hok a bs hk).1 hsA] at hr
    obtain rfl : W (P.topkLen (ctaidY L g)) = x := by simpa [b32] using hr
    obtain ⟨hA, -, -, -⟩ := hL
    unfold afterA
    split <;> simp_all [LaunchOk, Site.lens, lenWA, lenWB, rowOf_cta]
  by_cases hsB : d.site = .lenB
  · simp only [succ, hsB] at hn
    obtain ⟨a, bs, x, hk, hr, rfl⟩ := ncWord_some hn
    rw [(hok a bs hk).2 hsB] at hr
    obtain rfl : W (P.extraTopkLen (ctaidY L g)) = x := by simpa [b32] using hr
    obtain ⟨-, hB, h0, -⟩ := hL
    simp_all [LaunchOk, Site.lens, lenWA, lenWB, rowOf_cta]
  exact launch_plain hb hL hsA hsB hn

/-- **The block count of a state that has both words** is its CTA's (`blocksOf`). -/
theorem rounds_blocks {d : D} (hL : LaunchOk P L g d) (h : 2 ≤ d.site.lens) :
    rounds d.l0 d.l1 = blocksOf P L (g / L.block) := by
  obtain ⟨-, -, h0, h1⟩ := hL
  rw [h0 (by omega), h1 h]
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's barrier sites by their ordinal

At a barrier site the state's ordinal is block `r`'s barrier `bidx` (`3 r + bidx`, `r` below the
CTA's block count `blocksOf`, `bidx ≤ 2`) or the epilogue's (`3 R + bidx`) (`bar_ord`). A barrier
site is fixed by its region and `bidx` (`bar_pc`), so two lanes of one CTA at barrier sites of one
ordinal are at one pc (`bar_ord_pc`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **The ordinal of a barrier site**: block `r`'s or the epilogue's. -/
theorem bar_ord {d : D} {n : Cnt → Nat} (hs : d.site.isBar = true) (hJ : RefCore L g d n)
    (hL : LaunchOk P L g d) :
    (d.site.reg = .loop ∧ d.site.bidx ≤ 2 ∧
        ∃ r, r < blocksOf P L (g / L.block) ∧ barOrd d = 3 * r + d.site.bidx) ∨
      (d.site.reg = .epi ∧ barOrd d = 3 * blocksOf P L (g / L.block) + d.site.bidx) := by
  have hR := rounds_blocks hL
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only [RefCore, Control.D.words] at hJ hR ⊢
  cases s <;> simp only [Site.isBar, Bool.false_eq_true] at hs
  case bar0 | bar1 | bar2 =>
    simp only [Site.reg, Site.idx, RefAt] at hJ
    obtain ⟨r, ⟨-, h26, hr, hbi, -⟩, -⟩ := hJ
    dsimp only at h26 hr hbi
    subst hbi
    have hr1 := toNat_W (show r + 1 < 2 ^ 64 by omega)
    rw [hR (by decide)] at hr
    refine .inl ⟨rfl, by decide, r, hr, ?_⟩
    simp only [barOrd, Site.reg, Site.bidx, hr1]
    omega
  all_goals
    refine .inr ⟨rfl, ?_⟩
    simp only [barOrd, Site.reg, hR (by simp [Site.lens])]

/-- The sites of the barrier pcs are the barrier sites. -/
theorem isBar_of_pc {s : Site}
    (h : s.pc ∈ [256, 569, 1154, 1156, 1342, 1502, 1659, 1817] ∨ s.pc = 475 ∨ s.pc = 1835) :
    s.isBar = true := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **A barrier site is fixed by its region and its place.** -/
theorem bar_pc {s s' : Site} (hs : s.isBar = true) (hs' : s'.isBar = true) (hr : s.reg = s'.reg)
    (hb : s.bidx = s'.bidx) : s.pc = s'.pc := by
  cases s <;> simp only [Site.isBar, Bool.false_eq_true] at hs <;>
    cases s' <;> simp only [Site.isBar, Bool.false_eq_true] at hs' <;>
    simp_all [Site.reg, Site.bidx, Fin.val_inj] <;> omega

/-- **Two states of one CTA at barrier sites of one ordinal are at one pc.** -/
theorem bar_ord_pc {h : Nat} {d d' : D} {n n' : Cnt → Nat} (hc : g / L.block = h / L.block)
    (hs : d.site.isBar = true) (hJ : RefCore L g d n) (hL : LaunchOk P L g d)
    (hs' : d'.site.isBar = true) (hJ' : RefCore L h d' n') (hL' : LaunchOk P L h d')
    (ho : barOrd d = barOrd d') : d.site.pc = d'.site.pc := by
  have h1 := bar_ord hs hJ hL
  have h2 := bar_ord hs' hJ' hL'
  rw [← hc] at h2
  refine bar_pc hs hs' ?_ ?_ <;>
    rcases h1 with ⟨k1, b1, r1, hr1, o1⟩ | ⟨k1, o1⟩ <;>
    rcases h2 with ⟨k2, b2, r2, hr2, o2⟩ | ⟨k2, o2⟩ <;>
    (try rw [k1, k2]) <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's local time

The role's states in the order of its events (`place`), on the one table of `Lib/Slots.lean`:

* the set-up's sites densely at `0`–`5` (`smr`, `sink`, `lenA`, `lenB`, `bwait`, `arrL`: the
  arrival on `last_store_done` at `w0ArrL = 5`, glued `lastArr = 105`);
* block `r` (read off `bi = r + 1`) at `wg0Blk0 + stride * r + ord + el` (`Site.ord`: barrier 9 at
  `0`, the polls of `valid_coord_ready` and `qk_done` at `w0Wv`, `w0Wq`, the arrival on
  `valid_coord_free` at `w0ArrV`, the arrival on `so_ready` at `w0ArrS`; an element of a vector
  access adds its index, `elOff`);
* the epilogue after `R` blocks at `wg0EpiBlk0 + stride * R + ord + el` (the poll of `sv_done` at
  `w0Wsv`; each output chunk takes 38 places);
* barrier 12 at `endPlace` (glued `endSlot`), the deallocation and the return after it.

The glued table (`Common/Time.lean`) places the role at `roleBase = wg0Org`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {L : Launch} {g : Nat}

/-- An output chunk's first place in the epilogue. -/
@[expose]
def chunkBase (c : Fin 4) : Nat := 7 + 38 * c.val

/-- A site's place in its region: the set-up's order, its block's, the epilogue's. -/
@[expose]
def Site.ord : Site → Nat
  | .smr => 0 | .sink => 1 | .lenA => 2 | .lenB => 3 | .bwait => 4 | .arrL => w0ArrL
  | .bar0 => 0 | .wv => w0Wv | .wq => w0Wq | .tcfa => 3 | .sld _ k => 4 + k.val | .sldw => 6
  | .tcfb => 7 | .vm => 8 | .pst k => 9 + k.val | .bar1 => 17 | .pld k => 18 + 2 * k.val
  | .mst => 34 | .bar2 => 35 | .arrV => w0ArrV | .mld => 37 | .vote => 38
  | .ost k => 39 + 4 * k.val | .rsf => 55
  | .rld c => 56 + 4 * c.val | .rldw c => 57 + 4 * c.val | .rst c => 58 + 4 * c.val
  | .rstw c => 59 + 4 * c.val | .rsfb => 72 | .fpx => 73 | .arrS => w0ArrS
  | .ebar0 => 0 | .est => 1 | .ebar1 => 2 | .eld => 3 | .lse => 4 | .wsv => w0Wsv | .efa => 6
  | .old c => chunkBase c | .oldw c => chunkBase c + 1 | .ost2 c k => chunkBase c + 2 + 4 * k.val
  | .ofpx c => chunkBase c + 34 | .obar c => chunkBase c + 35 | .oel c => chunkBase c + 36
  | .otma c => chunkBase c + 37 | .commit => 159
  | .ebar | .dealloc | .exit => 0

/-- The element of a vector access read so far (`pld`: at most `1`; `ost`, `ost2`: at most
`3`); `0` elsewhere. -/
@[expose]
def elOff (d : D) : Nat :=
  match d.site with
  | .pld _ => min d.el 1
  | .ost _ | .ost2 _ _ => min d.el 3
  | _ => 0

/-- The local place of barrier 12: glued `endSlot`. -/
@[expose]
def endPlace : Nat := endSlot - wg0Org

/-- The place of a state of region `k` at site order `o`. -/
@[expose]
def regPlace (d : D) : Reg → Nat
  | .setup => d.site.ord
  | .loop => wg0Blk0 + stride * (d.bi.toNat - 1) + d.site.ord + elOff d
  | .epi => wg0EpiBlk0 + stride * rounds d.l0 d.l1 + d.site.ord + elOff d
  | .fin => endPlace

/-- **The place of a state** in the role's order. -/
@[expose]
def place (d : D) : Nat :=
  match d.site with
  | .ebar => endPlace
  | .dealloc => endPlace + 1
  | .exit => endPlace + 2
  | s => regPlace d s.reg

/-- **The local time of a state**: its place. -/
@[expose]
def time (d : D) : Nat := place d

/-- The largest place: the return. -/
@[expose]
def top : Nat := endPlace + 2

/-- The block count is below `2 ^ 26`. -/
theorem rounds_lt (l0 l1 : BitVec 64) : rounds l0 l1 < 2 ^ 26 := by
  cases h : scmpi .lt .s (r15 l0 l1) 64
  · exact (rounds_range h).2.1
  · simp [rounds, h]

theorem ord_loop_le (s : Site) (h : s.reg = .loop) : s.ord + 3 ≤ 77 := by
  cases s <;> simp only [Site.reg, reduceCtorEq] at h <;>
    simp only [Site.ord, w0Wv, w0Wq, w0ArrV, w0ArrS] <;> (try have := ‹Fin _›.isLt) <;> omega

theorem ord_epi_le (s : Site) : s.ord ≤ 159 := by
  cases s <;> simp only [Site.ord, chunkBase, w0ArrL, w0Wv, w0Wq, w0ArrV, w0ArrS, w0Wsv] <;>
    (try have := ‹Fin _›.isLt) <;> (try have := ‹Fin 4›.isLt) <;> omega

theorem elOff_le (d : D) : elOff d ≤ 3 := by
  unfold elOff; split <;> omega

/-- Off barrier 12 and after, the place is the region's. -/
theorem place_reg {d : D} (h : d.site ≠ .ebar ∧ d.site ≠ .dealloc ∧ d.site ≠ .exit) :
    place d = regPlace d d.site.reg := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold place
  split <;> simp_all

/-- **Every place is at most `top`** at a state with the reference invariant. -/
theorem place_le {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) : place d ≤ top := by
  have hR := rounds_lt d.l0 d.l1
  have he := elOff_le d
  have ho := ord_epi_le d.site
  unfold RefCore at hJ
  by_cases hx : d.site = .ebar ∨ d.site = .dealloc ∨ d.site = .exit
  · rcases hx with hx | hx | hx <;> simp [place, top, hx]
  · rw [place_reg (by tauto)]
    unfold top
    cases hk : d.site.reg <;> simp only [regPlace]
    · simp only [endPlace, endSlot, wg0Org, loopBase, stride, blockCap]
      omega
    · rw [hk] at hJ
      obtain ⟨r, ⟨-, hR', hr, hbi, -⟩, -⟩ := hJ
      simp only [Control.D.words] at hbi hr
      rw [hbi, toNat_W (by omega)]
      have := ord_loop_le d.site hk
      simp only [endPlace, endSlot, wg0Org, loopBase, stride, blockCap, wg0Blk0, wg0Off]
      omega
    · simp only [endPlace, endSlot, wg0Org, loopBase, stride, blockCap, wg0EpiBlk0, w0Epi]
      omega
    · omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's barriers by ordinal: barrier and place

With `R` blocks, the role's `o`-th barrier event (`o` from `0`) is block `o / 3`'s barrier
`o % 3` (`o < 3 R`: barrier 9, the warp pair's, barrier 9), then the epilogue's six barrier-9
events and barrier 12 (`idAt R p o`, `p` the warp's parity). Its site's place is `barPlace R o`
(`Wg0/Time.lean`): block `r` at `wg0Blk0 + stride * r` plus `0`, `17`, `35`; the epilogue at
`wg0EpiBlk0 + stride * R` plus `0`, `2` and `42 + 38 c`; barrier 12 at `endPlace`; past the
last, `endPlace + 3`.

* `bar_kind`: the barrier event of a barrier site is on barrier `idAt R p (barOrd d)`;
* `place_barPlace`: a state is no later than the place of its next barrier (`barOrd d`), strictly
  off a barrier site; `place_atBar`: at a barrier site it is there;
* `barPlace_lt`: the places rise with the ordinal up to barrier 12. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **The barrier of the role's `o`-th barrier event**, with `R` blocks and warp parity `p`. -/
@[expose]
def idAt (R p o : Nat) : Nat :=
  if o < 3 * R then (if o % 3 = 1 then 10 + p else 9) else if o < 3 * R + 6 then 9 else 12

/-- **The place of the role's `o`-th barrier site**, with `R` blocks. -/
@[expose]
def barPlace (R o : Nat) : Nat :=
  if o < 3 * R then
    wg0Blk0 + stride * (o / 3) + (if o % 3 = 0 then 0 else if o % 3 = 1 then 17 else 35)
  else if o = 3 * R then wg0EpiBlk0 + stride * R
  else if o = 3 * R + 1 then wg0EpiBlk0 + stride * R + 2
  else if o < 3 * R + 6 then wg0EpiBlk0 + stride * R + 42 + 38 * (o - 3 * R - 2)
  else if o = 3 * R + 6 then endPlace else endPlace + 3

/-- **The places rise with the ordinal** up to barrier 12. -/
theorem barPlace_lt {R o o' : Nat} (hR : R < 2 ^ 26) (h : o < o') (h' : o ≤ 3 * R + 6) :
    barPlace R o < barPlace R o' := by
  unfold barPlace
  simp only [wg0Blk0, wg0EpiBlk0, endPlace, endSlot, loopBase, stride, blockCap, wg0Off, w0Epi,
    wg0Org]
  split_ifs <;> omega

theorem barPlace_mono {R o o' : Nat} (hR : R < 2 ^ 26) (h : o ≤ o') (h' : o ≤ 3 * R + 6) :
    barPlace R o ≤ barPlace R o' := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact (barPlace_lt hR h h').le

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- A loop site's offset from its block's frame is below its next barrier's (`0`, `17`, `35`,
the next frame), strictly off a barrier site. -/
theorem loop_tab (d : D) (hk : d.site.reg = .loop) :
    d.site.ord + elOff d + (if d.site.isBar then 0 else 1) ≤
      (if d.site.bidx = 0 then 0 else if d.site.bidx = 1 then 17 else if d.site.bidx = 2 then 35
        else 92) ∧ d.site.bidx ≤ 3 ∧ (d.site.isBar = true → d.site.bidx ≤ 2 ∧
        (if d.site.bidx = 0 then 0 else if d.site.bidx = 1 then 17 else 35) ≤
          d.site.ord + elOff d) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [Site.reg, reduceCtorEq] at hk <;>
    simp only [Site.ord, Site.bidx, Site.isBar, elOff, w0Wv, w0Wq, w0ArrV, w0ArrS,
      Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true] <;>
    (try have := ‹Fin _›.isLt) <;> (try have := ‹Fin 4›.isLt) <;> (repeat' split) <;>
    (try simp only [imp_self, implies_true, false_implies, and_true]) <;> omega

/-- An epilogue site's offset is below its next barrier's (`0`, `2`, `42 + 38 c`, `160`),
strictly off a barrier site. -/
theorem epi_tab (d : D) (hk : d.site.reg = .epi) (hb : d.site ≠ .ebar) :
    d.site.ord + elOff d + (if d.site.isBar then 0 else 1) ≤
      (if d.site.bidx = 0 then 0 else if d.site.bidx = 1 then 2
        else if d.site.bidx < 6 then 42 + 38 * (d.site.bidx - 2) else 160) ∧
      d.site.bidx ≤ 6 ∧
      (d.site.isBar = true → d.site.bidx < 6 ∧
        (if d.site.bidx = 0 then 0 else if d.site.bidx = 1 then 2 else 42 + 38 * (d.site.bidx - 2))
          ≤ d.site.ord + elOff d) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [Site.reg, reduceCtorEq] at hk <;> simp only [ne_eq, not_true_eq_false,
    reduceCtorEq, not_false_eq_true] at hb
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals simp [Site.ord, Site.bidx, Site.isBar, elOff, chunkBase, w0Wsv]
  all_goals omega

/-- The set-up's sites are before every barrier. -/
theorem setup_tab (s : Site) (hk : s.reg = .setup) : s.ord ≤ 5 ∧ s.bidx = 0 ∧ s.isBar = false := by
  cases s <;> simp only [Site.reg, reduceCtorEq] at hk <;> decide

/-- Only the closing sites are of the final region. -/
theorem fin_tab (s : Site) (hk : s.reg = .fin) : s = .dealloc ∨ s = .exit := by
  cases s <;> simp_all [Site.reg]

set_option linter.unusedSimpArgs false in
/-- **A state is no later than its next barrier** (`barOrd d`), strictly off a barrier site, and
at a barrier site it is there; the ordinal is at most `3 R + 7`, at a barrier site `3 R + 6`. -/
theorem place_barPlace {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) (hL : LaunchOk P L g d) :
    place d + (if d.site.isBar then 0 else 1) ≤ barPlace (blocksOf P L (g / L.block)) (barOrd d) ∧
      (d.site.isBar = true → place d = barPlace (blocksOf P L (g / L.block)) (barOrd d) ∧
        barOrd d ≤ 3 * blocksOf P L (g / L.block) + 6) ∧
      barOrd d ≤ 3 * blocksOf P L (g / L.block) + 7 := by
  have h26 := rounds_lt d.l0 d.l1
  by_cases hx : d.site = .ebar ∨ d.site = .dealloc ∨ d.site = .exit
  · have hR := rounds_blocks hL (by rcases hx with h | h | h <;> simp [h, Site.lens])
    rcases hx with hx | hx | hx <;>
      simp only [place, barOrd, hx, Site.reg, Site.bidx, Site.isBar, hR, barPlace,

        Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, and_true,
        true_and] at h26 ⊢ <;>
      split_ifs <;> omega
  rw [place_reg (by tauto)]
  cases hk : d.site.reg
  · obtain ⟨ho, hb, hi⟩ := setup_tab d.site hk
    simp only [regPlace, barOrd, hk, hb, hi, barPlace, wg0Blk0, wg0EpiBlk0, loopBase, wg0Off,
      w0Epi, wg0Org, stride,
      Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, and_true, true_and]
    split_ifs <;> omega
  · have hR := rounds_blocks hL (by
      cases hs : d.site <;> simp_all [Site.reg, Site.lens])
    have hT := loop_tab d hk
    have hJ' := hJ
    unfold RefCore at hJ'
    rw [hk] at hJ'
    obtain ⟨r, ⟨-, -, hr, hbi, -⟩, -⟩ := hJ'
    simp only [Control.D.words] at hbi hr
    have hr1 : d.bi.toNat - 1 = r := by rw [hbi, toNat_W (by omega)]; rfl
    rw [hR] at hr
    cases hb : d.site.isBar <;>
      simp only [regPlace, barOrd, hk, hr1, barPlace, wg0Blk0, wg0EpiBlk0, loopBase,
        wg0Off, w0Epi, wg0Org, stride, hb,
        Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, and_true,
        true_and] at hT ⊢ <;>
      split_ifs at hT ⊢ <;> omega
  · have hR := rounds_blocks hL (by
      cases hs : d.site <;> simp_all [Site.reg, Site.lens])
    have hT := epi_tab d hk (fun h => hx (.inl h))
    cases hb : d.site.isBar <;>
      simp only [regPlace, barOrd, hk, hR, barPlace, wg0Blk0, wg0EpiBlk0, loopBase, wg0Off,
        w0Epi, wg0Org, stride, endPlace, endSlot, blockCap, hb,
        Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, and_true,
        true_and] at hT h26 ⊢ <;>
      split_ifs at hT ⊢ <;> omega
  · rcases fin_tab _ hk with h | h <;> exact absurd (by simp [h]) hx

/-- The barrier sites by pc: `wg0_sync` off the block's second barrier and before barrier 12,
the warp pair's at the block's second, barrier 12 last. -/
theorem bar_site_pc {s : Site} (hs : s.isBar = true) :
    (s.pc ∈ [256, 569, 1154, 1156, 1342, 1502, 1659, 1817] →
        (s.reg = .loop → s.bidx ≠ 1) ∧ (s.reg = .epi → s.bidx < 6)) ∧
      (s.pc = 475 → s.reg = .loop ∧ s.bidx = 1) ∧ (s.pc = 1835 → s.reg = .epi ∧ s.bidx = 6) := by
  cases s <;> simp only [Site.isBar, Bool.false_eq_true] at hs
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The barrier event of a barrier site** is on barrier `idAt R p (barOrd d)`, `R` the CTA's
blocks and `p` the warp word's parity. -/
theorem bar_kind {w : BitVec 64} {d : D} {n : Cnt → Nat} {e : Event} (hu : ∀ f, e.kind ≠ .ub f)
    (hev : EvK P L g w d e) (hb : Execution.isBar e = true) (hJ : RefCore L g d n)
    (hL : LaunchOk P L g d) : ∃ c, e.kind =
      .bar (idAt (blocksOf P L (g / L.block)) ((barW w).toNat - 10) (barOrd d)) c .sync := by
  have hW := barW_cases w
  have hK := evK_bar hu hev hb
  have hsb : d.site.isBar = true := isBar_of_pc (hK.imp (fun h => h.1)
    fun h => h.imp (fun h => h.1) fun h => h.1)
  obtain ⟨h9, hP, h12⟩ := bar_site_pc hsb
  rcases bar_ord hsb hJ hL with ⟨hreg, hbx, r, hr, ho⟩ | ⟨hreg, ho⟩ <;> rw [ho] <;>
    rcases hK with ⟨hpc, hk⟩ | ⟨hpc, hk⟩ | ⟨hpc, hk⟩ <;> rw [hk]
  · have := (h9 hpc).1 hreg
    exact ⟨some 128, by unfold idAt; congr 1; split_ifs <;> omega⟩
  · have := (hP hpc).2
    exact ⟨some 64, by unfold idAt; congr 1; split_ifs <;> omega⟩
  · have := (h12 hpc).1
    rw [hreg] at this
    cases this
  · have := (h9 hpc).2 hreg
    exact ⟨some 128, by unfold idAt; congr 1; split_ifs <;> omega⟩
  · have := (hP hpc).1
    rw [hreg] at this
    cases this
  · have := (h12 hpc).2
    exact ⟨none, by unfold idAt; congr 1; split_ifs <;> omega⟩

/-- **A barrier site fires a barrier event** (or undefined behaviour). -/
theorem evK_barSite {w : BitVec 64} {d : D} {e : Event} (hs : d.site.isBar = true)
    (hu : ∀ f, e.kind ≠ .ub f) (hev : EvK P L g w d e) : Execution.isBar e = true := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases s <;> simp only [Site.isBar, Bool.false_eq_true] at hs <;> unfold EvK at hev <;>
    simp only at hev <;> rw [hev] <;> rfl

/-- The barriers of the ordinals are 9 to 12. -/
theorem idAt_range (R o : Nat) {p : Nat} (hp : p < 2) : 9 ≤ idAt R p o ∧ idAt R p o ≤ 12 := by
  unfold idAt
  split_ifs <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's output sequence

Output chunk `c`'s sites from its first staging store on are consecutive in the machine: the
32 staging stores (`ost2 c k`, element `el`), the proxy fence, barrier 9, the election and the
elected lane's TMA store (`opos`: positions `4 k + el`, `32` to `35`). A state at a position
above `0` follows a state at the position before it (`opos_pred`), and the election follows the
barrier only in warps 0 and 1 (the warp word is at most `1`). The barrier site of the epilogue's
ordinal `2 + c` is `obar c` (`obar_site`); a staging store writes its swizzled word
(`ost2_acc`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- **The position of a state in its output chunk's sequence**. -/
@[expose]
def opos (d : D) : Option (Fin 4 × Nat) :=
  match d.site with
  | .ost2 c k => some (c, 4 * k.val + min d.el 3)
  | .ofpx c => some (c, 32)
  | .obar c => some (c, 33)
  | .oel c => some (c, 34)
  | .otma c => some (c, 35)
  | _ => none

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

private theorem opos_nextChunk (k : Fin 4) (d : D) : opos (nextChunk k d) = none := by
  unfold nextChunk opos; fin_cases k <;> simp

private theorem tcLoad_eq {e : Event} {d d' : D} {s : Site} (h : tcLoad e d s = some (some d')) :
    d' = { d with site := s } := by
  unfold tcLoad at h; split at h
  · exact (Option.some.inj (Option.some.inj h)).symm
  · cases h

set_option linter.unusedSimpArgs false in
/-- **The state before a position above `0`** is at the position before it; the election
follows the barrier only for a warp word at most `1`. -/
theorem opos_pred {d d' : D} {e : Event} {c : Fin 4} {i : Nat}
    (hn : succ P L g w d e = some (some d')) (ho : opos d' = some (c, i + 1)) :
    opos d = some (c, i) ∧ (d'.site = .oel c → scmpi .gt .s w 1 = false) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  have nn : ∀ {x : Option (Option D)}, x = some (some d') → opos d' = some (c, i + 1) →
      (∀ y, x = some (some y) → opos y = none) → False := fun hx ho hy => by
    rw [hy _ hx] at ho; cases ho
  cases s
  case exit => simp [succ] at hn
  case sink =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; unfold afterSink afterA finish; split_ifs <;> simp [opos]
  case vm | mld =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; simp [opos]
  case eld =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; unfold afterEld; split_ifs <;> simp [opos]
  case lenA | lenB =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ, ncWord] at hy; split at hy
    · split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
      subst hy
      (try unfold afterA); (try split_ifs) <;> simp [opos]
    · cases hy
  case wv | wq | wsv =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ, poll] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    subst hy; split_ifs <;> simp [opos]
  case sld a k =>
    exfalso; refine nn hn ho fun y hy => ?_
    fin_cases k <;> simp only [succ] at hy <;> rw [tcLoad_eq hy] <;> simp [opos]
  case rld k | old k =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ] at hy; rw [tcLoad_eq hy]; simp [opos]
  case pld k =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ] at hy; split at hy
    · split at hy <;> simp only [Option.some.injEq] at hy <;> subst hy
      · simp [opos]
      · fin_cases k <;> simp [opos]
    · cases hy
  case vote =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    subst hy; simp [opos]
  case oel k =>
    simp only [succ] at hn; split at hn
    · cases hn
      split_ifs at ho ⊢ with hl
      · simp only [opos, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, hi⟩ := ho
        exact ⟨by simp [opos]; omega, fun h => by cases h⟩
      · rw [opos_nextChunk] at ho; cases ho
    · cases hn
  case arrS =>
    exfalso; refine nn hn ho fun y hy => ?_
    simp only [succ] at hy; split at hy <;> simp only [Option.some.injEq] at hy <;> subst hy <;>
      simp [opos]
  all_goals simp only [succ, Option.some.injEq] at hn
  all_goals subst hn
  case smr =>
    exfalso; revert ho; unfold afterSmr afterSink afterA finish
    split_ifs <;> simp [opos]
  case arrL => exfalso; revert ho; unfold loopEntry; split_ifs <;> simp [opos]
  case pst k => exfalso; revert ho; fin_cases k <;> simp [opos]
  case ost k =>
    exfalso; revert ho; unfold elemNext afterOst
    fin_cases k <;> split_ifs <;> simp [opos]
  case rstw k => exfalso; revert ho; fin_cases k <;> simp [opos]
  case oldw k => simp [opos] at ho
  case ost2 cc k =>
    unfold elemNext at ho ⊢
    split_ifs at ho ⊢ with hel <;> simp only at hel
    · simp only [opos, Option.some.injEq, Prod.mk.injEq] at ho ⊢
      exact ⟨⟨ho.1, by omega⟩, fun h => absurd h (by simp)⟩
    · fin_cases k <;> simp only [opos, Option.some.injEq, Prod.mk.injEq, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.getD_none,
        List.getElem?_nil] at ho ⊢ <;> exact ⟨⟨ho.1, by omega⟩, fun h => absurd h (by simp)⟩
  case ofpx k =>
    simp only [opos, Option.some.injEq, Prod.mk.injEq] at ho ⊢
    exact ⟨⟨ho.1, by omega⟩, by simp⟩
  case obar k =>
    unfold afterObar at ho ⊢
    split_ifs at ho with hw
    · rw [opos_nextChunk] at ho; cases ho
    · simp only [opos, Option.some.injEq, Prod.mk.injEq] at ho ⊢
      exact ⟨⟨ho.1, by omega⟩, fun _ => by simpa using hw⟩
  case otma k => exfalso; rw [opos_nextChunk] at ho; cases ho
  case ebar => exfalso; revert ho; unfold finish; split_ifs <;> simp [opos]
  all_goals exfalso; simp [opos] at ho

/-- The output sequence's sites are at pcs of the role. -/
theorem opos_pc {d : D} {p : Fin 4 × Nat} (h : opos d = some p) :
    103 ≤ d.site.pc ∧ d.site.pc < 1842 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [opos, reduceCtorEq] at h
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals simp [Site.pc, ost2Base]

/-- **The epilogue's barrier site of ordinal `2 + c`** is chunk `c`'s. -/
theorem obar_site {s : Site} {c : Nat} (hc : c < 4) (hs : s.isBar = true) (hr : s.reg = .epi)
    (hb : s.bidx = 2 + c) : s = .obar ⟨c, hc⟩ := by
  cases s <;> simp only [Site.isBar, Site.reg, Site.bidx, Bool.false_eq_true,
    reduceCtorEq] at hs hr hb
  all_goals first | omega | (congr 1; ext; simp only; omega)

/-- **The sites of the positions**: the staging stores below `32`, then the fence, the barrier,
the election, the TMA store. -/
theorem opos_inv {d : D} {c : Fin 4} {p : Nat} (h : opos d = some (c, p)) :
    (∃ k : Fin 8, d.site = .ost2 c k ∧ p = 4 * k.val + min d.el 3) ∨
      (p = 32 ∧ d.site = .ofpx c) ∨ (p = 33 ∧ d.site = .obar c) ∨ (p = 34 ∧ d.site = .oel c) ∨
      (p = 35 ∧ d.site = .otma c) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [opos, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals simp

/-- **Only the TMA store's site fires a tensor store.** -/
theorem otma_of_ev {d : D} {e : Event} {a : Nat} {s : TensorStore.Spec}
    (hev : EvK P L g w d e) (hk : e.kind = .tensorStore a s) : ∃ c, d.site = .otma c := by
  obtain ⟨st, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases st
  case otma c => exact ⟨c, rfl⟩
  all_goals simp [EvK, TcLdEv, TcStEv, NcEv, PollEv, ArrEv, RdAt, WrAt, GenWrAt, GWrAt] at hev

/-- **The election's leader is the lane that stores**: the state after the election of chunk `c`
is its TMA store only when the elected lane is this lane. -/
theorem oel_leader {d d' : D} {e : Event} {c : Fin 4}
    (hn : succ P L g w d e = some (some d')) (hd : d.site = .oel c) (hd' : d'.site = .otma c)
    {mask inst ld : Nat} (hk : e.kind = .elect mask inst ld) : PTX.laneOf L g = ld := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hd
  subst hd
  simp only [succ, hk] at hn
  by_contra hne
  simp only [hne, ↓reduceIte, Option.some.injEq] at hn
  subst hn
  have h := opos_nextChunk c
    ⟨.oel c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩
  simp only [opos, hd'] at h
  cases h

/-- **A staging store writes its swizzled word** (element `el` of store `k` of chunk `c` of thread
`t`), or faults. -/
theorem ost2_acc {m : Mem0} (hp : Pre P L m) (ht : tidOf L g < 128) {d : D} {c : Fin 4}
    {k : Fin 8} {e : Event} (hs : d.site = .ost2 c k) (hev : EvK P L g w d e) :
    d.el < 4 ∧ ((∃ a bs, e.kind = .wr a bs ∧ a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
      (65536 + 16384 * (tidOf L g / 64) + 128 * (tidOf L g % 64) + 16 * (k.val ^^^ tidOf L g % 8) +
        MemRow.wg0OutOff c.val + 4 * d.el)) ∨ ∃ f, e.kind = .ub f) := by
  unfold EvK at hev
  rw [hs] at hev
  obtain ⟨hel, hE⟩ := hev
  refine ⟨hel, ?_⟩
  rcases hE with ⟨a, bs, hk, hl, hz⟩ | hu
  · refine .inl ⟨a, bs, hk, hz, ?_⟩
    have e := stW_eq hp ht k.isLt
    have ho : ost2Off c = MemRow.wg0OutOff c.val := rfl
    rw [hl, e, ho]
    simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]
    omega
  · exact .inr hu

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's warp-collective `tcgen05` events and votes by state

The role's collective events (`isTcColl`: the Tensor Memory loads, stores, their waits and the
deallocation) are at the collective sites (`Site.isTc`, `evK_tc`). Their number before a state
is not a function of the state alone: block `r`'s rescale arm (sixteen collectives) runs when the
block is not the first and the block's vote is true. With `H r` the arms of the blocks below `r`,
the number is `tcOrd w d H`: three per block (the score loads and their wait), sixteen per arm,
and the block's own (`locL`, by the site's order; past the arm by the decision `armV`), then
eight in the epilogue (`locE`) and the deallocation of warp 0. The votes before a state are
`vOrd d`, one per block.

* `succ_tc`: a step off the block's end adds one at a collective site and one vote at the vote
  site, keeps the vote word off the vote site (`VtOk`) and the arm's decision (`ArmOk`);
* `arrS_tc`: the block's end moves to the next block or the epilogue with the same numbers, when
  `H` adds the block's arm. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The sites of the collective events. -/
@[expose]
def Site.isTc : Site → Bool
  | .sld _ _ | .sldw | .rld _ | .rldw _ | .rst _ | .rstw _ | .old _ | .oldw _ | .dealloc => true
  | _ => false

/-- The sites of the rescale arm. -/
@[expose]
def Site.isArm : Site → Bool
  | .rsf | .rld _ | .rldw _ | .rst _ | .rstw _ | .rsfb => true
  | _ => false

/-- The block's arm runs (`afterOst`): the block is not the first and its vote is true. -/
@[expose]
def armV (d : D) : Bool := !(scmpi .eq .b d.bi 1 || !d.vt)

/-- A block's collectives before order `o`: the score loads and wait (orders 4–6), and the arm's
(orders 56–71) if it runs. -/
@[expose]
def locL (o : Nat) (v : Bool) : Nat := min (o - 4) 3 + if v then min (o - 56) 16 else 0

/-- The epilogue's collectives before order `o`: chunk `c`'s load and wait at `7 + 38 c`,
`8 + 38 c`. -/
@[expose]
def locE (o : Nat) : Nat := min 4 ((o + 30) / 38) + min 4 ((o + 29) / 38)

/-- **The collective events before a state** of warp word `w`, with `H r` arms below block `r`. -/
@[expose]
def tcOrd (w : BitVec 64) (d : D) (H : Nat → Nat) : Nat :=
  match d.site with
  | .ebar => 3 * rounds d.l0 d.l1 + 16 * H (rounds d.l0 d.l1) + 8
  | .dealloc => 3 * rounds d.l0 d.l1 + 16 * H (rounds d.l0 d.l1) + 8 -
      (if scmpi .ne .b w 0 then 1 else 0)
  | .exit => 3 * rounds d.l0 d.l1 + 16 * H (rounds d.l0 d.l1) + 8 +
      (if scmpi .ne .b w 0 then 0 else 1)
  | s => match s.reg with
    | .setup => 0
    | .loop => 3 * (d.bi.toNat - 1) + 16 * H (d.bi.toNat - 1) + locL (s.ord + elOff d) (armV d)
    | _ => 3 * rounds d.l0 d.l1 + 16 * H (rounds d.l0 d.l1) + locE (s.ord + elOff d)

/-- **The votes before a state**: one per block. -/
@[expose]
def vOrd (d : D) : Nat :=
  match d.site.reg with
  | .setup => 0
  | .loop => d.bi.toNat - 1 + (if 38 < d.site.ord then 1 else 0)
  | _ => rounds d.l0 d.l1

/-- Past the block's vote the vote word is `V` of the block. -/
@[expose]
def VtOk (d : D) (V : Nat → Bool) : Prop :=
  d.site.reg = .loop → 38 < d.site.ord → d.vt = V (d.bi.toNat - 1)

/-- In the arm the arm runs. -/
@[expose]
def ArmOk (d : D) : Prop := d.site.isArm = true → armV d = true

/-- The result of a mode vote (`false` for any other event). -/
@[expose]
def vres (e : Event) : Bool :=
  match e.kind with
  | .voteMode _ _ _ r => r
  | _ => false

/-- **The votes along a step**: one more at the vote site; the vote word is kept off the vote site
and is the vote's result after it; the arm's decision holds in the arm. -/
@[expose]
def VoteStep (V : Nat → Bool) (d d' : D) (e : Event) : Prop :=
  vOrd d' = vOrd d + (if d.site = .vote then 1 else 0) ∧
    (d.site ≠ .vote → VtOk d V → VtOk d' V) ∧
    (d.site = .vote → d'.vt = vres e ∧ d'.bi = d.bi ∧ d'.site = .ost 0) ∧ ArmOk d'

/-- **A collective event is fired exactly at a collective site.** -/
theorem evK_tc {d : D} {e : Event} (hu : ∀ f, e.kind ≠ .ub f) (hev : EvK P L g w d e) :
    isTcColl e = d.site.isTc := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  have hu' : ∀ f, kd ≠ .ub f := hu
  cases hc : isTcColl ⟨pc, kd⟩
  · cases s <;> simp only [Site.isTc] <;> simp only [EvK, TcLdEv, TcStEv] at hev
    all_goals obtain ⟨_, rfl⟩ | ⟨f, rfl⟩ := hev
    all_goals first | exact absurd rfl (hu' _) | simp [isTcColl] at hc
  · obtain ⟨a, rfl⟩ := isTcColl_kind hc
    cases s <;> simp only [Site.isTc] <;>
      simp [EvK, NcEv, ArrEv, PollEv, RdAt, WrAt, GWrAt, GenWrAt] at hev <;>
      subst hev <;> simp [isTcColl] at hc

set_option hygiene false in
/-- Open a step of the control machine off the block's end from a site of region `hr`: every
site of the region, every branch. -/
macro "w0_succ" : tactic => `(tactic| (
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  revert hs hr
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals intro hs' hr'
  all_goals first
    | exact absurd rfl hs'
    | exact absurd hr' (by decide)
    | skip
  all_goals
    simp only [succ, dataRd, tcLoad, ncWord, poll, elemNext, afterSmr, afterSink, hb,
      Bool.false_eq_true, ↓reduceIte, afterA, finish, afterOst, nextChunk, afterObar, afterEld,
      loopEntry, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ, Fin.zero_eta, Fin.mk_one] at hn
    repeat' split at hn
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at hn) <;> subst hn))

set_option hygiene false in
/-- Close the vote goals of a step. -/
macro "w0_vote" : tactic => `(tactic| (
  all_goals refine ⟨?_, fun hv hV => ?_, fun hv => ?_, fun hA => ?_⟩
  all_goals first
    | (simp only [vOrd, VtOk, ArmOk, Site.reg, Site.ord, Site.isArm, reduceCtorEq, ite_false,
        Nat.add_zero, Bool.false_eq_true, false_implies, ne_eq, not_true_eq_false] at *; done)
    | (simp_all [vOrd, VtOk, vres, ArmOk, armV, Site.reg, Site.ord, Site.isArm, rounds,
        i32_one_toNat, w0Wv, w0Wq, w0ArrV, w0ArrL, w0Wsv, w0ArrS] <;> (try split_ifs at *) <;>
        first | omega | (cases hq : scmpi .eq .b bi 1 <;> cases vt <;> simp_all))))

set_option hygiene false in
/-- Close a numeric goal of a step. -/
macro "w0_num" : tactic => `(tactic| (
  all_goals simp_all [tcOrd, Site.reg, Site.ord, Site.isTc, Site.isArm, ArmOk, elOff,
    locL, locE, armV, chunkBase, rounds, i32_one_toNat, w0Wv, w0Wq, w0ArrV, w0ArrL, w0Wsv,
    w0ArrS] <;> (try split_ifs at *) <;>
    first | omega | (cases hq : scmpi .eq .b bi 1 <;> cases vt <;> simp_all)))

section
variable {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
  (hs : d.site ≠ .arrS) (hn : succ P L g w d e = some (some d')) {H : Nat → Nat}
  (ha : ArmOk d)
include hb hs hn ha

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_setup
    (hr : d.site.reg = .setup)
    {H : Nat → Nat} (hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_setup
    (hr : d.site.reg = .setup) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_fin
    (hr : d.site.reg = .fin)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_fin
    (hr : d.site.reg = .fin) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

end

/-- **The block's end** (block `r`) moves to block `r + 1` or the epilogue with the same numbers,
when `H` adds block `r`'s arm. -/
theorem arrS_tc {d d' : D} {n : Cnt → Nat} {e : Event} (hs : d.site = .arrS)
    (hJ : RefCore L g d n) (hn : succ P L g w d e = some (some d')) {H : Nat → Nat} {v : Bool}
    (hav : armV d = v) (hH : H (d.bi.toNat - 1 + 1) = H (d.bi.toNat - 1) + if v then 1 else 0) :
    tcOrd w d' H = tcOrd w d H ∧ vOrd d' = vOrd d ∧ (∀ V, VtOk d' V) ∧ ArmOk d' := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hs
  subst hs
  simp only [RefCore, Site.reg, Site.idx, Control.D.words, RefAt] at hJ
  obtain ⟨r, hl, -⟩ := hJ
  obtain ⟨-, hR, hrR, hbi, hcnt, -⟩ := hl
  dsimp only at hR hrR hbi hcnt
  subst hbi hcnt
  obtain ⟨he, hc, hn1⟩ := cnt_next hrR hR
  have hr1 : (W (r + 1)).toNat = r + 1 := toNat_W (by omega)
  simp only [hr1, Nat.add_sub_cancel] at hH
  simp only [armV] at hav
  simp only [succ] at hn
  have hv : ∀ x : Bool, locL 74 x = 3 + if x then 16 else 0 := fun x => by
    cases x <;> simp [locL]
  by_cases hlast : r + 1 = rounds l0 l1
  · simp only [advance, he, decide_eq_true hlast, ↓reduceIte, hc, hn1] at hn
    simp only [hlast, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hn
    obtain rfl := some_some_eq hn
    simp only [tcOrd, vOrd, VtOk, ArmOk, Site.reg, Site.ord, Site.isArm, elOff, hr1, ← hlast,
      w0ArrS, locE, hv, hH, armV, hav]
    refine ⟨?_, by simp, by simp, by simp⟩
    cases v <;> simp <;> omega
  · simp only [advance, he, hlast, decide_false, Bool.false_eq_true, ↓reduceIte, hc, hn1, ne_eq,
      not_false_eq_true, decide_true, bi_next (by omega : r < 2 ^ 26)] at hn
    obtain rfl := some_some_eq hn
    have hr2 : (W (r + 1 + 1)).toNat = r + 1 + 1 := toNat_W (by omega)
    simp only [tcOrd, vOrd, VtOk, ArmOk, Site.reg, Site.ord, Site.isArm, elOff, hr1, hr2,
      w0ArrS, locL, hH, armV, hav, Nat.add_sub_cancel]
    refine ⟨?_, by simp, by simp, by simp⟩
    cases v <;> simp <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end
