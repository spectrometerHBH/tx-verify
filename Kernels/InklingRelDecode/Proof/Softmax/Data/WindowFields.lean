-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentInputs

/-! ## Softmax.Data.StartRegion -/

section

public section

/-! # The region of the entry's constants

No code of the softmax writes the entry's constants (registers 482, 484, 483 and 199): one
region check
(`start_region`) covers the positions between any two events, the segments of the software
exponent through the hook table (`hooks_any`). `siteC` checks a site's position and event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (HooksAny inIvs regionH)
open PTX PTX.Proof PTX.EventFrame Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The positions between the first event and the last of the softmax and the epilogue's poll. -/
@[expose] def startIvs : List (Nat × Nat) := [(574, 1757), (2560, 6)]

theorem start_region : regionH kernel Lib.hooks startIvs [482, 484, 483, 199] = true := by
  decide +kernel

theorem hooks_any : HooksAny Assumptions.all L g Lib.hooks := by
  intro t a u ha hm
  have act : t.sub = 0 ∧ t.acc = [] := by
    have ha' := ha
    simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try cases hm
    change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
      (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
        (Assumptions.execEmu · t) else none) = some (.ok u) at hm
    split at hm
    · rename_i active
      exact ⟨active.2.1, List.isEmpty_iff.mp active.2.2⟩
    · cases hm
  obtain ⟨h, h1, h2, -, -, -, h3⟩ := Lib.hooks_ok t a u act.1 act.2 ha hm
  exact ⟨h, h1, h2, h3⟩

/-- The checks of a site: its position and the next lie in the region, no segment starts there,
and its event writes neither constant. -/
@[expose] def siteC (s : Site) : Bool :=
  inIvs startIvs s.pc && inIvs startIvs (s.pc + 1) && !Assumptions.emuSites.contains s.pc &&
  (match kernel.code[s.pc]? with
    | some ins => [482, 484, 483, 199].all fun r => !(eventWrites ins.op).contains r
    | none => true)

theorem siteC_ok (s : Site) (h : s ≠ .epilogue) : siteC s = true := by
  cases s with
  | pre j => revert j; decide +kernel
  | nxt j => revert j; decide +kernel
  | epilogue => exact absurd rfl h
  | _ => decide +kernel

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Canon -/

section

public section

/-! # The first window's inputs do not depend on the words the round's events bring

`w1V` reads the facts of a canonical wait of the score load (`canon`: the words and counter the
first window reads, no broadcast words). At the wait itself it agrees with the facts of the state
on the registers the window reads: the control facts differ only in the registers of the
broadcast words (`held`), which the window does not read. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom lookupD)
open PTX PTX.Proof Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem lookup_append_eq {X Y : List (Nat × Value)} {r : Nat} :
    (X ++ Y).lookup r = (X.lookup r).or (Y.lookup r) := by
  induction X with
  | nil => simp [List.lookup]
  | cons q X ih =>
    by_cases h : (r == q.1) = true
    · simp [List.lookup, h]
    · simp only [List.cons_append, List.lookup, h]
      exact ih

theorem lookup_factsFrom {K : List Nat} {V : Nat → Value} {r : Nat} :
    (factsFrom K V).lookup r = if r ∈ K then some (V r) else none := by
  induction K with
  | nil => simp [factsFrom]
  | cons k K ih =>
    by_cases h : r = k
    · subst h; simp [factsFrom]
    · have hb : (r == k) = false := by simpa using h
      simp only [factsFrom, List.map_cons, List.lookup, hb] at ih ⊢
      simpa [h] using ih

theorem kW1_held : ∀ r ∈ kW1, r ≠ 506 ∧ r ≠ 944 ∧ r ≠ 945 ∧ r ≠ 1542 ∧ r ≠ 1543 ∧ r ≠ 1544 ∧
    r ≠ 1534 ∧ r ≠ 1536 ∧ r ≠ 1538 ∧ r ≠ 1540 ∧ r ≠ 1611 ∧ r ≠ 1676 := by decide +kernel

theorem valueOf_i {c c' : Control.D} (h : c.i = c'.i) {r : Nat} (hr : r ∈ kW1) :
    valueOf e L g c r = valueOf e L g c' r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := kW1_held r hr
  simp only [valueOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ite_false, h]

/-- **At the wait of the score load** the canonical facts and the state's agree on the registers
the first window reads. -/
theorem w1V_eq {d : D} (hs : d.c.site = .waitLd) {r : Nat} (hr : r ∈ kW1) :
    w1V e L g d r = lookupD (baseF e L g d) r := by
  have hm : m0 d = d.v.m := by simp [m0, hs]
  have hd : (⟨{(canon d).c with site := .waitLd}, (canon d).v⟩ : D) =
      ⟨{ site := .waitLd, i := d.c.i },
        { m := d.v.m, cur := d.v.cur, ld := d.v.ld, s := d.v.s }⟩ := by
    simp [canon, hm]
  unfold w1V baseF lookupD
  rw [hd]
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  rw [valueOf_i (e := e) (L := L) (g := g) (c := ⟨.waitLd, d.c.i, {}⟩) (c' := d.c) rfl hr]
  simp [dF, dFS, pF, wF, wFS, hs, inRound]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerSnap -/

section

public section

/-! # The native derived constants read as `derV`

The native value machine carries the derived constants as the registers of the first stop of a
fault-free run from the entry barrier or the last preload (`Ref.SoftmaxVals.PreSnap`,
`LoopSnap`). The table of the derived constants (`derived_goal`) reads them as `derV`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (b32 stop_unique)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise lookupD mem_factsFrom)
open PhaseFacts (TabGood phi)
open PTX PTX.Proof Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The stop of a fault-free run from a state of the table holds the table's facts. -/
theorem snap_run {s0 s1 : TState} {q : Nat}
    (hT : TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) s0)
    (hr : Ref.SoftmaxVals.RunTo L g s0 s1) (hq : s1.pc = q) :
    Holds s1.regs (factsFrom (tk q) (derV e L g)) := by
  obtain ⟨hr, hst, hgood⟩ := hr
  rcases derived_goal (q := q) (F := factsFrom (tk q) (derV e L g)) hT
    (.inl fun t'' h2 hs2 => by rw [stop_unique h2 hr hs2 hst]; exact hq) (fun _ h => h) with
    h | hd
  · exact h s1 hr hst
  · obtain ⟨f, hf⟩ := V5.Core.Machine.Dead.all hd hr hst
    exact (hgood f hf).elim

theorem derV_g0 : derV e L g 462 = b32 (g % L.block) ∧ derV e L g 481 = b32 e.qlen ∧
    derV e L g 482 = e.prior := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [derV, G6, G5, G4, G3, G2, G1, G0, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
    Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]

theorem bar_tab {s : TState} (h : Ref.SoftmaxVals.BarStart e L g s) :
    TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) s := by
  obtain ⟨hpc, hs, ha, -, h462, h481, h482, h525⟩ := h
  obtain ⟨d462, d481, d482⟩ := derV_g0 (e := e) (L := L) (g := g)
  refine ⟨?_, hs, ha, ?_⟩
  · rw [hpc]; decide +kernel
  · show Holds _ (phi tk (fun _ => false) (derV e L g) (derV e L g) s.pc)
    rw [hpc]
    refine holds_of_pointwise fun r hr => ?_
    simp only [tk, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [ite_self]; rw [d462]; exact h462
    · simp only [ite_self]; rw [d481]; exact h481
    · simp only [ite_self]; rw [d482]; exact h482
    · simp only [ite_self]; rw [derV_525]; exact h525

/-- **The preloads' derived constants** read as `derV`. -/
theorem preSnap_holds {R : Nat → Option Value} (h : Ref.SoftmaxVals.PreSnap e L g R) :
    Holds R (factsFrom (tk 807) (derV e L g)) := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  have H := snap_run (bar_tab h0) hr hpc
  have ht : tk 680 = Ref.SoftmaxVals.derPreKeys := by decide
  have ht' : tk 807 = Ref.SoftmaxVals.derPreKeys := by decide
  rw [ht] at H
  rw [ht']
  refine holds_of_pointwise fun r hr' => ?_
  rw [hR r hr']
  exact holds_mem H (mem_factsFrom hr')

theorem loopStart_tab {s : TState} (h : Ref.SoftmaxVals.LoopStart e L g s) :
    TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) s := by
  rcases h with h | ⟨hpc, hs, ha, -, hP⟩
  · exact bar_tab h
  · refine ⟨?_, hs, ha, ?_⟩
    · rw [hpc]; decide +kernel
    · show Holds _ (phi tk (fun _ => false) (derV e L g) (derV e L g) s.pc)
      rw [hpc]
      exact preSnap_holds hP

/-- **The loop's derived constants** read as `derV`. -/
theorem loopSnap_holds {R : Nat → Option Value} (h : Ref.SoftmaxVals.LoopSnap e L g R) :
    Holds R (factsFrom keysC (derV e L g)) := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  have H := snap_run (loopStart_tab h0) hr rfl
  have ht : tk s1.pc = keysC := by
    unfold tk
    split_ifs <;> first | rfl | omega
  rw [ht] at H
  refine holds_of_pointwise fun r hr' => ?_
  rw [hR r hr']
  exact holds_mem H (mem_factsFrom hr')

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsMid -/

section

public section

/-! # The bias words kept by the sites that neither load nor pack

Between the loop's loads and the pack after the round the facts of the bias words only shrink
(the packs are dropped after the score load): the event writes none of them and the code up to
the next event is in a region that writes none (`ivsW`). `succs` lists the sites a site can be
followed by. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (inIvs)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The sites a site can be followed by. -/
@[expose] def succs : Site → List Site
  | .setMaxReg => [.bar0]
  | .bar0 => [.pre 0, .waitS, .nxt 0, .epilogue]
  | .pre j => if h : j.val + 1 < 64 then [.pre ⟨j.val + 1, h⟩] else [.waitS, .nxt 0, .epilogue]
  | .nxt j => if h : j.val + 1 < 64 then [.nxt ⟨j.val + 1, h⟩] else [.waitS]
  | .waitS => [.shfl4, .waitS]
  | .shfl4 => [.ldS]
  | .ldS => [.waitLd]
  | .waitLd => [.shfl5]
  | .shfl5 => [.shfl6]
  | .shfl6 => [.bar20, .waitO]
  | .waitO => [.bar22, .waitO]
  | .bar22 => [.shfl7]
  | .shfl7 => [.shfl8]
  | .shfl8 => [.shfl9]
  | .shfl9 => [.shfl10]
  | .shfl10 => [.store10]
  | .store10 => [.bar23]
  | .bar23 => [.ldL]
  | .ldL => [.shfl11]
  | .shfl11 => [.shfl12]
  | .shfl12 => [.bar20, .ldO]
  | .ldO => [.waitLdO]
  | .waitLdO => [.bar24]
  | .bar24 => [.stO]
  | .stO => [.waitStO]
  | .waitStO => [.bar20]
  | .bar20 => [.tmemSt]
  | .tmemSt => [.tmemWait]
  | .tmemWait => [.bar21]
  | .bar21 => [.arrive, .nxt 0, .waitS, .epilogue]
  | .arrive => [.nxt 0, .waitS, .epilogue]
  | .epilogue => []

private theorem loopSite_mem (e : Entry) (t i : Nat) :
    loopSite e t i = .nxt 0 ∨ loopSite e t i = .waitS ∨ loopSite e t i = .epilogue := by
  unfold loopSite
  split_ifs <;> simp

theorem next_mem {d : D} {ev : Event} {c' : Control.D}
    (h : Control.next e L g d.c ev = some (some c')) : c'.site ∈ succs d.c.site := by
  cases hs : d.c.site <;> simp only [Control.next, hs] at h <;> (try split at h) <;>
    (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;>
    simp only [succs] <;> (try split_ifs) <;> simp [advance]
  all_goals first
    | (rcases loopSite_mem e (g % L.block) (d.c.i + 1) with h | h | h <;> simp [h])
    | (rcases loopSite_mem e (g % L.block) d.c.i with h | h | h <;> simp [h])

/-- The region the code after a site of the round runs in. -/
@[expose] def ivsW : List (Nat × Nat) := [(949, 64), (1257, 1074), (2560, 6)]

/-- The checks of a site of the round: its position, the next, and what its event writes. -/
@[expose] def siteW (s : Site) : Bool :=
  inIvs ivsW s.pc && inIvs ivsW (s.pc + 1) && !Assumptions.emuSites.contains s.pc &&
  (match kernel.code[s.pc]? with
    | some ins => (packK ++ nwK).all fun r => !(eventWrites ins.op).contains r
    | none => true)

/-- The facts of the successors are among the site's. -/
@[expose] def subB (s : Site) : Bool :=
  (succs s).all fun z => (!wP z || wP s) && decide (wN z ≤ wN s) && (match z with
    | .pre _ => false | _ => true)

theorem wordF_sub {reg : Nat → Nat} {ws : Nat → Value} {n m : Nat} (h : n ≤ m) :
    ∀ x ∈ wordF reg ws n, x ∈ wordF reg ws m := by
  intro x hx
  simp only [wordF, List.mem_map, List.mem_range] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by omega, rfl⟩

theorem wFS_np {s : Site} (h : ∀ j, s ≠ .pre j) (v : Vals) :
    wFS s v = (if wP s then packF v.cur else []) ++ wordF nxtReg v.ld (wN s) := by
  cases s <;> first | rfl | exact absurd rfl (h _)

theorem wFS_sub {s z : Site} (hm : midB s = true) (h : subB s = true) (hz : z ∈ succs s)
    (v : Vals) : ∀ x ∈ wFS z v, x ∈ wFS s v := by
  simp only [subB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h z hz
  have hs : ∀ j, s ≠ .pre j := by rintro j rfl; simp [midB] at hm
  have hz' : ∀ j, z ≠ .pre j := by rintro j rfl; simp at h3
  intro x hx
  rw [wFS_np hz'] at hx
  rw [wFS_np hs]
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · refine .inl ?_
    by_cases hp : wP z = true
    · have := h1.resolve_left (by simp [hp])
      simpa [hp, this] using hx
    · simp [hp] at hx
  · exact .inr (wordF_sub h2 x hx)

theorem wN_le (s : Site) : wN s ≤ 64 := by
  cases s <;> first | decide | (rename_i j; simp only [wN]; omega)

theorem wFS_keyEq (s : Site) (v : Vals) (hs : ∀ j, s ≠ .pre j) :
    (wFS s v).map Prod.fst = (if wP s then packK else []) ++ (List.range (wN s)).map nxtReg := by
  rw [wFS_np hs]
  simp only [List.map_append, apply_ite (List.map Prod.fst), packF, wordF, packK,
    List.map_map, Function.comp_def, List.map_nil]

theorem wFS_congr (s : Site) {v w : Vals} (h1 : v.ld = w.ld) (h2 : v.cur = w.cur) :
    wFS s v = wFS s w := by
  cases s <;> simp [wFS, h1, h2]

theorem wFS_keys (s : Site) (v : Vals) (hs : ∀ j, s ≠ .pre j) :
    ∀ r ∈ (wFS s v).map Prod.fst, r ∈ packK ++ nwK := by
  intro r hr
  rw [wFS_keyEq s v hs, List.mem_append] at hr
  rw [List.mem_append]
  rcases hr with hr | hr
  · split at hr
    · exact .inl hr
    · simp at hr
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact .inr (List.mem_map.mpr ⟨k, List.mem_range.mpr
      (lt_of_lt_of_le (List.mem_range.mp hk) (wN_le s)), rfl⟩)

theorem record_wd {d : D} (ev : Event) (z : Site) (h : midB d.c.site = true) :
    (record L d ev z).ld = d.v.ld ∧ (record L d ev z).cur = d.v.cur := by
  unfold record
  split <;> simp_all [midB] <;> split <;> simp

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
end
end

/-! ## Softmax.Data.PackWin -/

section

public section

/-! # The first pack's window, checked

The probability pack of pcs 951 to 998 is entered from the code after the row sum (pcs 2235 to
2330) through the update at pc 949: the window `packWin` is left by no local step and entered
only after one of the events of that code, and its instructions write none of the exponentials'
registers `pkDom`. The second packing window keeps the scalar probabilities. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

set_option maxRecDepth 100000

noncomputable section

/-- The positions of the update, the first pack and the code after the row sum. -/
@[expose] def packWin : List (Nat × Nat) := [(949, 999), (2235, 2330)]

/-- The registers of the exponentials' pairs. -/
@[expose] def pkDom : List Nat := (List.range 24).map (1994 + ·)

theorem packWin_fwd : fwdOk packWin pkDom = true := by decide +kernel
theorem packWin_enter : enterOk packWin 0 = true := by decide +kernel
theorem packWin_zero : inS packWin 0 = false := by decide +kernel
theorem packWin_events : ∀ q ∈ entryEvents packWin, q = 999 ∨ (2234 ≤ q ∧ q ≤ 2329) := by
  decide +kernel
theorem packWin_keep : ∀ q ∈ entryEvents packWin, q = 999 ∨
    (match kernel.code[q]? with
      | some ins => pkDom.all (fun r => !(EventFrame.eventWrites ins.op).contains r)
      | none => true) = true := by decide +kernel
theorem pkDom_xKeys : ∀ r ∈ pkDom, r ∈ xKeys := by decide +kernel
theorem pk1_enter : enterOk [(951, 998)] 951 = true := by decide +kernel

@[expose] def pack2Win : List (Nat × Nat) := [(1000, 1010)]

/-- The registers of the singles the second pack reads. -/
@[expose] def pkS : List Nat := (List.range 16).map (508 + ·)

theorem pack2_fwd : fwdOk pack2Win pkS = true := by decide +kernel
theorem pack2_enter : enterOk pack2Win 0 = true := by decide +kernel
theorem pack2_zero : inS pack2Win 0 = false := by decide +kernel
theorem pack2_events : ∀ q ∈ entryEvents pack2Win, q = 999 ∨ q = 1009 ∨ q = 1010 := by
  decide +kernel
theorem pack2_keep : (match kernel.code[999]? with
      | some ins => pkS.all (fun r => !(EventFrame.eventWrites ins.op).contains r)
      | none => true) = true := by decide +kernel
theorem pkS_kB20 : ∀ r ∈ pkS, r ∈ kB20 := by decide +kernel
theorem pk2_late : fwdOk [(1009, 1010)] [] = true := by decide +kernel

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
