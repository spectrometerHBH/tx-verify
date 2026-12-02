-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc
public import Lemmas.V5.Step.OutRun
public import Lemmas.Hw.Register.EventRegFrame
public import Lemmas.V5.Core.Tmpl
import Tactics.KernelRfl
import Mathlib.Tactic.FinCases
import Kernels.InklingRelDecode.Proof.Cert.Shard1
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

public section

/-! # The softmax value machine over the control machine (`Ref/SoftmaxValsV5.lean`)

`machine e L g R0` (`Ref/SoftmaxVals.lean`) lies over the native control machine
`Ref.Softmax.machine e L g R0` (`over`, `erases`): same pcs, guards, invariants and transitions,
with the data facts as an extra conjunct of the state predicate.

The data step of a site whose successors keep the words of the data facts (`data_frame`): the
site's event writes none of the successors' data registers (`EvPost`), and every local step from
the next pc stays in a closed set of pcs (`Closed`) whose instructions and software `exp2`
segments write none of them (`closed_run`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt hooks Hook)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The machine over the control machine -/

theorem succ_inv {d d' : D} {ev : Event} (h : succ e L g d ev = some (some d')) :
    ∃ c', Control.next e L g d.c ev = some (some c') ∧ d' = ⟨c', record L d ev c'.site⟩ := by
  unfold succ at h
  cases hn : Control.next e L g d.c ev with
  | none => rw [hn] at h; cases h
  | some o =>
    cases o with
    | none => rw [hn] at h; cases h
    | some c => rw [hn] at h; exact ⟨c, rfl, (Option.some.inj (Option.some.inj h)).symm⟩

/-- **The value machine lies over the control machine.** -/
theorem over (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) :
    SiteMachine.Over (machine e L g R0) (Ref.Softmax.machine e L g R0) D.c (DataAt L) where
  pc _ := rfl
  inv _ := Iff.rfl
  atD _ _ := Iff.rfl
  guard _ _ h := h
  next {d ev d'} h := by
    obtain ⟨c', hn, rfl⟩ := succ_inv h
    exact hn
  stop {d ev} h := by
    change (Control.next e L g d.c ev).map _ = none at h
    change Control.next e L g d.c ev = none
    cases hn : Control.next e L g d.c ev with
    | none => rfl
    | some o => rw [hn] at h; cases h

/-- **The value machine erases to the control machine.** -/
theorem erases (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) :
    SiteMachine.Erases (machine e L g R0) (Ref.Softmax.machine e L g R0) D.c :=
  (over e L g R0).erases rfl

/-- **The first state**: the control machine's first state and the scale parameter in register
525. -/
theorem atD_init {t : TState} :
    (machine e L g R0).AtD (machine e L g R0).init t ↔
      (t.pc = 574 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Ref.Softmax.Frame R0 t) ∧
        t.regs 525 = some (scaleVal L) := by
  refine and_congr Ref.Softmax.atD_init ⟨fun h => h (entryFact L) (List.mem_singleton_self _),
    fun h p hp => ?_⟩
  obtain rfl : p = entryFact L := List.mem_singleton.mp hp
  exact h

/-! ## Data facts -/

/-- The registers of the data facts of a site. -/
@[expose] def dKeys (s : Site) : List Nat :=
  match s with
  | .setMaxReg | .bar0 => [525]
  | .pre _ => [525, 498]
  | .epilogue => []
  | .waitLdO => [168, 498, 507, 1522] ++ (List.range 64).map (1547 + ·) ++ [1914]
  | .bar24 | .stO => [168, 498, 507, 1522] ++ (List.range 64).map (1612 + ·) ++ [1914]
  | s => [498, 1914] ++ if inRound s then [1522, 168, 507] else []

theorem dFS_keys (L : Launch) (s : Site) (v : Vals) : (dFS L s v).map Prod.fst = dKeys s := by
  cases s <;> simp [dFS, dKeys, entryFact, rsFacts0, rsFacts2, alphaFacts, inRound]

theorem dFS_congr (L : Launch) (s : Site) {v w : Vals} (h : v.main w) :
    dFS L s v = dFS L s w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : rsV L v = rsV L w := by funext r; simp only [rsV, h1, h2, h3]
  cases s <;> simp only [dFS, alphaFacts, hr, h1, h2]

/-! ## Closed sets of pcs -/

/-- `pc` lies in one of the intervals `(a, n)` (`a ≤ pc < a + n`). -/
@[expose] def inIvs (ivs : List (Nat × Nat)) (pc : Nat) : Bool :=
  ivs.any fun x => decide (x.1 ≤ pc) && decide (pc < x.1 + x.2)

/-- The instruction at `pc` performs an event whatever the state: no guard and not local. -/
@[expose] def evAt (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ins => ins.guard.isNone && !ins.op.isLocal
  | none => true

/-- A pc a local step may land on: in the intervals, or an event instruction. -/
@[expose] def okPc (ivs : List (Nat × Nat)) (pc : Nat) : Bool := inIvs ivs pc || evAt pc

/-- The successor pc of a local instruction lands well. -/
@[expose] def succB (ivs : List (Nat × Nat)) (op : Op) (pc : Nat) : Bool :=
  match op with
  | .bra target _ => okPc ivs target
  | .brx .. => false
  | _ => okPc ivs (pc + 1)

/-- One instruction of a closed set: its local steps land well and write no kept register. -/
@[expose] def closedIns (ivs : List (Nat × Nat)) (keep : List Nat) (pc : Nat) (ins : Instr) :
    Bool :=
  (ins.guard.isNone || okPc ivs (pc + 1)) &&
  (!ins.op.isLocal ||
    ((Proof.writesRegs ins.op).all (fun r => !keep.contains r) && succB ivs ins.op pc &&
      match hooks pc with
      | none => true
      | some h => okPc ivs h.stop && h.writes.all (fun r => !keep.contains r)))

/-- **A closed set of pcs** for the kept registers, checked interval by interval. -/
@[expose] def Closed (ivs : List (Nat × Nat)) (keep : List Nat) : Bool :=
  ivs.all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    closedIns ivs keep p.2 p.1

private theorem closed_at {ivs : List (Nat × Nat)} {keep : List Nat} (hc : Closed ivs keep = true)
    {pc : Nat} {ins : Instr} (hi : inIvs ivs pc = true) (hcode : kernel.code[pc]? = some ins) :
    closedIns ivs keep pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp hc _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

private theorem not_mem_keep {keep l : List Nat} (h : l.all (fun r => !keep.contains r) = true)
    {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hr] at this
  cases this

/-- One local step from a well-landed state stays well landed and keeps the kept registers. -/
theorem closed_tau {ivs : List (Nat × Nat)} {keep : List Nat} (hc : Closed ivs keep = true)
    {s s' : TState} (hp : okPc ivs s.pc = true) (hs : s.sub = 0) (ha : s.acc = [])
    (ht : Tau kernel Assumptions.all L g s s') :
    okPc ivs s'.pc = true ∧ s'.sub = 0 ∧ s'.acc = [] ∧ ∀ r ∈ keep, s'.regs r = s.regs r := by
  unfold Tau out at ht
  cases hf : s.fault with
  | some f => simp [hf] at ht
  | none =>
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs ivs s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := closed_at hc hin hcode
  simp only [closedIns, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hgd, hloc⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    refine ⟨?_, rfl, rfl, fun _ _ => rfl⟩
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · exact h
  | true =>
  simp only [hg] at ht
  by_cases hl : ins.op.isLocal = true
  · simp only [hl, ↓reduceIte] at ht
    rcases hloc with h | ⟨⟨hw, hsucc⟩, hhook⟩
    · rw [hl] at h; cases h
    cases hex : execLocalA Assumptions.all L g s ins.op with
    | error f => simp [hex] at ht
    | ok u =>
    simp only [hex, Out.tau.injEq] at ht
    subst ht
    unfold execLocalA at hex
    split at hex
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, hpc, hsub, hacc, -, hreg⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
      simp only [htab, Bool.and_eq_true] at hhook
      exact ⟨hpc ▸ hhook.1, hsub, hacc, fun r hr => hreg r (not_mem_keep hhook.2 hr)⟩
    · have fr := Ref.Softmax.localFrameOfRule hex
      refine ⟨?_, fr.sub.trans hs, fr.acc.trans ha, fun r hr => fr.regs r (not_mem_keep hw hr)⟩
      rcases fr.pc with h | h
      · rw [h]
        revert hsucc
        cases ins.op <;> simp [succB, Proof.nextPc]
      · revert hsucc h
        cases ins.op <;> simp [succB, Proof.BrxTarget]
  · simp [hl] at ht

/-- **Every local run from a well-landed state keeps the kept registers.** -/
theorem closed_run {ivs : List (Nat × Nat)} {keep : List Nat} (hc : Closed ivs keep = true)
    {s s' : TState} (hp : okPc ivs s.pc = true) (hs : s.sub = 0) (ha : s.acc = [])
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') :
    ∀ r ∈ keep, s'.regs r = s.regs r := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ => rfl
  | head h1 _ ih =>
    obtain ⟨hp', hs', ha', hk⟩ := closed_tau hc hp hs ha h1
    exact fun r hr => (ih hp' hs' ha' r hr).trans (hk r hr)

/-! ## The data step of a frame site -/

/-- **The data step of a site whose successors keep the words of the data facts.** -/
theorem data_frame {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ dF L d', p ∈ dF L d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf ins.op) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins' hat hi hc' hf hn
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, hD⟩ := hat
  have hev : EvPost t (writesOf ins'.op) u := callbackFrame_fires (hfr t ⟨hs, ha, hft⟩) hf
  rcases hev with ⟨f, hfu⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  · refine .inl fun t' hr _ p hp => ?_
    obtain ⟨hp1, hk, hw⟩ := hsub ev d' hn p hp
    have hok : okPc ivs u.pc = true := by
      rw [hupc, hpc]; exact h1
    rw [closed_run hc hok hus hua hr p.1 hk, hreg p.1 hw]
    exact hD p hp1

/-! ## Event frames of the softmax sites -/

/-- A weak scalar store of one operand through a register address. -/
@[expose] def isStore1 : Op → Bool
  | .mem a => (a.rule == some .threadAccess) && (a.locSpace?.isSome) &&
      (match a.addr.base with | .reg _ _ => true | _ => false) && (a.kind == .store) &&
      (a.sem == .weak) && (a.srcs.length == 1)
  | _ => false

/-- A full shuffle of one register without a validity predicate. -/
@[expose] def shflB (w : WarpInstr) : Bool :=
  match w.rule, w.kind, w.dsts, w.srcs, w.mask with
  | some .threadShfl, .shfl _, [some _], [_, _, _], some _ => true
  | _, _, _, _, _ => false

/-- The event kinds of the softmax sites. -/
@[expose] def evB : Op → Bool
  | .setMaxReg .. | .barSync .. | .barSyncN .. | .tcWaitLd | .tcWaitSt | .tcSt .. => true
  | .mbarWait .. => true
  | .mbarArrive _ _ _ _ cl _ _ s => !cl && s.isNone
  | .tcLd _ _ _ red => red.isNone
  | .mem a => Ref.Softmax.isLoad1 (.mem a) || isStore1 (.mem a)
  | .warp w => shflB w
  | _ => false

theorem ev_store1 {t : TState} {op : Op} (h : isStore1 op = true) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf op)) (eventTmpl Assumptions.all L g t op) := by
  cases op with
  | mem a =>
    simp only [isStore1, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hr, hl⟩, hb⟩, hk⟩, hs⟩, hn⟩ := h
    obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hl
    cases hbase : a.addr.base with
    | reg base w =>
      cases hsrc : a.srcs with
      | nil => simp [hsrc] at hn
      | cons o rest =>
        cases rest with
        | nil => exact Ref.Softmax.ev_store hr hsp hbase hk hs hsrc hp
        | cons _ _ => simp [hsrc] at hn
    | _ => simp [hbase] at hb
  | _ => simp [isStore1] at h

theorem ev_shflB {t : TState} {w : WarpInstr} (h : shflB w = true) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.warp w))) (eventTmpl Assumptions.all L g t (.warp w)) := by
  unfold shflB at h
  split at h
  · rename_i m d a b c mask hr hk hd hs hm
    exact Ref.Softmax.ev_shfl (m := m) (d := d) (a := a) (b := b) (c := c) (mask := mask)
      (by simp [warpTmpl, hr, hk, hd, hs, hm]) (by simp [writesOf, Proof.writesRegs, hd]) hp
  · cases h

/-- **The event of a softmax site** continues at the next pc with the registers outside its
writes, or faults. -/
theorem ev_of {t : TState} {op : Op} (h : evB op = true) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf op)) (eventTmpl Assumptions.all L g t op) := by
  cases op with
  | setMaxReg => exact Ref.Softmax.ev_setMaxReg hp
  | barSync => exact Ref.Softmax.ev_bar hp
  | barSyncN => exact Ref.Softmax.ev_barN hp
  | tcWaitLd => exact Ref.Softmax.ev_tcWaitLd hp
  | tcWaitSt => exact Ref.Softmax.ev_tcWaitSt hp
  | tcSt => exact Ref.Softmax.ev_tcSt hp
  | mbarWait => exact Ref.Softmax.ev_wait hp
  | mbarArrive base off tx count cl rel sc s =>
    simp only [evB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Ref.Softmax.ev_arrive hp
  | tcLd ds ta sh red =>
    simp only [evB, Option.isNone_iff_eq_none] at h
    subst h
    exact Ref.Softmax.ev_tcLd hp
  | mem a =>
    simp only [evB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Ref.Softmax.ev_load1 h hp
    · exact ev_store1 h hp
  | warp w => exact ev_shflB h hp
  | _ => simp [evB] at h

/-! ## Frame sites -/

/-- The successors' data facts are the site's, at registers the event does not write. -/
theorem hsub_of {d : D} {op : Op} (zs : List Site)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hv : ∀ ev, ∀ z ∈ zs, (record L d ev z).main d.v)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ dFS L z v, x ∈ dFS L d.c.site v)
    (hw : (zs.flatMap dKeys).all (fun r => !(writesOf op).contains r) = true) :
    ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ dF L d', p ∈ dF L d ∧ p.1 ∈ zs.flatMap dKeys ∧ p.1 ∉ writesOf op := by
  intro ev d' hn p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  have hzs := hz ev c' hc
  change p ∈ dFS L c'.site (record L d ev c'.site) at hp
  rw [dFS_congr L _ (hv ev _ hzs)] at hp
  have hk : p.1 ∈ zs.flatMap dKeys :=
    List.mem_flatMap.mpr ⟨_, hzs, by rw [← dFS_keys L _ d.v]; exact List.mem_map_of_mem hp⟩
  refine ⟨hF _ _ hzs _ hp, hk, fun hm => ?_⟩
  have := List.all_eq_true.mp hw _ hk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- **The data step of a frame site** `s` with the successor sites `zs` and the closed pcs
`ivs`. -/
theorem data_site {d : D} {s : Site} (hs : d.c.site = s) (zs : List Site)
    (ivs : List (Nat × Nat)) (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : Closed ivs (zs.flatMap dKeys) = true)
    (h1 : okPc ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : (zs.flatMap dKeys).all
      (fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hv : ∀ ev, ∀ z ∈ zs, (record L d ev z).main d.v)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ dFS L z v, x ∈ dFS L s v) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  subst hs
  exact data_frame ivs _ (Ref.Softmax.code_at hcode) (fun t hp => ev_of hev hp) hc h1
    (hsub_of zs hz hv hF hw)

/-! ## The words of the frame sites -/

/-- The sites whose events change a word of the data facts (or, for the preloads, may). -/
@[expose] def plainB : Site → Bool
  | .shfl5 | .shfl6 | .shfl12 | .waitStO | .ldO | .bar0 | .pre _ => false
  | _ => true

/-- The words of the data facts do not change at an event of a plain site. -/
theorem record_main {d : D} (ev : Event) (z : Site) (h : plainB d.c.site = true) :
    (record L d ev z).main d.v := by
  unfold record
  split <;> simp_all [Vals.main, plainB] <;> split <;> simp

/-- ... nor at a preload that does not leave the preloads. -/
theorem record_main_pre {d : D} (ev : Event) (z : Site) (j : Fin 64)
    (h : d.c.site = .pre j) (hz : ¬loopB z) : (record L d ev z).main d.v := by
  unfold record
  split <;> simp_all [Vals.main, loopB]

theorem alphaVal_m (c m mx : Value) : Lib.alphaVal c m mx 1914 = m := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

theorem alphaVal_mx (c m mx : Value) : Lib.alphaVal c m mx 1522 = mx := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

theorem alphaVal_c (c m mx : Value) : Lib.alphaVal c m mx 498 = c := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

/-- The round's facts are among those after the rescale run. -/
theorem round_sub_rs2 (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v, x ∈ rsFacts2 (rsV L v) := by
  rintro ⟨r, w⟩ hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, alphaFacts,
    Prod.mk.injEq] at hx
  rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [rsFacts2, rsV, alphaVal_c, alphaVal_m, alphaVal_mx]

/-- The round's facts are among those before the rescale run. -/
theorem round_sub_rs0 (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v, x ∈ rsFacts0 (rsV L v) := by
  rintro ⟨r, w⟩ hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, alphaFacts,
    Prod.mk.injEq] at hx
  rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [rsFacts0, rsV, alphaVal_c, alphaVal_m, alphaVal_mx]

set_option hygiene false in
/-- The data step of a frame site: the site, its successors and the closed pcs. -/
macro "vs_frame" "(" s:term "," zs:term "," S:term ")" : tactic => `(tactic| (
  apply data_site (s := $s) (zs := $zs) hs $S (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs] at h
    (try split at h) <;> first | (simp at h; done) |
      (simp only [Option.some.injEq] at h; subst h; (try split) <;>
        simp [Proof.Softmax.Control.advance, Proof.Softmax.Control.loopSite] <;>
        split_ifs <;> simp_all)
  · intro ev z hz
    first | exact record_main ev z (by rw [hs]; rfl) | simp [record, hs, Vals.main]
  · intro v z hz x hx
    simp [dFS, inRound] at hz hx ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> simp_all [dFS, inRound]))

section Frames
variable {d : D}

theorem data_setMaxReg (hs : d.c.site = .setMaxReg) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.setMaxReg, [.bar0], [])

theorem data_waitS (hs : d.c.site = .waitS) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.waitS, [.shfl4, .waitS], [(1258, 3)])

theorem data_shfl4 (hs : d.c.site = .shfl4) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.shfl4, [.ldS], [(1262, 3)])

theorem data_ldS (hs : d.c.site = .ldS) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.ldS, [.waitLd], [(1266, 32)])

theorem data_waitLd (hs : d.c.site = .waitLd) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.waitLd, [.shfl5], [(1299, 539)])

theorem data_bar22 (hs : d.c.site = .bar22) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.bar22, [.shfl7], [])

theorem data_waitO (hs : d.c.site = .waitO) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.waitO, [.bar22, .waitO], [(2240, 1)])

theorem data_shfl7 (hs : d.c.site = .shfl7) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.shfl7, [.shfl8], [(2243, 1)])

theorem data_shfl8 (hs : d.c.site = .shfl8) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.shfl8, [.shfl9], [(2245, 1)])

theorem data_shfl9 (hs : d.c.site = .shfl9) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.shfl9, [.shfl10], [(2247, 1)])

theorem data_shfl10 (hs : d.c.site = .shfl10) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.shfl10, [.store10], [(2249, 1)])

theorem data_store10 (hs : d.c.site = .store10) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.store10, [.bar23], [])

theorem data_bar23 (hs : d.c.site = .bar23) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.bar23, [.ldL], [])

theorem data_ldL (hs : d.c.site = .ldL) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.ldL, [.shfl11], [])

theorem data_shfl11 (hs : d.c.site = .shfl11) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.shfl11, [.shfl12], [(2254, 1)])

theorem data_bar24 (hs : d.c.site = .bar24) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.bar24, [.stO], [(2327, 2)])

theorem data_bar20 (hs : d.c.site = .bar20) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.bar20, [.tmemSt], [(1000, 10)])

theorem data_tmemSt (hs : d.c.site = .tmemSt) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.tmemSt, [.tmemWait], [(1009, 1)])

theorem data_tmemWait (hs : d.c.site = .tmemWait) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.tmemWait, [.bar21], [(1011, 1)])

theorem data_bar21 (hs : d.c.site = .bar21) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.bar21, [.arrive, .nxt 0, .waitS, .epilogue], [(1013, 244), (2560, 5)])

theorem data_arrive (hs : d.c.site = .arrive) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  vs_frame (.arrive, [.nxt 0, .waitS, .epilogue], [(1013, 244), (2560, 5)])

theorem data_stO (hs : d.c.site = .stO) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  apply data_site (s := .stO) (zs := [.waitStO]) hs [(2328, 1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
    subst h
    simp
  · intro ev z hz
    exact record_main ev z (by rw [hs]; rfl)
  · intro v z hz x hx
    simp only [List.mem_singleton] at hz
    subst hz
    simp only [dFS, inRound, ↓reduceIte] at hx
    exact round_sub_rs2 v x hx

theorem data_epilogue (hs : d.c.site = .epilogue) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins hat hi hc hf hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Proof.Softmax.Control.next, hs] at hnc

/-! ### The bias loads -/

/-- The code the preloads of the first block may run through (their guards may all be false). -/
@[expose] def preIvs : List (Nat × Nat) := [(680, 319), (1049, 208), (2560, 5)]

/-- The code the later blocks' loads may run through. -/
@[expose] def nxtIvs : List (Nat × Nat) := [(1124, 133)]

private theorem pre_closed : Closed preIvs [525, 498] = true := by decide +kernel
private theorem nxt_closed : Closed nxtIvs [498, 1914] = true := by decide +kernel
private theorem nxt63_closed : Closed [(1250, 7)] [498, 1914] = true := by decide +kernel

private theorem pre_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (680 + 2 * j.val)).isSome = true ∧
    evB (insAt (680 + 2 * j.val)).op = true ∧ okPc preIvs (680 + 2 * j.val + 1) = true ∧
    ([525, 498].all fun r => !(writesOf (insAt (680 + 2 * j.val)).op).contains r) = true := by
  decide +kernel

private theorem nxt_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (1124 + 2 * j.val)).isSome = true ∧
    evB (insAt (1124 + 2 * j.val)).op = true ∧ okPc nxtIvs (1124 + 2 * j.val + 1) = true ∧
    ([498, 1914].all fun r => !(writesOf (insAt (1124 + 2 * j.val)).op).contains r) = true := by
  decide +kernel

theorem data_nxt {j : Fin 64} (hs : d.c.site = .nxt j) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  obtain ⟨h1, h2, h3, h5⟩ := nxt_checks j
  by_cases h : j.val + 1 < 64
  · apply data_site (s := .nxt j) (zs := [.nxt ⟨j.val + 1, h⟩]) hs nxtIvs h1 h2 nxt_closed h3 h5
    · intro ev c' hc
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
      subst hc
      simp
    · intro ev z hz
      exact record_main ev z (by rw [hs]; rfl)
    · intro v z hz x hx
      simp [dFS, inRound] at hz hx ⊢
      subst hz
      simp_all
  · obtain rfl : j = 63 := Fin.ext (by omega)
    apply data_site (s := .nxt 63) (zs := [.waitS]) hs [(1250, 7)] h1 h2 nxt63_closed
      (by decide +kernel) h5
    · intro ev c' hc
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
      subst hc
      simp
    · intro ev z hz
      exact record_main ev z (by rw [hs]; rfl)
    · intro v z hz x hx
      simp [dFS, inRound] at hz hx ⊢
      subst hz
      simp_all

theorem data_pre {j : Fin 64} (hs : d.c.site = .pre j) (h : j.val + 1 < 64) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  obtain ⟨h1, h2, h3, h5⟩ := pre_checks j
  apply data_site (s := .pre j) (zs := [.pre ⟨j.val + 1, h⟩]) hs preIvs h1 h2 pre_closed h3 h5
  · intro ev c' hc
    simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
    subst hc
    simp
  · intro ev z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact record_main_pre ev _ j hs (by simp)
  · intro v z hz x hx
    simp [dFS] at hz hx ⊢
    subst hz
    simpa [dFS] using hx

end Frames

/-! ## Closed sets with exits

A closed set of local pcs whose local steps land in the set, on one of the event pcs `evs`, or on
an exit pc where the caller takes over. -/

/-- A pc a local step of an exit-closed set may land on. -/
@[expose] def landX (ivs : List (Nat × Nat)) (evs exits : List Nat) (pc : Nat) : Bool :=
  inIvs ivs pc || evs.contains pc || exits.contains pc

/-- The successor pc of a local instruction of an exit-closed set lands well. -/
@[expose] def succX (ivs : List (Nat × Nat)) (evs exits : List Nat) (op : Op) (pc : Nat) : Bool :=
  match op with
  | .bra target _ => landX ivs evs exits target
  | .brx .. => false
  | _ => landX ivs evs exits (pc + 1)

/-- One instruction of an exit-closed set. Guarded events may be skipped if enabled. -/
@[expose] def closedInsX (ivs : List (Nat × Nat)) (evs exits keep : List Nat) (pc : Nat)
    (ins : Instr) (guardedEvents : Bool := false) : Bool :=
  (ins.guard.isNone || landX ivs evs exits (pc + 1)) &&
    (ins.op.isLocal || guardedEvents && !ins.guard.isNone) &&
    (Proof.writesRegs ins.op).all (fun r => !keep.contains r) && succX ivs evs exits ins.op pc &&
    match hooks pc with
    | none => true
    | some h => landX ivs evs exits h.stop && h.writes.all (fun r => !keep.contains r)

/-- **An exit-closed set**: its event pcs perform events and its intervals are closed. -/
@[expose] def ClosedX (ivs : List (Nat × Nat)) (evs exits keep : List Nat)
    (guardedEvents : Bool := false) : Bool :=
  evs.all evAt && ivs.all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    closedInsX ivs evs exits keep p.2 p.1 guardedEvents

private theorem closedX_at {ivs : List (Nat × Nat)} {evs exits keep : List Nat}
    {guardedEvents : Bool} (hc : ClosedX ivs evs exits keep guardedEvents = true)
    {pc : Nat} {ins : Instr}
    (hi : inIvs ivs pc = true) (hcode : kernel.code[pc]? = some ins) :
    closedInsX ivs evs exits keep pc ins guardedEvents = true := by
  simp only [ClosedX, Bool.and_eq_true] at hc
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp hc.2 _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

/-- A plain state of the thread: no pending access and no fault. -/
abbrev PlainS (s : TState) : Prop := s.sub = 0 ∧ s.acc = [] ∧ s.fault = none

/-- One local step from a pc of the intervals. -/
theorem closedX_tau {ivs : List (Nat × Nat)} {evs exits keep : List Nat}
    {guardedEvents : Bool} (hc : ClosedX ivs evs exits keep guardedEvents = true)
    {s s' : TState} (hin : inIvs ivs s.pc = true)
    (hp : PlainS s) (ht : Tau kernel Assumptions.all L g s s') :
    landX ivs evs exits s'.pc = true ∧ PlainS s' ∧ ∀ r ∈ keep, s'.regs r = s.regs r := by
  obtain ⟨hs, ha, hf⟩ := hp
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hk := closedX_at hc hin hcode
  simp only [closedInsX, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at hk
  obtain ⟨⟨⟨⟨hgd, -⟩, hw⟩, hsucc⟩, hhook⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    refine ⟨?_, ⟨rfl, rfl, hf⟩, fun _ _ => rfl⟩
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · exact h
  | true =>
  have hl : ins.op.isLocal = true := by
    cases h : ins.op.isLocal
    · simp [hg, h] at ht
    · rfl
  simp only [hg, hl, ↓reduceIte] at ht
  cases hex : execLocalA Assumptions.all L g s ins.op with
  | error f => simp [hex] at ht
  | ok u =>
  simp only [hex, Out.tau.injEq] at ht
  subst ht
  unfold execLocalA at hex
  split at hex
  · rename_i v hv
    obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
    obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
      Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
    simp only [htab, Bool.and_eq_true] at hhook
    exact ⟨hpc ▸ hhook.1, ⟨hsub, hacc, hfu.trans hf⟩,
      fun r hr => hreg r (not_mem_keep hhook.2 hr)⟩
  · have fr := Ref.Softmax.localFrameOfRule hex
    refine ⟨?_, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩,
      fun r hr => fr.regs r (not_mem_keep hw hr)⟩
    rcases fr.pc with h | h
    · rw [h]
      revert hsucc
      cases ins.op <;> simp [succX, Proof.nextPc]
    · revert hsucc h
      cases ins.op <;> simp [succX, Proof.BrxTarget]

/-- An event pc of an exit-closed set has no local step. -/
theorem closedX_ev {ivs : List (Nat × Nat)} {evs exits keep : List Nat}
    {guardedEvents : Bool} (hc : ClosedX ivs evs exits keep guardedEvents = true)
    {s s' : TState} (he : evs.contains s.pc = true)
    (ht : Tau kernel Assumptions.all L g s s') : False := by
  simp only [ClosedX, Bool.and_eq_true] at hc
  have hev := List.all_eq_true.mp hc.1 _ (List.contains_iff_mem.mp he)
  unfold Tau out at ht
  unfold evAt at hev
  cases hf : s.fault with
  | some f => simp [hf] at ht
  | none =>
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  simp only [hcode, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hev
  simp [hf, hcode, hev.1, guardHolds, pure, Except.pure, hev.2] at ht

/-- **A local run in an exit-closed set**: it keeps the kept registers up to its end, or up to a
first exit pc. -/
theorem closedX_run {ivs : List (Nat × Nat)} {evs exits keep : List Nat}
    {guardedEvents : Bool} (hc : ClosedX ivs evs exits keep guardedEvents = true) {s s' : TState}
    (hin : (inIvs ivs s.pc || evs.contains s.pc) = true) (hp : PlainS s)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') :
    ((inIvs ivs s'.pc || evs.contains s'.pc) = true ∧ ∀ r ∈ keep, s'.regs r = s.regs r) ∨
      ∃ s1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) s1 s' ∧
        exits.contains s1.pc = true ∧ PlainS s1 ∧ ∀ r ∈ keep, s1.regs r = s.regs r := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl ⟨hin, fun _ _ => rfl⟩
  | head h1 hr ih =>
    rename_i a b
    simp only [Bool.or_eq_true] at hin
    rcases hin with hin | hin
    · obtain ⟨hl, hp', hk⟩ := closedX_tau hc hin hp h1
      simp only [landX, Bool.or_eq_true] at hl
      rcases hl with hl | hl
      · rcases ih (by simpa using hl) hp' with ⟨h2, h3⟩ | ⟨s1, h2, h3, h4, h5⟩
        · exact .inl ⟨h2, fun r hr => (h3 r hr).trans (hk r hr)⟩
        · exact .inr ⟨s1, h2, h3, h4, fun r hr => (h5 r hr).trans (hk r hr)⟩
      · exact .inr ⟨b, hr, hl, hp', hk⟩
    · exact (closedX_ev hc hin h1).elim

/-- A stop at a pc of an exit-closed set is undefined behaviour (its instructions are local). -/
theorem closedX_stop {ivs : List (Nat × Nat)} {evs exits keep : List Nat}
    (hc : ClosedX ivs evs exits keep = true) {s : TState} (hin : inIvs ivs s.pc = true)
    (hs : Stops kernel Assumptions.all L g s) :
    ∃ f, out kernel Assumptions.all L g s = .ev (.ub f) := by
  obtain ⟨m, hm⟩ := hs
  unfold out at hm ⊢
  cases hf : s.fault with
  | some f => exact ⟨f, rfl⟩
  | none =>
  cases hcode : kernel.code[s.pc]? with
  | none => exact ⟨_, rfl⟩
  | some ins =>
  have hk := closedX_at hc hin hcode
  simp only [closedInsX, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hk
  have hl : ins.op.isLocal = true := hk.1.1.1.2
  simp only [hf, hcode] at hm ⊢
  cases hg : guardHolds s ins.guard with
  | error f => exact ⟨f, by simp⟩
  | ok b =>
  cases b with
  | false => simp [hg] at hm
  | true =>
  simp only [hg, hl, ↓reduceIte] at hm ⊢
  cases hex : execLocalA Assumptions.all L g s ins.op with
  | error f => exact ⟨f, by simp⟩
  | ok u => simp [hex] at hm

/-! ## The update of the running maximum (pc 949) -/

theorem alphaVal_168 (c m mx : Value) : ∃ b, Lib.alphaVal c m mx 168 = .pred b := by
  simp [Lib.alphaVal, Function.update]

theorem mNext_eq {c m mx : Value} {b : Bool} (h : Lib.alphaVal c m mx 168 = .pred b) :
    Lib.mNext c m mx = if b then m else mx := by
  simp only [Lib.mNext, h, Ref.Vals.predOf, Ref.Vals.opndVal, alphaVal_m, alphaVal_mx]

/-- The selection of pc 949 writes the running maximum or the round's maximum, or faults. -/
theorem upd_step {s : TState} (hpc : s.pc = 949) (hf : s.fault = none) {b : Bool}
    {m mx : Value} (h168 : s.regs 168 = some (.pred b)) (h1914 : s.regs 1914 = some m)
    (h1522 : s.regs 1522 = some mx) :
    (∃ f, out kernel Assumptions.all L g s = .ev (.ub f)) ∨
      out kernel Assumptions.all L g s = .tau (PTX.next (setReg s 1914 (if b then m else mx))) := by
  have hcode : kernel.code[949]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some 1914],
      [.reg 1914, .reg 1522, .reg 168]⟩⟩ := Ref.Softmax.slook_code (by kernel_rfl)
  have hx : execLocalA Assumptions.all L g s (.int ⟨.selp, .float .f32, false, [some 1914],
      [.reg 1914, .reg 1522, .reg 168]⟩) =
      if (if b then m else mx).bytes = 4 then .ok (PTX.next (setReg s 1914 (if b then m else mx)))
      else .error .typeMismatch := by
    rw [Ref.Softmax.execLocalA_plain (by rw [hpc]; decide) rfl, execLocal_selp rfl]
    cases b <;> simp [execMove, readReg, h168, PTX.V5.Step.readValue_reg h1914,
      PTX.V5.Step.readValue_reg h1522, bind, Except.bind, pure, Except.pure] <;> split_ifs <;>
      simp_all [DType.width] <;> rfl
  rw [← hpc] at hcode
  have hl : (Op.int ⟨.selp, .float .f32, false, [some 1914],
      [.reg 1914, .reg 1522, .reg 168]⟩).isLocal = true := by decide
  by_cases hw : (if b then m else mx).bytes = 4
  · refine .inr ?_
    simp [out, hf, hcode, guardHolds, pure, Except.pure, hl, hx, hw]
  · refine .inl ⟨.typeMismatch, ?_⟩
    simp [out, hf, hcode, guardHolds, pure, Except.pure, hl, hx, hw]

/-! ## The data step of an event that leaves the round -/

/-- The loop code from the update to the barrier of pc 999. -/
private theorem upd_closed : ClosedX [(950, 49)] [999] [] [498, 1914] = true := by
  decide +kernel

/-- **The data step of an event that leaves the round** (`.shfl6`, `.shfl12`, `.waitStO`): to the
barrier of pc 999 through the update of pc 949, or to the round's next event `z`. -/
theorem data_cross (hE : Ref.Softmax.EntryRegs e L g R0) {d : D} {s z : Site}
    (hs : d.c.site = s) (ivs : List (Nat × Nat))
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : ClosedX ivs [Ref.Softmax.Site.pc z] [949] [498, 1914, 1522, 168, 507] = true)
    (h1 : inIvs ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : ([498, 1914, 1522, 168, 507].all
      fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hz999 : Ref.Softmax.Site.pc z ≠ 999)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site = .bar20 ∨ c'.site = z)
    (hsF : ∀ v, dFS L s v = [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v)
    (hzF : ∀ v, dFS L z v = [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v)
    (hv : ∀ ev, (record L d ev z).main d.v)
    (hm : ∀ ev, (record L d ev .bar20).m = Lib.mNext (scaleW L) d.v.m d.v.mx) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins hat hi hc' hf hn
  have hcC := hc'
  have hfC := hf
  have hcode' := Ref.Softmax.code_at hcode
  have hpc0 : (machine e L g R0).pc d = Ref.Softmax.Site.pc s := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]
  rw [hpc0, hcode'] at hc'
  obtain rfl := (Option.some.inj hc').symm
  have hatc := hat.1
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, hD⟩ := hat
  have hpc' : t.pc = Ref.Softmax.Site.pc s := by rw [hpc, hs]
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc s)).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) (hpc0 ▸ hf)
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr' hst => ?_
  have hnub : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr', h⟩
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  -- the control machine names the stop
  have hS := Ref.Softmax.stepAt' hE
  have hpcS : t'.pc = Ref.Softmax.Site.pc c'.site := by
    rcases (hS d.c).step _ hatc hi hcC hfC with (hx | ⟨c2, t'', hx, hl, hg⟩) | ⟨hx, -⟩
    · change Control.next e L g d.c ev = _ at hx
      rw [hnc] at hx; cases hx
    · change Control.next e L g d.c ev = _ at hx
      have := hnc.symm.trans hx
      obtain rfl := Option.some.inj (Option.some.inj this)
      have hs'' : Stops kernel Assumptions.all L g t'' := ⟨_, SiteMachine.out_eq_steps hS hg⟩
      obtain rfl := stop_unique hr' hl hst hs''
      rcases hg with ⟨ha', -⟩ | ⟨f, hub⟩
      · exact ha'.1
      · exact (hnub f hub).elim
    · change Control.next e L g d.c ev = _ at hx
      rw [hnc] at hx; cases hx
  -- the round's registers before the event
  have hF : ∀ p ∈ [(498, scaleW L), (1914, d.v.m)] ++ alphaFacts L d.v,
      t.regs p.1 = some p.2 := fun p hp => hD p (by
        change p ∈ dFS L d.c.site d.v; rw [hs, hsF]; exact hp)
  have hK : ∀ p ∈ [(498, scaleW L), (1914, d.v.m)] ++ alphaFacts L d.v,
      p.1 ∈ [498, 1914, 1522, 168, 507] := by
    intro p hp
    simp only [alphaFacts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  have hkeep : ∀ r ∈ [498, 1914, 1522, 168, 507], u.regs r = t.regs r :=
    fun r hr => hreg r (by have := List.all_eq_true.mp hw r hr; simpa using this)
  have hinu : (inIvs ivs u.pc || [Ref.Softmax.Site.pc z].contains u.pc) = true := by
    rw [hupc, hpc', h1]; rfl
  have h999 : Ref.Softmax.Site.pc .bar20 = 999 := rfl
  intro p hp
  change p ∈ dFS L c'.site (record L d ev c'.site) at hp
  rcases closedX_run hc hinu ⟨hus, hua, hfu⟩ hr' with ⟨hin', hk⟩ | ⟨s1, hr1, hx1, hp1, hk1⟩
  · -- the stop is the round's next event
    have hz' : t'.pc = Ref.Softmax.Site.pc z := by
      simp only [Bool.or_eq_true, List.contains_cons, List.contains_nil, Bool.or_false,
        beq_iff_eq] at hin'
      rcases hin' with h | h
      · obtain ⟨f, hf'⟩ := closedX_stop hc h hst
        exact (hnub f hf').elim
      · exact h
    have hcz : c'.site = z := by
      rcases hz ev c' hnc with h | h
      · rw [h, h999] at hpcS
        exact absurd (hz'.symm.trans hpcS) hz999
      · exact h
    rw [hcz, dFS_congr L z (hv ev), hzF] at hp
    rw [hk p.1 (hK p hp), hkeep p.1 (hK p hp)]
    exact hF p hp
  · -- the stop is the barrier after the update
    have hs1 : s1.pc = 949 := by simpa using hx1
    have g498 : s1.regs 498 = some (scaleW L) := by
      rw [hk1 498 (by simp), hkeep 498 (by simp)]; exact hF (498, scaleW L) (by simp)
    have g1914 : s1.regs 1914 = some d.v.m := by
      rw [hk1 1914 (by simp), hkeep 1914 (by simp)]; exact hF (1914, d.v.m) (by simp)
    have g1522 : s1.regs 1522 = some d.v.mx := by
      rw [hk1 1522 (by simp), hkeep 1522 (by simp)]
      exact hF (1522, d.v.mx) (by simp [alphaFacts])
    obtain ⟨b, hb⟩ := alphaVal_168 (scaleW L) d.v.m d.v.mx
    have g168 : s1.regs 168 = some (.pred b) := by
      rw [hk1 168 (by simp), hkeep 168 (by simp), ← hb]
      exact hF (168, Lib.alphaVal (scaleW L) d.v.m d.v.mx 168)
        (by unfold alphaFacts; exact List.mem_append_right _ (.tail _ (.head _)))
    rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨x, hx, hrx⟩
    · rcases upd_step hs1 hp1.2.2 g168 g1914 g1522 with ⟨f, hub⟩ | htau
      · exact (hnub f hub).elim
      · obtain ⟨m', hm'⟩ := hst
        rw [htau] at hm'; cases hm'
    rcases upd_step hs1 hp1.2.2 g168 g1914 g1522 with ⟨f, hub⟩ | htau
    · unfold Tau at hx; rw [hub] at hx; cases hx
    unfold Tau at hx
    rw [htau] at hx
    obtain rfl := Out.tau.inj hx
    have hx950 : (inIvs [(950, 49)] (PTX.next (setReg s1 1914 (if b then d.v.m else d.v.mx))).pc ||
        [999].contains (PTX.next (setReg s1 1914 (if b then d.v.m else d.v.mx))).pc) = true := by
      simp [PTX.next, setReg, hs1, inIvs]
    rcases closedX_run upd_closed hx950 ⟨hp1.1, hp1.2.1, hp1.2.2⟩ hrx with
      ⟨hin', hk2⟩ | ⟨_, _, hx2, _⟩
    · have hz' : t'.pc = 999 := by
        simp only [Bool.or_eq_true, List.contains_cons, List.contains_nil, Bool.or_false,
          beq_iff_eq] at hin'
        rcases hin' with h | h
        · obtain ⟨f, hf'⟩ := closedX_stop upd_closed h hst
          exact (hnub f hf').elim
        · exact h
      have hcb : c'.site = .bar20 := by
        rcases hz ev c' hnc with h | h
        · exact h
        · rw [h] at hpcS
          exact absurd (hpcS.symm.trans hz') hz999
      rw [hcb] at hp
      simp only [dFS, inRound, Bool.false_eq_true, ↓reduceIte, List.append_nil, hm ev,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [hk2 498 (by simp)]
        simpa [PTX.next, setReg] using g498
      · rw [hk2 1914 (by simp), mNext_eq hb]
        simp [PTX.next, setReg]
    · simp at hx2

theorem data_shfl6 (hE : Ref.Softmax.EntryRegs e L g R0) {d : D} (hs : d.c.site = .shfl6) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  refine data_cross hE (z := .waitO) hs [(2235, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) ?_ (fun _ => rfl)
    (fun _ => rfl) ?_ ?_
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
    subst h
    split <;> simp
  · intro ev; simp [record, hs, Vals.main]
  · intro ev; simp [record, hs]

theorem data_shfl12 (hE : Ref.Softmax.EntryRegs e L g R0) {d : D} (hs : d.c.site = .shfl12) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  refine data_cross hE (z := .ldO) hs [(2256, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) ?_ (fun _ => rfl)
    (fun _ => rfl) ?_ ?_
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split <;> simp
    · cases h
  · intro ev; simp [record, hs, Vals.main]
  · intro ev; simp [record, hs]

theorem data_waitStO (hE : Ref.Softmax.EntryRegs e L g R0) {d : D} (hs : d.c.site = .waitStO) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  refine data_cross hE (z := .waitO) hs [(2330, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) ?_ (fun _ => rfl)
    (fun _ => rfl) ?_ ?_
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
    subst h
    simp
  · intro ev; simp [record, hs, Vals.main]
  · intro ev; simp [record, hs]

/-! ## The accumulator load (pc 2260) -/

theorem setRegs_range' (t : TState) : ∀ (a n : Nat) (vs : List Value), vs.length = n →
    ∀ i < n, (setRegs t (List.range' a n) vs).regs (a + i) = vs[i]? := by
  intro a n
  induction n generalizing t a with
  | zero => intro vs _ i hi; omega
  | succ n ih =>
    intro vs hl i hi
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [List.range'_succ]
      simp only [setRegs]
      cases i with
      | zero =>
        rw [setRegs_regs_of_not_mem (by simp [List.mem_range'_1])]
        simp [setReg]
      | succ i =>
        have := ih (setReg t a v) (a + 1) vs hl i (by omega)
        rw [show a + (i + 1) = a + 1 + i by omega, this]
        simp

/-- A state at an event pc has no local step. -/
theorem no_tau_ev {s s' : TState} (he : evAt s.pc = true)
    (ht : Tau kernel Assumptions.all L g s s') : False := by
  unfold Tau out at ht
  unfold evAt at he
  cases hf : s.fault with
  | some f => simp [hf] at ht
  | none =>
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  simp only [hcode, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
    Bool.not_true] at he
  simp [hf, hcode, he.1, guardHolds, pure, Except.pure, he.2] at ht

/-- The only stop after a state at an event pc is the state itself. -/
theorem run_ev {s s' : TState} (he : evAt s.pc = true)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') : s' = s := by
  rcases Relation.ReflTransGen.cases_head ht with rfl | ⟨x, hx, -⟩
  · rfl
  · exact (no_tau_ev he hx).elim

/-! ## Score pairs between the score load and its wait -/

private abbrev pairMove (i : Nat) : Op :=
  .move ⟨.pack, .int .b 64, [some (2447 + i)], [.reg (876 + 2 * i), .reg (876 + 2 * i + 1)]⟩

private theorem pairCode : ∀ i : Fin 32, kernel.code[1266 + i.val]? =
    some ⟨none, pairMove (31 - i.val)⟩ := by
  intro i
  fin_cases i <;> kernel_rfl

private theorem pairNoSegment : ∀ i : Fin 32,
    Assumptions.emuSites.contains (1266 + i.val) = false := by
  intro i
  fin_cases i <;> decide

private def LoadedScores (words : List Value) (R : Nat → Option Value) : Prop :=
  ∀ i < 64, R (876 + i) = some (words.getD i (b32 0))

private def JoinedScores (words : List Value) (n : Nat) (R : Nat → Option Value) : Prop :=
  ∀ i < 32, 32 - n ≤ i → R (2447 + i) =
    some (joinValue (words.getD (2 * i) (b32 0)) (words.getD (2 * i + 1) (b32 0)))

private theorem pair_step (words : List Value) (i : Nat) (hi : i < 32) :
    Ref.Softmax.Seg L g (1266 + i) (1266 + (i + 1))
      (fun R => LoadedScores words R ∧ JoinedScores words i R)
      (fun R => LoadedScores words R ∧ JoinedScores words (i + 1) R) := by
  change Ref.Softmax.Seg L g (1266 + i) (1266 + i + 1) _ _
  apply Ref.Softmax.seg_one (pairCode ⟨i, hi⟩) rfl
  let j := 31 - i
  rintro t hpc hsub hacc hf ⟨hI, hO⟩
  let x := words.getD (2 * j) (b32 0)
  let y := words.getD (2 * j + 1) (b32 0)
  have hx : t.regs (876 + 2 * j) = some x := hI _ (by dsimp [j]; omega)
  have hy : t.regs (876 + 2 * j + 1) = some y := by
    simpa only [Nat.add_assoc] using hI (2 * j + 1) (by dsimp [j]; omega)
  have he := Ref.Softmax.execLocalA_plain (L := L) (g := g) (op := pairMove j)
    (t := t) (by rw [hpc]; exact pairNoSegment ⟨i, hi⟩) rfl
  have hexec : execLocalA Assumptions.all L g t (pairMove j) =
      if x.bytes = 4 ∧ y.bytes = 4 then .ok (PTX.next (setReg t (2447 + j) (joinValue x y)))
      else .error .typeMismatch := by
    rw [he]
    by_cases hb : x.bytes = 4 ∧ y.bytes = 4 <;>
      simp [pairMove, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue,
        readReg, hx, hy, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw, hb]
  by_cases h : x.bytes = 4 ∧ y.bytes = 4
  · right
    refine ⟨PTX.next (setReg t (2447 + j) (joinValue x y)), hexec.trans (ite_eq_left h),
      by simp [PTX.next, setReg, hpc], hsub, hacc, hf, ?_, ?_⟩
    · intro k hk
      have hne : 876 + k ≠ 2447 + j := by omega
      simpa [PTX.next, setReg, Function.update_of_ne hne] using hI k hk
    · intro k hk hk'
      by_cases hkj : k = j
      · subst k
        simp [PTX.next, setReg, x, y]
      · have hne : 2447 + k ≠ 2447 + j := by omega
        have hk'' : 32 - i ≤ k := by dsimp [j] at hkj; omega
        simpa [PTX.next, setReg, Function.update_of_ne hne] using hO k hk hk''
  · exact .inl ⟨.typeMismatch, hexec.trans (ite_eq_right h)⟩

private theorem pair_run (words : List Value) (n : Nat) (hn : n ≤ 32) :
    Ref.Softmax.Seg L g 1266 (1266 + n) (LoadedScores words)
      (fun R => LoadedScores words R ∧ JoinedScores words n R) := by
  induction n with
  | zero => exact Ref.Softmax.Seg.refl fun _ h => ⟨h, fun i hi hlo => by omega⟩
  | succ n ih => exact (ih (by omega)).comp (pair_step words n (by omega))

private theorem next_waitLd {d c' : Softmax.Control.D} {ev : Event}
    (h : Control.next e L g d ev = some (some c')) (hc : c'.site = .waitLd) :
    d.site = .ldS := by
  have hloop : ∀ t i, Control.loopSite e t i ≠ .waitLd := by
    intro t i
    unfold Control.loopSite
    split <;> first | decide | (split <;> decide)
  cases hs : d.site <;> simp only [Control.next, hs] at h <;> (try split at h) <;>
    try (simp at h; done)
  all_goals
    simp only [Option.some.injEq] at h
    subst c'
    try (simp at hc ⊢; done)
  all_goals
    exfalso
    revert hc
    simp only [Control.advance]
    (try split_ifs) <;> simp [hloop]

/-- The shuffle of pc 1838 follows only the wait of the score load. -/
theorem next_shfl5 {d c' : Softmax.Control.D} {ev : Event}
    (h : Control.next e L g d ev = some (some c')) (hc : c'.site = .shfl5) :
    d.site = .waitLd := by
  have hloop : ∀ t i, Control.loopSite e t i ≠ .shfl5 := by
    intro t i
    unfold Control.loopSite
    split <;> first | decide | (split <;> decide)
  cases hs : d.site <;> simp only [Control.next, hs] at h <;> (try split at h) <;>
    try (simp at h; done)
  all_goals
    simp only [Option.some.injEq] at h
    subst c'
    try (simp at hc ⊢; done)
  all_goals
    exfalso
    revert hc
    simp only [Control.advance]
    (try split_ifs) <;> simp [hloop]

/-- At the wait, each score pair is the join of the two recorded words of the load. -/
theorem scorePairs_after {d d' : D} {t u : TState} {ev : Event} {ins : Instr}
    (ht : t.pc = Ref.Softmax.Site.pc d.c.site) (hplain : PlainS t)
    (hc : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) ev (some u))
    (hn : succ e L g d ev = some (some d')) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → ScorePairs d' t'.regs) ∨
    PTX.V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  by_cases hsite : c'.site = .waitLd
  · have hs := next_waitLd hnc hsite
    have hp : Ref.Softmax.Site.pc d.c.site = 1265 := by
      rw [hs]
      rfl
    have hcode : kernel.code[1265]? =
        some ⟨none, .tcLd (List.range' 876 64) 1676 (.s16x32bx2 64) none⟩ := by
      kernel_rfl
    rw [hp, hcode] at hc
    obtain rfl := Option.some.inj hc.symm
    rw [hp] at hf
    obtain ⟨a, words, hlen, rfl, rfl⟩ := PTX.V5.Core.fires_tcLd (fun _ h => by cases h) hf
      (Ref.Softmax.no_tcLdWait t.pc)
    simp only [List.length_range'] at hlen
    have hpc : t.pc = 1265 := ht.trans hp
    let u := setRegs (PTX.next t) (List.range' 876 64) words
    have hu : u.pc = 1266 := by rw [setRegs_pc]; simp [PTX.next, hpc]
    have hI : LoadedScores words u.regs := by
      intro i hi
      rw [setRegs_range' _ 876 64 words hlen i hi]
      simp [List.getD_eq_getElem?_getD, show i < words.length by omega]
    have plain : PlainS u := by
      have keep (s : TState) (ds : List Nat) (vs : List Value) (h : PlainS s) :
          PlainS (setRegs s ds vs) := by
        induction ds generalizing s vs with
        | nil => exact h
        | cons r ds ih =>
          cases vs with
          | nil => exact h
          | cons v vs => exact ih _ _ h
      exact keep _ _ _ hplain
    obtain ⟨x, hx, ⟨hxpc, -, -, hxf, -, hout⟩ | ⟨f, hUb⟩⟩ :=
      pair_run (L := L) (g := g) words 32 (by decide) u hu
        plain.1 plain.2.1 plain.2.2 hI
    · have hstop : Stops kernel Assumptions.all L g x := by
        have hcode' : kernel.code[x.pc]? = some ⟨none, .tcWaitLd⟩ := by
          rw [hxpc]
          kernel_rfl
        refine ⟨eventTmpl Assumptions.all L g x .tcWaitLd, ?_⟩
        simp [out, hcode', hxf, guardHolds, pure, Except.pure, Op.isLocal]
      refine .inl fun t' hr ht' _ i hi => ?_
      obtain rfl := stop_unique hr hx ht' hstop
      simpa only [record, hs] using hout i hi (Nat.zero_le i)
    · exact .inr ⟨x, f, hx, hUb⟩
  · exact .inl fun _ _ _ hs => (hsite hs).elim

theorem scorePairs_step (d : D) :
    SiteMachine.Over.DataStep (machine e L g R0) (fun d t => ScorePairs d t.regs) d := by
  intro t ev u d' ins hat _ hc hf hn
  exact scorePairs_after ((machine e L g R0).atD_pc hat)
    ⟨hat.1.2.1, hat.1.2.2.1, hat.1.2.2.2.1⟩ hc hf hn

/-- **The data step of the accumulator load**: its 64 words are in registers 1547 to 1610. -/
theorem data_ldO {d : D} (hs : d.c.site = .ldO) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins hat hi hc hf hn
  have hpc0 : (machine e L g R0).pc d = 2260 := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]; rfl
  have hcode : kernel.code[2260]? = some ⟨none, .tcLd (List.range' 1547 64) 1611
      (.s16x32bx2 64) none⟩ := Ref.Softmax.slook_code (by kernel_rfl)
  rw [hpc0, hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  rw [hpc0] at hf
  obtain ⟨a, vals, hl, rfl, rfl⟩ := PTX.V5.Core.fires_tcLd (fun _ h => by cases h) hf
    (Ref.Softmax.no_tcLdWait t.pc)
  simp only [List.length_range'] at hl
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  obtain ⟨⟨hpc, -, -, hft, -⟩, hD⟩ := hat
  have hpc' : t.pc = 2260 := by rw [hpc, hs]; rfl
  refine .inl fun t' hr _ p hp => ?_
  have h2261 : evAt 2261 = true := by decide +kernel
  obtain rfl := run_ev (by rw [setRegs_pc]; simpa [PTX.next, hpc'] using h2261) hr
  have hF : ∀ p ∈ [(498, scaleW L), (1914, d.v.m)] ++ alphaFacts L d.v,
      t.regs p.1 = some p.2 := fun p hp => hD p (by
        change p ∈ dFS L d.c.site d.v; rw [hs]; exact hp)
  change p ∈ rsFacts0 (rsV L (record L d _ .waitLdO)) at hp
  simp only [record, hs] at hp
  simp only [rsFacts0, List.mem_map, List.mem_append, List.mem_cons, List.mem_range,
    List.not_mem_nil, or_false] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have keep : ∀ q, q < 1547 ∨ 1611 ≤ q →
      (setRegs (PTX.next t) (List.range' 1547 64) vals).regs q = t.regs q := by
    intro q hq
    rw [setRegs_regs_of_not_mem (by simp [List.mem_range'_1]; omega)]
    rfl
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
  · rw [keep _ (by omega)]
    have h := hF (168, Lib.alphaVal (scaleW L) d.v.m d.v.mx 168)
      (by unfold alphaFacts; exact List.mem_append_right _ (.tail _ (.head _)))
    simpa [rsV] using h
  · rw [keep _ (by omega)]
    simpa [rsV, alphaVal_c] using hF (498, scaleW L) (by simp)
  · rw [keep _ (by omega)]
    have h := hF (507, Lib.alphaVal (scaleW L) d.v.m d.v.mx 507)
      (by unfold alphaFacts; exact List.mem_append_right _ (.tail _ (.tail _ (.head _))))
    simpa [rsV] using h
  · rw [keep _ (by omega)]
    simpa [rsV, alphaVal_mx] using hF (1522, d.v.mx) (by simp [alphaFacts])
  · rw [setRegs_range' _ 1547 64 vals hl i hi]
    have h1 : ¬ (1611 ≤ 1547 + i) := by omega
    simp [rsV, h1, List.getD_eq_getElem?_getD, show i < vals.length by omega]
  · rw [keep _ (by omega)]
    simpa [rsV, alphaVal_m] using hF (1914, d.v.m) (by simp)

/-! ## The last preload (pc 806): the running maximum starts at `-inf` (pc 945) -/

/-- A continuing weak load of the first block's bias reads bytes. -/
theorem load_rd {t u : TState} {pc : Nat} {a : MemAccess} {e : Event}
    (h : Ref.Softmax.isLoad1 (.mem a) = true) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ := by
  simp only [Ref.Softmax.isLoad1, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hr, hl⟩, hb⟩, hk⟩, hs⟩, -⟩ := h
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hl
  cases hbase : a.addr.base with
  | reg base w =>
    simp only [eventTmpl, memTmpl_direct_weakLoad hr hsp hbase hk hs, loadTmpl, hnc,
      Bool.false_eq_true, ↓reduceIte] at hf
    split at hf
    · exact absurd hf.2 (by simp)
    · obtain ⟨bs, -, rfl, -⟩ := hf
      exact ⟨_, bs, rfl⟩
  | _ => simp [hbase] at hb

/-- The start of the running maximum (pc 945). -/
theorem init_step {s : TState} (hpc : s.pc = 945) (hf : s.fault = none) :
    out kernel Assumptions.all L g s = .tau (PTX.next (setReg s 1914 (b32 4286578688))) := by
  have hcode : kernel.code[945]? = some ⟨none, .move ⟨.scalar, .int .b 32, [some 1914],
      [.f32imm 4286578688]⟩⟩ := Ref.Softmax.slook_code (by kernel_rfl)
  have hx : execLocalA Assumptions.all L g s
      (.move ⟨.scalar, .int .b 32, [some 1914], [.f32imm 4286578688]⟩) =
      .ok (PTX.next (setReg s 1914 (b32 4286578688))) := by
    rw [Ref.Softmax.execLocalA_plain (by rw [hpc]; decide) rfl]
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, b32, pure, Except.pure, bind,
      Except.bind]
    rfl
  have hl : (Op.move ⟨.scalar, .int .b 32, [some 1914], [.f32imm 4286578688]⟩).isLocal = true := by
    decide
  rw [← hpc] at hcode
  simp [out, hf, hcode, guardHolds, pure, Except.pure, hl, hx]

private theorem pre63_closed : ClosedX [(807, 138)] [] [945] [525, 498] = true := by
  decide +kernel

private theorem loop_closed : Closed [(946, 3), (1049, 208), (2560, 5)] [498, 1914] = true := by
  decide +kernel

private theorem pre63_facts : (Ref.Softmax.slook 806).isSome = true ∧ evB (insAt 806).op = true ∧
    ([525, 498].all fun r => !(writesOf (insAt 806).op).contains r) = true ∧
    ∃ a, (insAt 806).op = .mem a ∧ Ref.Softmax.isLoad1 (.mem a) = true ∧ a.nc = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hm : (match (insAt 806).op with
      | .mem a => Ref.Softmax.isLoad1 (.mem a) && !a.nc
      | _ => false) = true := by decide +kernel
  revert hm
  cases (insAt 806).op with
  | mem a =>
    intro hm
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hm
    exact ⟨a, rfl, hm.1, hm.2⟩
  | _ => intro hm; exact absurd hm (by simp)

/-- **The data step of the last preload**: the loop starts with the scale word and `-inf`. -/
theorem data_pre63 {d : D} (hs : d.c.site = .pre 63) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  obtain ⟨hcode, hev, hw, a, hop, hld, hnc⟩ := pre63_facts
  intro t ev u d' ins hat hi hc hf hn
  have hpc0 : (machine e L g R0).pc d = 806 := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]; rfl
  rw [hpc0, Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  rw [hpc0] at hf
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, hD⟩ := hat
  have hpc' : t.pc = 806 := by rw [hpc, hs]; rfl
  obtain ⟨acc, bs, rfl⟩ := load_rd hld hnc (hop ▸ hf)
  have hev' : EvPost t (writesOf (insAt 806).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr' hst p hp => ?_
  have hnub : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr', h⟩
  obtain ⟨c', hnc', rfl⟩ := succ_inv hn
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc'
  subst hnc'
  have hloop : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
    simp only [loopB, Proof.Softmax.Control.loopSite]
    split_ifs <;> simp
  change p ∈ dFS L _ (record L d _ _) at hp
  generalize Proof.Softmax.Control.loopSite e (g % L.block) d.c.i = z at hloop hp
  have hm : (record L d ⟨806, .rd acc bs⟩ z).m = b32 4286578688 := by
    simp [record, hs, hloop]
  let maxReg := ((writesOf (insAt 945).op)[0]?).getD 0
  have hmax : maxReg = 1914 := by kernel_rfl
  have hp' : p ∈ [(498, scaleW L), (maxReg, b32 4286578688)] := by
    rw [hmax]
    rcases hloop with rfl | rfl | rfl <;> simp [dFS, inRound, hm] at hp ⊢ <;> exact hp
  rw [hmax] at hp'
  have g498 : u.regs 498 = some (scaleW L) := by
    rw [hreg 498 (by have := List.all_eq_true.mp hw 498 (by simp); simpa using this)]
    exact hD (498, scaleW L) (by change _ ∈ dFS L d.c.site d.v; rw [hs]; simp [dFS])
  have hin : (inIvs [(807, 138)] u.pc || ([] : List Nat).contains u.pc) = true := by
    rw [hupc, hpc']; rfl
  rcases closedX_run pre63_closed hin ⟨hus, hua, hfu⟩ hr' with ⟨hin', -⟩ |
    ⟨s1, hr1, hx1, hp1, hk1⟩
  · simp only [List.contains_nil, Bool.or_false] at hin'
    obtain ⟨f, hf'⟩ := closedX_stop pre63_closed hin' hst
    exact (hnub f hf').elim
  have hs1 : s1.pc = 945 := by simpa using hx1
  have htau := init_step (L := L) (g := g) hs1 hp1.2.2
  rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨x, hx, hrx⟩
  · obtain ⟨m', hm'⟩ := hst
    rw [htau] at hm'; cases hm'
  unfold Tau at hx
  rw [htau] at hx
  obtain rfl := Out.tau.inj hx
  have hk2 := closed_run (s := PTX.next (setReg s1 1914 (b32 4286578688))) loop_closed
    (by show okPc _ (s1.pc + 1) = true; rw [hs1]; decide +kernel) hp1.1 hp1.2.1 hrx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl
  · rw [hk2 498 (by simp)]
    simpa [PTX.next, setReg, hk1 498 (by simp)] using g498
  · rw [hk2 1914 (by simp)]
    simp [PTX.next, setReg]

/-! ## The scale word (pc 601) -/

abbrev mulInstr (dst : Nat) (a b : Opnd) : FloatInstr :=
  { Ref.Vals.mulI false with dsts := [some dst], srcs := [a, b] }

theorem mul_exec {t : TState} {dst : Nat} {a b : Opnd} {va vb : Value}
    (hpc : t.pc = 601 ∨ t.pc = 1843 ∨ 2262 ≤ t.pc ∧ t.pc < 2326)
    (ha : readValue L g t 32 a = .ok va) (hb : readValue L g t 32 b = .ok vb)
    (haI : Assumption.readERealOpnd t .f32 a = Assumption.readEReal .f32 va)
    (hbI : Assumption.readERealOpnd t .f32 b = Assumption.readEReal .f32 vb) :
    execLocalA Assumptions.all L g t (.float (mulInstr dst a b)) =
      (Ref.Vals.mulE false va vb).map fun v => PTX.next (setReg t dst v) := by
  let f := mulInstr dst a b
  let mv := Ref.Vals.idealMul va vb
  have hi : Assumption.execIdealFloat L g t (.float f) =
      mv.map (Except.map fun v => PTX.next (setReg t dst v)) := by
    unfold mv Ref.Vals.idealMul Assumption.execIdealFloat
    simp only [f, haI, hbI, PTX.V5.Step.bindRead_map, Option.map_map]
    rfl
  have hclean : Assumptions.emuSites.contains t.pc = false ∧ t.pc ∉ Assumptions.lg2Sites ∧
      t.pc ∉ Assumptions.divFullSites ∧ t.pc ∉ Assumptions.negSites := by
    rcases hpc with h | h | h
    · rw [h]
      decide
    · rw [h]
      decide
    · obtain ⟨hl, hh⟩ := h
      let i : Fin 64 := ⟨t.pc - 2262, by omega⟩
      have ht : t.pc = 2262 + i.val := by dsimp [i]; omega
      rw [ht]
      exact (by decide : ∀ j : Fin 64,
        Assumptions.emuSites.contains (2262 + j.val) = false ∧
          2262 + j.val ∉ Assumptions.lg2Sites ∧ 2262 + j.val ∉ Assumptions.divFullSites ∧
          2262 + j.val ∉ Assumptions.negSites) i
  obtain ⟨hs, n1, n2, n3⟩ := hclean
  change execLocalA Assumptions.all L g t (.float f) = _
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hs)]
  unfold execLocalRule
  have hform : Assumption.FloatForm.ofOp (.float f) = some (.mul .f32) := rfl
  have happ : Assumption.ApproxForm.ofOp (.float f) = none := rfl
  unfold Ref.Vals.mulE
  cases hm : mv with
  | some r =>
    change Ref.Vals.idealMul _ _ = some r at hm
    simp [Assumptions.all, Assumptions.idealArith, Assumption.idealReal,
      hform, hi, show mv = some r from hm, hm]
  | none =>
    change Ref.Vals.idealMul _ _ = none at hm
    simp only [hm]
    have hnone : (Assumptions.all.findSome? fun a => a.localRule L g t (.float f)) = none := by
      have r1 : (Assumptions.swExp2 kernel).localRule L g t (.float f) = none := rfl
      have r2 : Assumptions.commitOrder.localRule L g t (.float f) = none := rfl
      have r3 : Assumptions.pollAgree.localRule L g t (.float f) = none := rfl
      have r4 : Assumptions.setMaxNRegSync.localRule L g t (.float f) = none := rfl
      have r5 : Assumptions.inputReadOnly.localRule L g t (.float f) = none := rfl
      simp [Assumptions.all, List.findSome?, Assumptions.idealArith, Assumption.idealReal,
        hform, hi, show mv = none from hm, Assumptions.approx, Assumption.approxExact, happ,
        f, Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact,
        Assumptions.bf16Exact, n1, n2, n3, r1, r2, r3, r4, r5]
    rw [hnone, V5.Cert.execLocal_float rfl]
    simp [execFloat, f, Ref.Vals.mulI, Ref.Vals.ty1, Ref.Vals.coreFloat,
      boolCombine, FloatFmt.bytes, ha, hb, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ va 0) <;>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ vb 0) <;> rfl

private abbrev scaleInstr : FloatInstr := mulInstr 498 (.reg 525) (.f32imm 1069066811)

private theorem scale_code : kernel.code[601]? = some ⟨none, .float scaleInstr⟩ := by
  kernel_rfl

private theorem scale_exec {t : TState} (hpc : t.pc = 601)
    (h525 : t.regs 525 = some (scaleVal L)) :
    execLocalA Assumptions.all L g t (.float scaleInstr) =
      (Ref.Vals.mulE false (scaleVal L) (b32 1069066811)).map
        fun v => PTX.next (setReg t 498 v) :=
  mul_exec (.inl hpc) (V5.Step.readValue_reg h525) rfl (V5.Step.readERealOpnd_reg h525) rfl

private theorem scale_prefix : ClosedX [(576, 25)] [] [601] [525] = true := by
  decide +kernel

private theorem scale_tail :
    Closed [(602, 397), (1049, 208), (2560, 5)] [525, 498] = true := by
  decide +kernel

private theorem init_prefix : ClosedX [(602, 343)] [] [945] [498] true = true := by
  decide +kernel

private theorem run_after_tau {s u t : TState} (hs : out kernel Assumptions.all L g s = .tau u)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s t)
    (ht : Stops kernel Assumptions.all L g t) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨s', hs', hr'⟩
  · obtain ⟨k, hk⟩ := ht
    rw [hs] at hk
    cases hk
  · unfold Tau at hs'
    rw [hs] at hs'
    obtain rfl := Out.tau.inj hs'
    exact hr'

private theorem sum_init_code : kernel.code[944]? =
    some ⟨none, .move ⟨.scalar, .int .b 32, [some 1915], [.f32imm 0]⟩⟩ :=
  Ref.Softmax.slook_code (pc := 944) (by kernel_rfl)

/-- The local run from the entry barrier or last preload initializes the sum at pc 944. -/
theorem sum_zero_after_start {u t : TState} (hstart : u.pc = 576 ∨ u.pc = 807)
    (hp : PlainS u) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t)
    (hpc : 944 < t.pc) : t.regs 1915 = some (b32 0) := by
  have hprefix : ClosedX [(576, 368)] [] [944] [] true = true := by decide +kernel
  have htail : Closed [(945, 4), (1049, 208), (2560, 5)] [1915] = true := by decide +kernel
  have hin : (inIvs [(576, 368)] u.pc || ([] : List Nat).contains u.pc) = true := by
    rcases hstart with h | h <;> rw [h] <;> decide
  rcases closedX_run hprefix hin hp hr with ⟨h, -⟩ | ⟨s, hrun, h944, hplain, -⟩
  · simp [inIvs] at h
    omega
  have hs : s.pc = 944 := by simpa using h944
  have hcode : kernel.code[s.pc]? =
      some ⟨none, .move ⟨.scalar, .int .b 32, [some 1915], [.f32imm 0]⟩⟩ := hs ▸ sum_init_code
  have hex : execLocalA Assumptions.all L g s
      (.move ⟨.scalar, .int .b 32, [some 1915], [.f32imm 0]⟩) =
        .ok (PTX.next (setReg s 1915 (b32 0))) := by
    rw [Ref.Softmax.execLocalA_plain (by rw [hs]; decide) rfl]
    rfl
  have htau : Tau kernel Assumptions.all L g s (PTX.next (setReg s 1915 (b32 0))) := by
    simp [Tau, out, hplain.2.2, hcode, guardHolds, pure, Except.pure, Op.isLocal, hex]
    rfl
  rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨x, hx, hrx⟩
  · omega
  have hab := Out.tau.inj (hx.symm.trans htau)
  subst x
  have hu : okPc [(945, 4), (1049, 208), (2560, 5)]
      (PTX.next (setReg s 1915 (b32 0))).pc = true := by
    simp only [PTX.next, setReg, hs]
    decide
  have hk := closed_run htail hu hplain.1 hplain.2.1 hrx
  simpa [PTX.next, setReg] using hk 1915 (by simp)

/-- The continuing entry barrier and final preload both lead to the sum initializer. -/
theorem sum_zero_on_empty_exit {s u t : TState} {e : Event} {ins : Instr}
    (hs : s.pc = 575 ∨ s.pc = 806) (hp : PlainS s)
    (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g s ins.op) e (some u))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (hpc : t.pc = 2562)
    (ht : t.fault = none) : t.regs 1915 = some (b32 0) := by
  rcases hs with h575 | h806
  · rw [h575, (show kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩ from
      Cert.Shard1.code_bar_19)] at hc
    obtain rfl := Option.some.inj hc
    have hu : u = PTX.next s := Option.some.inj hf.2
    subst u
    have hstart : (PTX.next s).pc = 576 := by simp [PTX.next, h575]
    exact sum_zero_after_start (.inl hstart) hp hr (by omega)
  · obtain ⟨hcode, hev, -, -, -, -, -⟩ := pre63_facts
    rw [h806, Ref.Softmax.code_at hcode] at hc
    obtain rfl := Option.some.inj hc
    have hpost : EvPost s (writesOf (insAt 806).op) u :=
      callbackFrame_fires (ev_of hev hp) hf
    rcases hpost with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, -⟩
    · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
      · rw [hfu] at ht
        cases ht
      · simp [Tau, out, hfu] at hx
    · have hstart : u.pc = 807 := by rw [hupc, h806]
      exact sum_zero_after_start (.inr hstart) ⟨hus, hua, hfu⟩ hr (by omega)

theorem control_stop_pc (hE : Ref.Softmax.EntryRegs e L g R0) {d c' : Control.D}
    {t u t' : TState} {ev : Event} {ins : Instr}
    (ha : Ref.Softmax.AtD e L g R0 d t) (hi : Control.Inv e (g % L.block) d)
    (hc : kernel.code[Ref.Softmax.Site.pc d.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) ev (some u))
    (hn : Control.next e L g d ev = some (some c'))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (ht : Stops kernel Assumptions.all L g t')
    (hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f)) :
    t'.pc = Ref.Softmax.Site.pc c'.site := by
  have hS := Ref.Softmax.stepAt' hE
  rcases (hS d).step ins ha hi hc hf with (hx | ⟨c, u', hx, hr', hu⟩) | ⟨hx, -⟩
  · change Control.next e L g d ev = _ at hx
    rw [hn] at hx
    cases hx
  · change Control.next e L g d ev = _ at hx
    obtain rfl := Option.some.inj (Option.some.inj (hn.symm.trans hx))
    have hu' : Stops kernel Assumptions.all L g u' := ⟨_, SiteMachine.out_eq_steps hS hu⟩
    obtain rfl := stop_unique hr hr' ht hu'
    rcases hu with ⟨h, -⟩ | ⟨f, hub⟩
    · exact h.1
    · exact (hgood f hub).elim
  · change Control.next e L g d ev = _ at hx
    rw [hn] at hx
    cases hx

theorem data_bar0 (hE : Ref.Softmax.EntryRegs e L g R0) {d : D} (hs : d.c.site = .bar0) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins hat hi hc hf hn
  have hpc : t.pc = 575 := by rw [hat.1.1, hs]; rfl
  have hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ⟨none, .barSync (.imm 1) false⟩ :=
    hs ▸ (by kernel_rfl : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩)
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu : u = PTX.next t := Option.some.inj hf.2
  subst u
  change Ref.Softmax.AtD e L g R0 d.c t ∧ DataAt L d t at hat
  have ht525 := hat.2 (entryFact L) (by change _ ∈ dFS L d.c.site d.v; rw [hs]; simp [dFS])
  have hnu : (inIvs [(576, 25)] (PTX.next t).pc || ([] : List Nat).contains (PTX.next t).pc) =
      true := by simp [PTX.next, hpc, inIvs]
  have hpu : PlainS (PTX.next t) := ⟨hat.1.2.1, hat.1.2.2.1, hat.1.2.2.2.1⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (PTX.next t)
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hstop := control_stop_pc hE hat.1 hi hc hf hnc hr hst hgood
  rcases closedX_run scale_prefix hnu hpu hr with ⟨hin, -⟩ | ⟨s, hr', hx, hp, hk⟩
  · simp only [List.contains_nil, Bool.or_false] at hin
    obtain ⟨f, h⟩ := closedX_stop scale_prefix hin hst
    exact (hgood f h).elim
  have hs601 : s.pc = 601 := by simpa using hx
  have hs525 : s.regs 525 = some (scaleVal L) := by rw [hk 525 (by simp)]; exact ht525
  have hscale := scale_exec (L := L) (g := g) hs601 hs525
  have hcode' : kernel.code[s.pc]? = some ⟨none, .float scaleInstr⟩ := hs601 ▸ scale_code
  have hloc : (Op.float scaleInstr).isLocal = true := rfl
  generalize hv : Ref.Vals.mulE false (scaleVal L) (b32 1069066811) = v at hscale
  cases v with
  | error f =>
    have hfault : out kernel Assumptions.all L g s = .ev (.ub f) := by
      simp [out, hp.2.2, hcode', guardHolds, pure, Except.pure, hloc, hscale, Except.map]
    rcases Relation.ReflTransGen.cases_head hr' with rfl | ⟨s', h, -⟩
    · exact (hgood f hfault).elim
    · unfold Tau at h
      rw [hfault] at h
      cases h
  | ok v =>
    let y := PTX.next (setReg s 498 v)
    have htau : out kernel Assumptions.all L g s = .tau y := by
      simp [out, hp.2.2, hcode', guardHolds, pure, Except.pure, hloc, hscale, Except.map, y]
    have hyr := run_after_tau htau hr' hst
    have hypc : y.pc = 602 := by simp [y, PTX.next, setReg, hs601]
    have hy : PlainS y := hp
    have hy498 : y.regs 498 = some (scaleW L) := by
      change some v = some (Ref.Vals.okVal (.bits 32 0)
        (Ref.Vals.mulE false (scaleVal L) (b32 1069066811)))
      rw [hv]
      rfl
    have hy525 : y.regs 525 = some (scaleVal L) := by
      simp [y, PTX.next, setReg, hs525]
    have hm := closed_run scale_tail (by rw [hypc]; decide) hy.1 hy.2.1 hyr
    have hr498 := (hm 498 (by simp)).trans hy498
    have hr525 := (hm 525 (by simp)).trans hy525
    simp only [Control.next, hs, Option.some.injEq] at hnc
    subst c'
    by_cases hpre : Control.preEnabled e (g % L.block) = true
    · simp only [hpre, ↓reduceIte, DataAt, dF, dFS, entryFact, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · exact hr525
      · exact hr498
    · simp only [ite_eq_right hpre] at hstop ⊢
      have hloop : loopB (Control.loopSite e (g % L.block) d.c.i) := by
        simp only [loopB, Control.loopSite]
        split_ifs <;> simp
      have hstop' : 945 ≤ t'.pc := by
        rw [hstop]
        rcases hloop with h | h | h <;> rw [h] <;> decide
      have hinit : (inIvs [(602, 343)] y.pc || ([] : List Nat).contains y.pc) = true := by
        rw [hypc]; decide
      rcases closedX_run init_prefix hinit hy hyr with ⟨hin, -⟩ | ⟨z, hzr, hzx, hzp, -⟩
      · simp [inIvs, decide_eq_true_eq] at hin
        omega
      have h945 : z.pc = 945 := by simpa using hzx
      have hnr := run_after_tau (init_step (L := L) (g := g) h945 hzp.2.2) hzr hst
      have hnr' := closed_run (s := PTX.next (setReg z 1914 (b32 4286578688))) loop_closed
        (by show okPc _ (z.pc + 1) = true; rw [h945]; decide +kernel) hzp.1 hzp.2.1 hnr
      have hm1914 : t'.regs 1914 = some (b32 4286578688) := by
        rw [hnr' 1914 (by simp)]
        simp [PTX.next, setReg]
      have hrm : (record L d ev (Control.loopSite e (g % L.block) d.c.i)).m =
          b32 4286578688 := by simp [record, hs, hloop]
      intro p hp'
      change p ∈ dFS L (Control.loopSite e (g % L.block) d.c.i)
        (record L d ev (Control.loopSite e (g % L.block) d.c.i)) at hp'
      rcases hloop with h | h | h
      · rw [h] at hrm
        simp [h, dFS, inRound, hrm] at hp'
        rcases hp' with rfl | rfl
        · exact hr498
        · exact hm1914
      · rw [h] at hrm
        simp [h, dFS, inRound, hrm] at hp'
        rcases hp' with rfl | rfl
        · exact hr498
        · exact hm1914
      · simp [h, dFS] at hp'

/-! ## The accumulator rescale run (pcs 2262–2325) -/

private abbrev rsInstr (i : Nat) : FloatInstr :=
  mulInstr (1612 + i) (.reg 507) (.reg (1547 + i))

private theorem rs_code : ∀ i : Fin 64, kernel.code[2262 + i.val]? =
    some ⟨none, .float (rsInstr i.val)⟩ := by
  intro i
  fin_cases i <;> kernel_rfl

private def rsInputs (V : Nat → Value) (R : Nat → Option Value) : Prop :=
  ∀ p ∈ rsFacts0 V, R p.1 = some p.2

private def rsOutputs (V : Nat → Value) (i : Nat) (R : Nat → Option Value) : Prop :=
  ∀ j < i, R (1612 + j) = some (rsP V j)

private theorem rs_input {V : Nat → Value} {R : Nat → Option Value} (h : rsInputs V R)
    {r : Nat} (hr : r ∈ [168, 498, 507, 1522] ++ (List.range 64).map (1547 + ·) ++ [1914]) :
    R r = some (V r) :=
  h (r, V r) (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem rs_input_reg {V : Nat → Value} {R : Nat → Option Value} (h : rsInputs V R)
    {i : Nat} (hi : i < 64) : R (1547 + i) = some (V (1547 + i)) := by
  apply rs_input h
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

private theorem rs_step (V : Nat → Value) (i : Nat) (hi : i < 64) :
    Ref.Softmax.Seg L g (2262 + i) (2262 + (i + 1))
      (fun R => rsInputs V R ∧ rsOutputs V i R)
      (fun R => rsInputs V R ∧ rsOutputs V (i + 1) R) := by
  change Ref.Softmax.Seg L g (2262 + i) (2262 + i + 1) _ _
  apply Ref.Softmax.seg_one (op := .float (rsInstr i)) (rs_code ⟨i, hi⟩) rfl
  rintro t hpc hsub hacc hf ⟨hI, hO⟩
  have ha := rs_input hI (r := 507) (by simp)
  have hb := rs_input_reg hI hi
  have he := mul_exec (L := L) (g := g) (dst := 1612 + i) (.inr (.inr (by omega)))
    (V5.Step.readValue_reg ha) (V5.Step.readValue_reg hb)
    (V5.Step.readERealOpnd_reg ha) (V5.Step.readERealOpnd_reg hb)
  cases hv : Ref.Vals.mulE false (V 507) (V (1547 + i)) with
  | error f => exact .inl ⟨f, he.trans (congrArg _ hv)⟩
  | ok v =>
    refine .inr ⟨PTX.next (setReg t (1612 + i) v), he.trans (congrArg _ hv),
      by simp [PTX.next, setReg, hpc], hsub, hacc, hf, ?_, ?_⟩
    · intro p hp
      have hr : p.1 ∈ [168, 498, 507, 1522] ++ (List.range 64).map (1547 + ·) ++ [1914] := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact hr
      have hx : p.1 ≠ 1612 + i := by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
          List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | ⟨j, hj, hjp⟩ | h <;> omega
      simpa [PTX.next, setReg, Function.update_of_ne hx] using hI p hp
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · have hx : 1612 + j ≠ 1612 + i := by omega
        simpa [PTX.next, setReg, Function.update_of_ne hx] using hO j hj'
      · subst j
        simp [PTX.next, setReg, rsP, hv, Ref.Vals.okVal]

private theorem rs_run (V : Nat → Value) (n : Nat) (hn : n ≤ 64) :
    Ref.Softmax.Seg L g 2262 (2262 + n) (rsInputs V)
      (fun R => rsInputs V R ∧ rsOutputs V n R) := by
  induction n with
  | zero => exact Ref.Softmax.Seg.refl fun _ h => ⟨h, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih => exact (ih (by omega)).comp (rs_step V n (by omega))

theorem data_waitLdO {d : D} (hs : d.c.site = .waitLdO) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins hat hi hc hf hn
  have hpc : (machine e L g R0).pc d = 2261 := by
    change Ref.Softmax.Site.pc d.c.site = _
    rw [hs]
    rfl
  rw [hpc] at hc hf
  have hcode : kernel.code[2261]? = some ⟨none, .tcWaitLd⟩ := by kernel_rfl
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu : u = PTX.next t := by
    change Fires 2261 (eventTmpl Assumptions.all L g t .tcWaitLd) ev (some u) at hf
    simp only [eventTmpl, tcTmpl] at hf
    split_ifs at hf
    · exact Option.some.inj hf.2
    · simp [ofExec, Fires, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf
  subst u
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst c'
  let V := rsV L d.v
  have hI : rsInputs V (PTX.next t).regs := by
    intro p hp
    apply hat.2 p
    change p ∈ dFS L d.c.site d.v
    rw [hs]
    exact hp
  have hp : (PTX.next t).pc = 2262 := by
    have ht := (machine e L g R0).atD_pc hat
    rw [hpc] at ht
    simp [PTX.next, ht]
  obtain ⟨x, hrun, hstate | ⟨f, hUb⟩⟩ := rs_run (L := L) (g := g) V 64 (by decide)
    (PTX.next t) hp hat.1.2.1 hat.1.2.2.1 hat.1.2.2.2.1 hI
  · obtain ⟨hxpc, -, -, hxf, hxI, hxO⟩ := hstate
    have hbar : kernel.code[x.pc]? = some ⟨none, .barSyncN (.imm 0) (.imm 128) true⟩ := by
      rw [hxpc]
      kernel_rfl
    have hst : Stops kernel Assumptions.all L g x := by
      refine ⟨eventTmpl Assumptions.all L g x (.barSyncN (.imm 0) (.imm 128) true), ?_⟩
      simp [out, hbar, hxf, guardHolds, pure, Except.pure, Op.isLocal]
    refine .inl fun t' hr' hst' p hp' => ?_
    obtain rfl := stop_unique hr' hrun hst' hst
    change p ∈ dFS L .bar24 (record L d ev .bar24) at hp'
    simp only [dFS, record, hs, rsFacts2, List.cons_append, List.nil_append, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | h | rfl
    · exact rs_input hxI (by simp)
    · exact rs_input hxI (by simp)
    · exact rs_input hxI (by simp)
    · exact rs_input hxI (by simp)
    · obtain ⟨j, hj, rfl⟩ := h
      exact hxO j hj
    · exact rs_input hxI (by simp)
  · exact .inr ⟨x, f, hrun, hUb⟩

/-! ## The shuffle that supplies the two halves of the row maximum -/

private abbrev alphaShuffle : WarpInstr :=
  ⟨.shfl .bfly, some (.int .b 32), [some 1521], [.reg 1520, .imm 16, .imm 31], some (.imm (-1))⟩

private theorem alphaShuffle_code : kernel.code[1838]? = some ⟨none, .warp alphaShuffle⟩ := by
  kernel_rfl

private theorem fires_alphaShuffle {t u : TState} {ev : Event}
    (hf : Fires 1838 (eventTmpl Assumptions.all L g t (.warp alphaShuffle)) ev (some u)) :
    ∃ a b c v ok, t.regs 1520 = some a ∧ ev = ⟨1838, .shfl .bfly a b c v ok⟩ ∧
      u = PTX.next (setReg t 1521 v) := by
  change Fires 1838 (shflTmpl L g t .bfly 1521 none (.reg 1520) (.imm 16)
    (.imm 31) (.imm (-1))) ev (some u) at hf
  unfold shflTmpl at hf
  simp only [readValue] at hf
  split at hf
  · rename_i m a b c _ hr _ _
    split_ifs at hf
    · obtain ⟨v, ok, rfl, hu⟩ := hf
      have ha : t.regs 1520 = some a := by
        cases h : t.regs 1520 with
        | none => simp [readReg, h, throw, throwThe, MonadExceptOf.throw] at hr
        | some a' =>
          have av : a' = a := by simpa [readReg, h, pure, Except.pure] using hr
          exact congrArg some av
      exact ⟨a, b.toNat, c.toNat, v, ok, ha, rfl, Option.some.inj hu⟩
    all_goals simp [Fires] at hf
  all_goals simp [Fires] at hf

/-- Registers read by the new maximum and the rescale factor. -/
@[expose] def AlphaIn (L : Launch) (m a b : Value) (R : Nat → Option Value) : Prop :=
  R 498 = some (scaleW L) ∧ R 1914 = some m ∧ R 1520 = some a ∧ R 1521 = some b

/-- Register facts at the next round event when the two halves have been combined. -/
@[expose] def AlphaOut (L : Launch) (m a b : Value) (R : Nat → Option Value) : Prop :=
  ∀ p ∈ dFS L .shfl6 { m := m, mx := Lib.mxWord m a b }, R p.1 = some p.2

private theorem run_suffix {s x t : TState}
    (hx : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s x)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s t)
    (ht : Stops kernel Assumptions.all L g t) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) x t := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact hr
  | head h _ ih => exact ih (run_after_tau h hr ht)

private theorem alpha_tail :
    Closed [(1847, 387)] [498, 1914, 1522, 168, 507] = true := by
  decide +kernel

theorem data_shfl5_of
    (hCalc : ∀ m a b, Ref.Softmax.Seg L g 1839 1847 (AlphaIn L m a b) (AlphaOut L m a b))
    {d : D} (hs : d.c.site = .shfl5) :
    SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  intro t ev u d' ins hat hi hc hf hn
  have hpc : (machine e L g R0).pc d = 1838 := by
    change Ref.Softmax.Site.pc d.c.site = _
    rw [hs]
    rfl
  rw [hpc] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans alphaShuffle_code)
  obtain ⟨sent, b, c, recv, ok, hsend, rfl, rfl⟩ := fires_alphaShuffle hf
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst c'
  let start := PTX.next (setReg t 1521 recv)
  have htpc := (machine e L g R0).atD_pc hat
  rw [hpc] at htpc
  have hin : AlphaIn L d.v.m sent recv start.regs := by
    have h498 := hat.2 (498, scaleW L) (by change _ ∈ dFS L d.c.site d.v; rw [hs]; simp [dFS])
    have h1914 := hat.2 (1914, d.v.m) (by change _ ∈ dFS L d.c.site d.v; rw [hs]; simp [dFS])
    exact ⟨h498, h1914, hsend, rfl⟩
  obtain ⟨x, hrun, hstate | ⟨f, hub⟩⟩ := hCalc d.v.m sent recv start
    (by simp [start, PTX.next, setReg, htpc]) hat.1.2.1 hat.1.2.2.1 hat.1.2.2.2.1 hin
  · obtain ⟨hpcx, hsub, hacc, -, hout⟩ := hstate
    refine .inl fun t' hr hst p hp => ?_
    have hrun' := run_suffix hrun hr hst
    have hmem : p ∈ dFS L .shfl6 { m := d.v.m, mx := Lib.mxWord d.v.m sent recv } := by
      change p ∈ dFS L .shfl6 (record L d _ .shfl6) at hp
      simpa only [record, hs, dFS, inRound, alphaFacts] using hp
    have hk : p.1 ∈ [498, 1914, 1522, 168, 507] := by
      have hk := List.mem_map_of_mem (f := Prod.fst) hmem
      rw [dFS_keys] at hk
      exact hk
    rw [closed_run (s := x) alpha_tail (by rw [hpcx]; decide +kernel) hsub hacc hrun' p.1 hk]
    exact hout p hmem
  · exact .inr ⟨x, f, hrun, hub⟩

/-! ## Steps -/

/-- The data step of every state, given the calculation of the round's factor. -/
theorem data_step (hE : Ref.Softmax.EntryRegs e L g R0)
    (hCalc : ∀ m a b, Ref.Softmax.Seg L g 1839 1847 (AlphaIn L m a b) (AlphaOut L m a b))
    (d : D) : SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @data_setMaxReg e L g R0 _ rfl
  | bar0 => exact @data_bar0 e L g R0 hE _ rfl
  | pre j =>
    rcases Nat.lt_or_ge (j.val + 1) 64 with hj | hj
    · exact @data_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @data_pre63 e L g R0 _ rfl
  | nxt j => exact @data_nxt e L g R0 _ _ rfl
  | waitS => exact @data_waitS e L g R0 _ rfl
  | shfl4 => exact @data_shfl4 e L g R0 _ rfl
  | ldS => exact @data_ldS e L g R0 _ rfl
  | waitLd => exact @data_waitLd e L g R0 _ rfl
  | shfl5 => exact @data_shfl5_of e L g R0 hCalc _ rfl
  | shfl6 => exact @data_shfl6 e L g R0 hE _ rfl
  | waitO => exact @data_waitO e L g R0 _ rfl
  | bar22 => exact @data_bar22 e L g R0 _ rfl
  | shfl7 => exact @data_shfl7 e L g R0 _ rfl
  | shfl8 => exact @data_shfl8 e L g R0 _ rfl
  | shfl9 => exact @data_shfl9 e L g R0 _ rfl
  | shfl10 => exact @data_shfl10 e L g R0 _ rfl
  | store10 => exact @data_store10 e L g R0 _ rfl
  | bar23 => exact @data_bar23 e L g R0 _ rfl
  | ldL => exact @data_ldL e L g R0 _ rfl
  | shfl11 => exact @data_shfl11 e L g R0 _ rfl
  | shfl12 => exact @data_shfl12 e L g R0 hE _ rfl
  | ldO => exact @data_ldO e L g R0 _ rfl
  | waitLdO => exact @data_waitLdO e L g R0 _ rfl
  | bar24 => exact @data_bar24 e L g R0 _ rfl
  | stO => exact @data_stO e L g R0 _ rfl
  | waitStO => exact @data_waitStO e L g R0 hE _ rfl
  | bar20 => exact @data_bar20 e L g R0 _ rfl
  | tmemSt => exact @data_tmemSt e L g R0 _ rfl
  | tmemWait => exact @data_tmemWait e L g R0 _ rfl
  | bar21 => exact @data_bar21 e L g R0 _ rfl
  | arrive => exact @data_arrive e L g R0 _ rfl
  | epilogue => exact @data_epilogue e L g R0 _ rfl

/-- **A state with a data step takes the control machine's step** and keeps the data facts. -/
theorem stepAt_of_data (hE : Ref.Softmax.EntryRegs e L g R0) {d : D}
    (hD : SiteMachine.Over.DataStep (machine e L g R0) (DataAt L) d) :
    (machine e L g R0).StepAt d :=
  (over e L g R0).stepAt (Ref.Softmax.stepAt' hE) hD

/-- The step obligation of every state, given the calculation of the round's factor. -/
theorem stepAt (hE : Ref.Softmax.EntryRegs e L g R0)
    (hCalc : ∀ m a b, Ref.Softmax.Seg L g 1839 1847 (AlphaIn L m a b) (AlphaOut L m a b))
    (d : D) : (machine e L g R0).StepAt d :=
  stepAt_of_data hE (data_step hE hCalc d)

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
