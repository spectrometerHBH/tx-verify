-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Steps
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsPollColl
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsStoreCorr
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderMmaTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.Thread
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Protocol.NamedBarArrive
public import Lemmas.Protocol.NamedBarMember

public section

-- ===== from FactsCorrUb =====
/-! # The correction sites are not undefined behaviour

At every site of the correction role the instruction's event is not undefined behaviour (the
correction part of `Cross.SitesTmplOk`): the register request, the fences, the waits of Tensor
Memory and the return are plain; the start and end barriers have immediate ids and counts and the
statistics syncs ids below 16 in a register with the count 64; the polls and arrivals name
barriers through registers of the state (the leader's through its `mapa` pointer); the loads of
the statistics words are 4-aligned; the vote is a full-mask ballot of a predicate register; the
Tensor Memory loads and stores name the warp's lanes, the stores sixteen single-precision
products; the staging stores write 4-byte words of a 16-aligned vector; the implicit waits are
the waits. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The warp's lanes of a column are a supported Tensor Memory address. -/
theorem corr_tmem_supported (col : Nat) (hc : col < 512) :
    tcDataAddressOk L g .s32x32b (Correction.tmem L g col) = true := by
  have hk : Correction.kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hf : Correction.tmem L g col / 2 ^ 16 = 32 * Correction.kOf L g := by
    simp only [Correction.tmem]; omega
  show tmemLaneFieldOk L g (Correction.tmem L g col / 2 ^ 16) 32 = true
  rw [hf]
  have hl : laneBase L g = 32 * Correction.kOf L g := by
    simp only [laneBase, Correction.kOf, Correction.tidOf]; omega
  simp [tmemLaneFieldOk, hl]

/-- **No correction site's instruction is undefined behaviour** (the role's `tmplOk`). -/
theorem corr_tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) {d : Correction.D} {t : TState}
    (hi : Correction.Inv L g d) (h : Correction.AtD L g d t)
    {ins : Instr} (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  Correction.tmplOk hpre hg d t ins h hi hc f

end

private theorem readBits_reg_congr {L' : Launch} {g' : Nat} {t t' : TState} {w r : Nat}
    (h : t.regs r = t'.regs r) : readBits L g t w (.reg r) = readBits L' g' t' w (.reg r) := by
  simp [readBits, readReg, h]

/-- A deallocation's operands: the address and the column count it reads. -/
private theorem mma_fires_tcDealloc_ops {A : List Assumption} {t : TState} {group : CtaGroup}
    {ta nc : Opnd} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcDealloc group ta nc)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    ∃ a n, readBits L g t 32 ta = .ok a ∧ readBits L g t 32 nc = .ok n ∧
      act = .dealloc a.toNat n.toNat := by
  simp only [eventTmpl, tcTmpl] at hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  cases ha : readBits L g t 32 ta with
  | error f =>
    simp [ofExec, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok a =>
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp [ofExec, ha, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    split_ifs at hf <;> simp at hf
  | ok n =>
    simp only [ha, hn, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf
    all_goals simp only [ofExec, Fires] at hf
    all_goals first
      | (simp at hf; done)
      | (simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hf
         obtain ⟨⟨-, rfl, rfl, rfl⟩, -⟩ := hf
         exact ⟨a, n, rfl, rfl, rfl⟩)

/-- On a number `x` the vote's comparison is `x < 1`. -/
theorem Correction.ltOneE_fin {v : Value} {x : ℝ} (hx : valFloat .f32 v = .ok x) :
    Correction.ltOneE v = .ok (decide (x < 1)) := by
  simp only [Correction.ltOneE, Correction.setpE, Correction.idealSetp,
    PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat Softmax.valFloat_one, Assumption.bindRead, pure,
    Except.pure, Correction.one32]
  simp only [Assumption.erealCompare, EReal.coe_lt_coe_iff]

theorem Correction.ltOne_fin {v : Value} {x : ℝ} (hx : valFloat .f32 v = .ok x) :
    Correction.ltOne v = decide (x < 1) := by
  simp [Correction.ltOne, Correction.ltOneE_fin hx]

/-- **The correction part of `Cross.SitesTmplOk`**: at a correction state of the composed machine,
the site's instruction has no undefined-behaviour template. -/
theorem Cross.SitesTmplOk_corr {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {g : Nat} (hg : g < L.threads) (d : Correction.D) (t : TState) (ins : Instr)
    (hat : (code L g).AtD (.inr (.corr d)) t) (hi : (code L g).inv (.inr (.corr d)))
    (hc : kernel.code[(code L g).pc (.inr (.corr d))]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  corr_tmpl_ok hpre hg hi hat hc f

end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrOAcc =====
/-! # A correction load and its wait (`OAccFacts.corr_ld`); no register request after the start

* An event at a correction state is not undefined behaviour: the site's template is not
  (`corr_noUb`, from `corr_tmpl_ok`).
* A correction `tcgen05.ld` is a rescale or final chunk's load of stage `st`'s columns of the
  thread's lane, made after the stage's first O-free arrival; the next state is the chunk's
  implicit wait, so the thread's next event, when there is one, is a `wait::ld`
  (`OAccFacts_corr_ld`).
* The correction machine never returns to its register request (`Cross.NoRegReentry_corr`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Correction

theorem next_ne_setMaxReg {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) : d'.site ≠ .setMaxReg := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  corr_cases hn
  all_goals simp

end Correction

/-- **The correction part of `Cross.NoRegReentry`.** -/
theorem Cross.NoRegReentry_corr {g : Nat} {d : Correction.D} {r' : Role} {e : Event}
    (h : (code L g).next (.inr (.corr d)) e = some (some (.inr r'))) :
    nextKind (.inr r') ≠ .reg := by
  simp only [code] at h
  rcases hm : Correction.next L g d e with _ | _ | d'
  · rw [hm] at h; cases h
  · rw [hm] at h; cases h
  · rw [hm] at h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Sum.inr.injEq] at h
    subst h
    have hs := Correction.next_ne_setMaxReg hm
    simp only [nextKind]
    cases hd : d'.site <;> simp_all [corrKind]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

omit ht in
/-- An event at a correction state is not undefined behaviour. -/
theorem corr_noUb {g k : Nat} {d : Correction.D} {e : Event}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.corr d))))
    (he : X.get (g, k) = some e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
  intro pc f hef
  subst hef
  exact corr_tmpl_ok hpre hg hi hat hc f (fires_ub hf rfl)

/-- **`OAccFacts.corr_ld`**: a correction load reads stage `st`'s columns of the thread's lane,
after the stage's first O-free arrival, and the thread's next event is the load's wait. -/
theorem OAccFacts_corr_ld {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12) (hld : X.TLd (h, i) a vals .s32x32b) :
    ∃ st < 2, (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧
      (i + 1 < (X.tr h).length → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
      1 ≤ pArr L X h st i := by
  obtain ⟨pc, he⟩ := hld
  obtain ⟨d, st, j0, hσ, hc, hi, hs, rfl, hl⟩ := corr_tld hpre hX ht hw hw' he
  refine ⟨st.val, st.isLt, fun j hj => ?_, fun hlt => ?_, ?_⟩
  · rw [hl] at hj
    have hcol := tmem_column L h h (256 + 128 * st.val + 16 * j0.val) j (by omega)
    simp only [InO, hcol]
    omega
  · -- the state after the load is the chunk's wait
    have h1 := corr_succ he hσ
    obtain ⟨e', he'⟩ : ∃ e', X.get (h, i + 1) = some e' :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have hw2 : ∃ d', V5.Frame.stateAt (code L) X h (i + 1) = some (some (.inr (.corr d'))) ∧
        (d'.site = .rldW st j0 ∨ d'.site = .fldW st j0) := by
      have h1' : V5.Frame.stateAt (code L) X h (i + 1) =
          (Correction.next L h d ⟨pc, .tc (.ld _ vals .s32x32b)⟩).map
            (Option.map (.inr ∘ .corr)) := h1
      obtain ⟨site, ii, tt, aw, aa, o⟩ := d
      simp only at hs
      rcases hs with rfl | rfl
      · exact ⟨_, by rw [h1']; rfl, .inl rfl⟩
      · exact ⟨_, by rw [h1']; rfl, .inr rfl⟩
    obtain ⟨d', hσ', hs'⟩ := hw2
    rcases corr_origin hpre hX ht he' hw hw' (corr_noUb hpre hX hσ' he') with
      ⟨p, hp, -⟩ | ⟨d'', t, ins, o, hσ'', -, -, -, -, -, hev⟩
    · rw [hσ'] at hp; cases hp
    rw [hσ'] at hσ''
    simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ''
    subst hσ''
    by_cases hx : e'.kind = .exit
    · obtain ⟨epc, ek⟩ := e'
      simp only at hx
      subst hx
      obtain ⟨d3, hσ3, -, -, hs3⟩ := corr_exit_state hpre hX ht hw hw' he'
      rw [hσ'] at hσ3
      simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ3
      subst hσ3
      rcases hs' with hs' | hs' <;> rw [hs'] at hs3 <;> cases hs3
    · obtain ⟨hpc, hk⟩ := hev hx
      obtain ⟨epc, ek⟩ := e'
      refine ⟨epc, ?_⟩
      rw [he']
      obtain ⟨site, ii, tt, aw, aa, o⟩ := d'
      simp only at hs' hk
      rcases hs' with rfl | rfl <;> simp only at hk <;> rw [hk]
  · rw [pArr, pReadyBar_lead, hc.free st.val st.isLt]
    obtain ⟨site, ii, tt, aw, aa, o⟩ := d
    simp only at hs
    have hT := corr_trips_pos hpre
    rcases hs with rfl | rfl <;> fin_cases st <;> simp [Correction.freePos] <;> omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrRescale =====
/-! # The correction warps' rescale values (`CorrValues.rescale`, `TcMmaThreadFacts.corr_f32`)

A correction thread's `tcgen05.st` is the store of a rescale chunk (`corr_tst_vals`): value `p` is
half `p % 2` of the product `rs d (p / 2) (p % 2)` of pair `p / 2` of the chunk with the factor
word packed twice. The run invariant names the chunk's load in the trip's credit (`Counts.rsLd`)
and the read of `α` after the trip's sync (`Counts.rsSt`). When the load returned
single-precision floats and the read a canonical word (`rst_operands`; at the end from
`Safety.LoadFloats` and `Safety.StatsFloats`), the products are the real products: a canonical
word, the payload `α` or a 32-bit pattern encoding it, packs with itself into a pair whose halves
both read as `α` (`rcPair_split`), so value `p` is `o · α` for the loaded value `o`
(`rs_val_f32`, `CorrValues_rescale`), a single-precision float (`TcMmaThreadFacts_corr_f32`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Half `p % 2` of the product of pair `p / 2` with `α`**, for a chunk of sixteen
single-precision floats and a canonical factor word reading as `α`. -/
theorem rs_val_f32 (d : Correction.D) (p : Nat) (o α : ℝ) (hF : F32s d.o)
    (hl : d.o.length = 16) (hp : p < 16) (ho : d.o.getD p (b32 0) = .float .f32 o)
    (ha : F32Val d.aw α) :
    Correction.rs d (p / 2) (p % 2) = .float .f32 (o * α) := by
  obtain ⟨x, hx⟩ := f32s_getD hF (show 2 * (p / 2) < d.o.length by omega)
  obtain ⟨y, hy⟩ := f32s_getD hF (show 2 * (p / 2) + 1 < d.o.length by omega)
  have hpr := prodV_rc d (p / 2) hx hy ha
  unfold Correction.rs
  rw [hpr]
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [ite_eq_left h]
    rw [show 2 * (p / 2) = p by omega, ho] at hx
    simp only [Value.float.injEq, true_and] at hx
    rw [hx]
    rfl
  · rw [ite_eq_right (by omega)]
    rw [show 2 * (p / 2) + 1 = p by omega, ho] at hy
    simp only [Value.float.injEq, true_and] at hy
    rw [hy]
    rfl

/-- On such a chunk and factor, every half of a product is a single-precision float. -/
theorem rs_f32 (d : Correction.D) (q h : Nat) (hq : q < 8) (hF : F32s d.o)
    (hl : d.o.length = 16) {α : ℝ} (ha : F32Val d.aw α) :
    ∃ x, Correction.rs d q h = .float .f32 x := by
  obtain ⟨x, hx⟩ := f32s_getD hF (show 2 * q < d.o.length by omega)
  obtain ⟨y, hy⟩ := f32s_getD hF (show 2 * q + 1 < d.o.length by omega)
  unfold Correction.rs
  rw [prodV_rc d q hx hy ha]
  split_ifs <;> exact ⟨_, rfl⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **The operands of a rescale store**: when the thread's loads before event `i` return
single-precision floats and its reads before `i` canonical words, the chunk of a rescale store
site is sixteen floats and its factor word reads as a number. -/
theorem rst_operands {g i : Nat} {d : Correction.D} {st : Fin 2} {j : Fin 8}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (hc : Correction.Counts L g d ((X.tr g).take i)) (hs : d.site = .rst st j)
    (hL : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals')
    (hR : ∀ k < i, ∀ pc (ac : Acc) (bs : List (Option Byte)),
      X.get (g, k) = some ⟨pc, .rd ac bs⟩ → ∃ x, F32Read bs x) :
    F32s d.o ∧ d.o.length = 16 ∧ ∃ α, F32Val d.aw α := by
  obtain ⟨r, hr, pcl, hgl, -⟩ := hc.rsLd st j (by unfold Correction.rsChunk; exact .inr hs)
  rw [List.length_take] at hr
  have hri : r < i := by omega
  rw [take_get hri] at hgl
  obtain ⟨_, _, _, -, -, -, -, -, hlen⟩ := corr_tld hpre hX ht hw hw' hgl
  obtain ⟨r', hr', pcr, ac, bs, hgr, -, hvr, -⟩ := hc.rsSt st (by
    unfold Correction.rsSite Correction.rsChunk; exact .inr (.inr (.inl ⟨j, .inr hs⟩)))
  rw [List.length_take] at hr'
  have hri' : r' < i := by omega
  rw [take_get hri'] at hgr
  obtain ⟨α, v, hv, hF⟩ := hR r' hri' _ _ _ hgr
  rw [hv] at hvr
  injection hvr with hvr
  rw [hvr] at hF
  exact ⟨hL r hri _ _ _ hgl, hlen, α, hF⟩

/-- **A correction thread's `tcgen05.st`** is a rescale chunk's store of the products. -/
theorem corr_tst_vals {g i pc a : Nat} {vals : List Value} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, i) = some ⟨pc, .tc (.st a vals .s32x32b)⟩) :
    ∃ (d : Correction.D) (st : Fin 2) (j : Fin 8),
      Correction.Counts L g d ((X.tr g).take i) ∧ Correction.Inv L g d ∧ d.site = .rst st j ∧
      a = Correction.tmem L g (256 + 128 * st.val + 16 * j.val) ∧ vals.length = 16 ∧
      ∀ p < 16, vals[p]? = some (Correction.rs d (p / 2) (p % 2)) := by
  obtain ⟨d, st, j, hσ, hc, hi, hs, ha, hl⟩ := corr_tst hpre hX ht hw hw' he
  refine ⟨d, st, j, hc, hi, hs, ha, hl, fun p hp => ?_⟩
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨q, hq, -⟩ |
    ⟨d', t, ins, o, hσ', -, -, hat, hcode, hf, -⟩
  · rw [hσ] at hq; cases hq
  rw [hσ] at hσ'
  injection hσ' with hσ'
  injection hσ' with hσ'
  injection hσ' with hσ'
  injection hσ' with hσ'
  subst hσ'
  exact Correction.rst_store hs hat hcode hf rfl hp

/-- **`TcMmaThreadFacts.corr_f32`**: a correction store writes single-precision floats, when the
thread's earlier loads returned single-precision floats and its earlier reads canonical words. -/
theorem TcMmaThreadFacts_corr_f32 {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12) (hs : X.TSt (h, i) a vals .s32x32b)
    (hL : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (h, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals')
    (hR : ∀ k < i, ∀ pc (ac : Acc) (bs : List (Option Byte)),
      X.get (h, k) = some ⟨pc, .rd ac bs⟩ → ∃ x, F32Read bs x) :
    F32s vals := by
  obtain ⟨pc, he⟩ := hs
  obtain ⟨d, _, _, hc, -, hsd, -, hl, hv⟩ := corr_tst_vals hpre hX ht hw hw' he
  obtain ⟨hF, hlo, α, ha⟩ := rst_operands hpre hX ht hw hw' hc hsd hL hR
  intro v hm
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hm
  have := hv p (by omega)
  rw [List.getElem?_eq_getElem hp, Option.some.injEq] at this
  rw [this]
  exact rs_f32 d _ _ (by omega) hF hlo ha

/-- **`CorrValues.rescale`**: a rescale store of credit `q` holds, at each cell, the product of the
value the load of the cell in credit `q` returned and the factor the statistics load of the trip
read. -/
theorem CorrValues_rescale {g i a p st q : Nat} {vals : List Value} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : X.TSt (g, i) a vals .s32x32b) (hst : st < 2)
    (hq : pArr L X g st i = q) (hp : p < vals.length) (hin : InO st (tcDataCell32 L g a p)) :
    ∃ i' a' p' r, ∃ vals' : List Value, ∃ bs : List (Option Byte), i' < i ∧
      X.TLd (g, i') a' vals' .s32x32b ∧ pArr L X g st i' = q ∧ p' < vals'.length ∧
      tcDataCell32 L g a' p' = tcDataCell32 L g a p ∧ r < i ∧
      StatRead L X g st ((kvBlocks P + 1) * ((q - 1) / kvBlocks P) + 1 +
        (q - 1) % kvBlocks P) r bs ∧
      (F32s vals' → ∀ o α : ℝ, vals'[p']? = some (.float .f32 o) →
        F32Read bs α → vals[p]? = some (.float .f32 (o * α))) := by
  obtain ⟨pc, he⟩ := hs
  obtain ⟨d, st0, j, hc, hi, hsd, rfl, hl, hv⟩ := corr_tst_vals hpre hX ht hw hw' he
  rw [hl] at hp
  have hcol := tmem_column L g g (256 + 128 * st0.val + 16 * j.val) p (by omega)
  simp only [InO, hcol] at hin
  obtain rfl : st = st0.val := by omega
  have hkv := corr_trips_eq hpre
  have htr := hi.trip
  have hT := corr_trips_pos hpre
  obtain ⟨site, I, t, aw, aa, o⟩ := d
  simp only at hsd htr
  subst hsd
  have ht1 := htr (by fin_cases st0 <;> rfl)
  -- the credit
  have hfp : Correction.freePos L st0.val ⟨.rst st0 j, I, t, aw, aa, o⟩ = 1 + t := by
    fin_cases st0 <;> simp [Correction.freePos]
  have hq' : q = Correction.trips L * I + (1 + t) := by
    rw [← hq, pArr, pReadyBar_lead, hc.free st0.val st0.isLt, hfp]
  -- the load of the chunk
  obtain ⟨r, hr, pcl, hgl, hcl⟩ := hc.rsLd st0 j (by unfold Correction.rsChunk; exact .inr rfl)
  rw [List.length_take] at hr
  have hri : r < i := by omega
  rw [take_get hri] at hgl
  rw [take_take_le hri.le] at hcl
  obtain ⟨_, _, _, -, -, -, -, -, hlen⟩ := corr_tld hpre hX ht hw hw' hgl
  -- the read of `α`
  obtain ⟨r', hr', pcr, ac, bs, hgr, hlr, hvr, hcr⟩ :=
    hc.rsSt st0 (by
      unfold Correction.rsSite Correction.rsChunk; exact .inr (.inr (.inl ⟨j, .inr rfl⟩)))
  rw [List.length_take] at hr'
  have hri' : r' < i := by omega
  rw [take_get hri'] at hgr
  rw [take_take_le hri'.le] at hcr
  obtain ⟨_, str, -, -, -, -, hcl'⟩ := corr_rd hpre hX ht hw hw' hgr
  have hstr : str = st0 := by
    obtain ⟨-, hl2, -⟩ := hcl'
    rw [hlr] at hl2
    simp only [Correction.ownLoc, statsWord, Correction.sb, Loc.mk.injEq, Correction.rowOf,
      Correction.tidOf, rowOf] at hl2
    exact Fin.ext (by omega)
  subst hstr
  refine ⟨r, _, p, r', o, bs, hri, ⟨pcl, hgl⟩, ?_, by rw [hlen]; omega, rfl, hri',
    ⟨pcr, ac, hgr, hcl', ?_⟩,
    ?_⟩
  · rw [pArr, pReadyBar_lead, hcl, hq']
  · have hkw := corr_kOf hw hw'
    rw [corr_barOrd hpre hX ht hw hw' r' (by omega),
      show warpOf L g - 5 + 4 * str.val = Correction.kOf L g + 3 + 4 * str.val by omega, hcr,
      hq', ← hkv]
    have hdiv : (Correction.trips L * I + (1 + t) - 1) / Correction.trips L = I := by
      rw [show Correction.trips L * I + (1 + t) - 1 = t + Correction.trips L * I by omega,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      simp
    have hmod : (Correction.trips L * I + (1 + t) - 1) % Correction.trips L = t := by
      rw [show Correction.trips L * I + (1 + t) - 1 = t + Correction.trips L * I by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    ring
  · intro hFo ov α ho ⟨v, hreb, hF⟩
    rw [hreb] at hvr
    injection hvr with hvr
    subst hvr
    have ho' : o.getD p (b32 0) = .float .f32 ov := by
      rw [List.getD_eq_getElem?_getD, ho]; rfl
    rw [hv p hp, rs_val_f32 _ p ov α hFo hlen hp ho' hF]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrTrip =====
/-! # The correction warps' rescale of a trip (`CorrValues.trip`)

Past loop trip `t` of item `j` of stage `st` (more than `n j + t + 1` P-ready arrivals of the
stage), the thread made the trip's O-free arrival (the arrival with `n j + t + 1` earlier ones,
`exists_nthEv`; by its credit it is the trip's, `trip_credit_inj`). There the run invariant names
the read of `α` after the trip's sync (`Counts.rsSt`) and the trip's vote, whose predicate is
`α < 1` (`Counts.rsVote`); when the ballot was not zero, every chunk's store of the trip
(`Counts.rsWrote` through `Counts.rsVote`). The thread's own bit of the ballot is its predicate
(`VoteOk`, with the full member mask, `fires_vote_mask`, and the thread not exited before its
later events). On a canonical word reading as `α` the predicate is `α < 1` (`ltOne_fin`), so
`α < 1` makes the ballot nonzero and every column of the row is stored; when the thread's earlier
loads returned single-precision floats and its earlier reads canonical words, each stored value
is a single-precision product (`rst_operands`, `rs_f32`). With the rescale and final values this
is the correction part of `ValueFacts` (`ValueFacts_corr`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A lane of the member mask of a ballot in the warp of thread `g`: it takes part in the
`n`-th ballot instance of mask `m` with input `v`. -/
@[expose] def BallotPart (L : Launch) (X : Execution) (g m n l : Nat) (v : Bool) : Prop :=
  ∃ j pc k, X.get (g - laneOf L g + l, j) = some ⟨pc, k⟩ ∧
    voteClass k = some ⟨m, .ballot, v⟩ ∧ X.MaskK voteClass (g - laneOf L g + l, j) m n

/-- Every lane of the member mask of a ballot takes part in its instance or exited before it: a
ballot has returned, so its needs are filled (DEP-ORDER, DEP-WARP-INSTANCE). -/
theorem ballot_lane {K : Kernel} {A : List Assumption} (hX : Consistent L K A mem0 X)
    {g v pc m n : Nat} {a : Bool} {b : BitVec 32} (he : X.get (g, v) = some ⟨pc, .vote m a b⟩)
    (hK : X.MaskK voteClass (g, v) m n) {l : Nat} (hl : l < 32) (hm : m.testBit l = true) :
    (∃ v', BallotPart L X g m n l v') ∨ MaskExited voteClass X (g - laneOf L g + l) m n := by
  have hneeds : Needs L X (g, v) = maskNeeds L voteClass X (g, v) := by
    simp only [Needs, he, KindNeeds]
  have hr : Ready L X (g, v) := hX.dependency.ready _ (by simp [Returned, he, Kind.resume])
  have hn := hr _ (hneeds ▸ maskNeeds_mem L voteClass X (g, v) he rfl hl hm)
  obtain ⟨-, -, j, rfl, -, m', n', q, ⟨⟨⟨ev, p, hg, hc, hpm⟩, hk⟩, ev', p', hg', hc', hq⟩, hx⟩ := hn
  rw [he] at hg hg'
  cases hg
  cases hg'
  simp only [voteClass, Option.some.injEq] at hc hc'
  subst hc hc'
  simp only at hpm hq
  subst hpm hq
  have hn' : n' = n := hk.symm.trans hK.2
  subst hn'
  rcases hx with ⟨hk2, ev2, p2, hg2, hc2, hq2⟩ | ⟨-, hx⟩
  · left
    obtain ⟨ev3, p3, hg3, hc3, hm3⟩ := hk2.1
    rw [hg2] at hg3
    cases hg3
    rw [hc2] at hc3
    cases hc3
    obtain ⟨pc2, k2⟩ := ev2
    obtain ⟨m2, q2, v2⟩ := p2
    simp only at hm3 hq2
    subst hm3 hq2
    exact ⟨v2, j, pc2, k2, hg2, hc2, hk2⟩
  · exact .inr ((maskExited_iff voteClass X _ m n').mpr ⟨j, hx⟩)

/-- **A ballot's instance**: every lane of the member mask takes part with an input or exited
before it (`ballot_lane`), so the instance has its inputs. -/
theorem ballot_instance {K : Kernel} {A : List Assumption} (hX : Consistent L K A mem0 X)
    {g v pc m n : Nat} {a : Bool} {b : BitVec 32} (he : X.get (g, v) = some ⟨pc, .vote m a b⟩)
    (hK : X.MaskK voteClass (g, v) m n) :
    ∃ part, MaskInstance L voteClass X g m n .ballot part := by
  classical
  refine ⟨fun l => if h : m.testBit l = true ∧ ∃ v', BallotPart L X g m n l v' then
    some (Classical.choose h.2) else none, fun l hl => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · by_cases hp : ∃ v', BallotPart L X g m n l v'
    · have hc : m.testBit l = true ∧ ∃ v', BallotPart L X g m n l v' := ⟨hm, hp⟩
      obtain ⟨j, pc', k, hg', hc', hk'⟩ := Classical.choose_spec hc.2
      exact .inl ⟨j, pc', k, _, hg', hc', hk', dite_eq_left hc⟩
    · rcases ballot_lane hX he hK hl hm with h | h
      · exact absurd h hp
      · exact .inr ⟨h, dite_eq_right fun hc => hp hc.2⟩
  · exact dite_eq_right fun hc => by rw [hm] at hc; exact Bool.false_ne_true hc.1

/-- **A thread's own bit of its ballot is its predicate**, when its member mask names it. -/
theorem ballot_own {K : Kernel} {A : List Assumption} (hX : Consistent L K A mem0 X)
    {g v pc m : Nat} {a : Bool} {b : BitVec 32} (he : X.get (g, v) = some ⟨pc, .vote m a b⟩)
    (hbit : m.testBit (laneOf L g) = true) : b.getLsbD (laneOf L g) = a := by
  classical
  have hK : X.MaskK voteClass (g, v) m
      (((X.tr g).take v).countP fun ev => (voteClass ev.kind).any (·.mask == m)) :=
    ⟨⟨_, ⟨m, .ballot, a⟩, he, rfl, rfl⟩, rfl⟩
  set n := ((X.tr g).take v).countP fun ev => (voteClass ev.kind).any (·.mask == m)
  have hl32 : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hgl : g - laneOf L g + laneOf L g = g := by
    have : laneOf L g ≤ g := (Nat.mod_le _ _).trans (Nat.mod_le _ _)
    omega
  let part : Nat → Option Bool := fun l =>
    if l = laneOf L g then some a
    else if h : m.testBit l = true ∧ ∃ v', BallotPart L X g m n l v' then
      some (Classical.choose h.2)
    else none
  have hpart : MaskInstance L voteClass X g m n .ballot part := by
    intro l hl
    by_cases hlo : l = laneOf L g
    · subst hlo
      refine ⟨fun _ => .inl ⟨v, pc, _, a, by rw [hgl]; exact he, rfl, by rw [hgl]; exact hK,
        by simp [part]⟩, fun h => by rw [hbit] at h; cases h⟩
    refine ⟨fun hm => ?_, fun hm => by simp [part, hlo, hm]⟩
    by_cases hp : ∃ v', BallotPart L X g m n l v'
    · have hc : m.testBit l = true ∧ ∃ v', BallotPart L X g m n l v' := ⟨hm, hp⟩
      obtain ⟨j, pc', k, hg', hc', hk'⟩ := Classical.choose_spec hc.2
      exact .inl ⟨j, pc', k, _, hg', hc', hk',
        by simp only [part, hlo, ↓reduceIte, dite_eq_left hc]⟩
    · rcases ballot_lane hX he hK hl hm with h | h
      · exact absurd h hp
      · exact .inr ⟨h, by
          simp only [part, hlo, ↓reduceIte]
          exact dite_eq_right fun hc => hp hc.2⟩
  exact (hX.vote g v n pc m a b he hK part hpart _ hl32).1 a (by simp [part])

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- A correction thread's ballot event has the full member mask. -/
theorem corr_vote_mask {g v pc m : Nat} {a : Bool} {b : BitVec 32} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, v) = some ⟨pc, .vote m a b⟩) : m = 2 ^ 32 - 1 := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, -, -, -, hcode, hf, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  obtain ⟨site, i, tt, aw, aa, o'⟩ := d
  cases site
  case vote st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hcode.symm.trans Cert.Shard7.code_vote_0)
      exact fires_vote_mask hf rfl
    · obtain rfl := Option.some.inj (hcode.symm.trans Cert.Shard7.code_vote_1)
      exact fires_vote_mask hf rfl
  all_goals exfalso
  all_goals simp at hk

/-- **A thread's own bit of its ballot is its predicate.** -/
theorem corr_vote_own {g v pc m : Nat} {a : Bool} {b : BitVec 32} (_hg : g < L.threads)
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (he : X.get (g, v) = some ⟨pc, .vote m a b⟩) :
    b.getLsbD (laneOf L g) = a := by
  have hm := corr_vote_mask hpre hX ht hw hw' he
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  exact ballot_own hX he (by rw [hm, Nat.testBit_two_pow_sub_one]; simp [hlane])

/-- **`CorrValues.trip`**: past loop trip `t` of item `j`, the thread read the trip's factor; when
it is below one, the thread rescaled every column of its row. -/
theorem CorrValues_trip {g st j t e : Nat} (hg : g < L.threads) (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hst : st < 2) (ht1 : t + 1 < kvBlocks P)
    (hge : kvBlocks P * j + t + 2 ≤ pArr L X g st e) :
    ∃ r, ∃ bs : List (Option Byte), r < e ∧
      StatRead L X g st ((kvBlocks P + 1) * j + 1 + t) r bs ∧
      ∀ α : ℝ, F32Read bs α → α < 1 →
        (∀ k < e, ∀ pc a' (vals' : List Value),
          X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') →
        (∀ k < e, ∀ pc (ac : Acc) (bs' : List (Option Byte)),
          X.get (g, k) = some ⟨pc, .rd ac bs'⟩ → ∃ x, F32Read bs' x) →
        ∀ d < 128, ∃ y, CorrStored L X g st (kvBlocks P * j + t + 1) d y := by
  have hkv := corr_trips_eq hpre
  rw [← hkv] at ht1 hge ⊢
  -- the trip's O-free arrival
  set m := pReadyBar L (leadCta (ctaOf L g)) st
  obtain ⟨x, ev, hxe, hgx, hpx, hcx⟩ := exists_nthEv (X := X) (g := g) (p := arrivesOn m)
    (n := Correction.trips L * j + t + 1) (k := e) (by unfold pArr at hge; exact hge)
  obtain ⟨epc, ek⟩ := ev
  have hk : ∃ tx cnt rel sc, ek = .arrive m tx cnt rel sc := by
    cases ek <;> simp only [arrivesOn, sourceArrive, Bool.false_eq_true, decide_eq_true_eq] at hpx
    subst hpx
    exact ⟨_, _, _, _, rfl⟩
  obtain ⟨tx, cnt, rel, sc, rfl⟩ := hk
  obtain ⟨-, -, d, -, hc, hi, -, hs⟩ := corr_arrive hpre hX ht hw hw' hgx
  have hpa : arrivals m ((X.tr g).take x) = Correction.trips L * d.i +
      Correction.freePos L st d := by
    rw [show m = Correction.leadLoc L g (144 + 8 * st) from pReadyBar_lead L g st]
    exact hc.free st hst
  have hcx' : arrivals m ((X.tr g).take x) = Correction.trips L * j + t + 1 := hcx
  rcases hs with ⟨a0, -, hm⟩ | ⟨st', -, hm⟩ | ⟨st', hsd, hm⟩
  · simp only [m, Correction.ownLoc, pReadyBar, leadCta, Correction.sb, Loc.mk.injEq] at hm
    omega
  · simp only [m, Correction.ownLoc, pReadyBar, leadCta, Correction.sb, Loc.mk.injEq] at hm
    omega
  have hm' : pReadyBar L (leadCta (ctaOf L g)) st = Correction.leadLoc L g (144 + 8 * st'.val) :=
    hm
  rw [pReadyBar_lead] at hm'
  simp only [Correction.leadLoc, Loc.mk.injEq] at hm'
  obtain rfl : st = st'.val := by omega
  have htr := hi.trip
  have hst0 := hi.start
  obtain ⟨site, I, t', aw, aa, o⟩ := d
  simp only at hsd htr hst0 hpa
  rcases hsd with rfl | ⟨b0, rfl⟩
  · obtain rfl := hst0 (.inr (.inr ⟨st', rfl⟩))
    rw [hpa] at hcx'
    fin_cases st' <;> simp [Correction.freePos] at hcx'
  cases b0
  rotate_left
  · rw [hpa] at hcx'
    have hf : Correction.freePos L st'.val ⟨.oFree st' true, I, t', aw, aa, o⟩ =
        Correction.trips L := by fin_cases st' <;> simp [Correction.freePos]
    rw [hf] at hcx'
    exact absurd (by omega : Correction.trips L * I + Correction.trips L =
      Correction.trips L * j + (1 + t)) (trip_credit_ne ht1)
  have ht' := htr (by fin_cases st' <;> rfl)
  have hf : Correction.freePos L st'.val ⟨.oFree st' false, I, t', aw, aa, o⟩ = 1 + t' := by
    fin_cases st' <;> simp [Correction.freePos]
  rw [hpa, hf] at hcx'
  obtain ⟨rfl, rfl⟩ := trip_credit_inj (a := I) (b := j) ht' ht1 (by omega)
  -- the read of `α`
  obtain ⟨r, hr, pcr, ac, bs, hgr, hlr, hvr, hcr⟩ :=
    hc.rsSt st' (by unfold Correction.rsSite; exact .inr (.inr (.inr (.inr rfl))))
  rw [List.length_take] at hr
  have hrx : r < x := by omega
  rw [take_get hrx] at hgr
  rw [take_take_le hrx.le] at hcr
  obtain ⟨_, str, -, -, -, -, hcl'⟩ := corr_rd hpre hX ht hw hw' hgr
  have hstr : str = st' := by
    obtain ⟨-, hl2, -⟩ := hcl'
    rw [hlr] at hl2
    simp only [Correction.ownLoc, statsWord, Correction.sb, Loc.mk.injEq, Correction.rowOf,
      Correction.tidOf, rowOf] at hl2
    exact Fin.ext (by omega)
  subst hstr
  refine ⟨r, bs, by omega, ⟨pcr, ac, hgr, hcl', ?_⟩, ?_⟩
  · have hkw := corr_kOf hw hw'
    rw [corr_barOrd hpre hX ht hw hw' r (by omega),
      show warpOf L g - 5 + 4 * str.val = Correction.kOf L g + 3 + 4 * str.val by omega, hcr]
    ring
  intro α hbs hα hL hR dd hdd
  -- the vote of the trip
  obtain ⟨-, v, hv, mk, a, b, hgv, hpa', -, himp⟩ :=
    hc.rsVote str (by unfold Correction.rsAfterVote; exact .inr (.inr (.inr (.inr rfl))))
  obtain ⟨v0, hv1, hv2⟩ := hbs
  rw [hv1] at hvr
  injection hvr with hvr
  rw [← hvr, Correction.ltOne_fin hv2.2] at hpa'
  rw [List.length_take] at hv
  have hvx : v < x := by omega
  rw [take_get hvx] at hgv
  have hown := corr_vote_own hpre hX ht hg hw hw' hgv
  have hb : b ≠ 0 := by
    intro h0
    rw [h0, hpa'] at hown
    simp [hα] at hown
  obtain ⟨r', hr', pc', vals, hgs, hcs⟩ := himp rfl hb ⟨dd / 16, by omega⟩
  rw [List.length_take] at hr'
  have hrx' : r' < x := by omega
  rw [take_get hrx'] at hgs
  rw [take_take_le hrx'.le] at hcs
  obtain ⟨d', _, _, hc', -, hsd', -, hl, hvals⟩ := corr_tst_vals hpre hX ht hw hw' hgs
  obtain ⟨hF', hlo', α', ha'⟩ := rst_operands hpre hX ht hw hw' hc' hsd'
    (fun k hk => hL k (by omega)) (fun k hk => hR k (by omega))
  obtain ⟨y, hy⟩ := rs_f32 d' ((dd % 16) / 2) ((dd % 16) % 2) (by omega) hF' hlo' ha'
  refine ⟨y, r', _, dd % 16, vals, ⟨pc', hgs⟩, ?_, by omega, ?_, ?_⟩
  · rw [pArr, pReadyBar_lead, hcs]; ring
  · rw [tmem_column L g g _ _ (by omega)]
    simp only
    omega
  · rw [hvals _ (by omega), hy]

/-- **`ValueFacts.corr`**: every correction thread computes on the values it loaded. -/
theorem ValueFacts_corr {g : Nat} (hg : g < L.threads) (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) : CorrValues P L X g where
  rescale hs hst hq hp hin := CorrValues_rescale hpre hX ht hw hw' hs hst hq hp hin
  trip hst ht1 hge := CorrValues_trip hpre hX ht hg hw hw' hst ht1 hge
  final hW hst hhh hx hy hk hcov := CorrValues_final hpre hX ht hw hw' hW hst hhh hx hy hk hcov

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrTcAgree =====
/-! # The correction parts of `Cross.TcAgree`, `Cross.TcExitAgree` and `Cross.TcExitAbove`

A correction thread makes its warp-collective `tcgen05` events in blocks: a rescale of
twenty-five events after each vote with a nonzero ballot (per chunk a load, its wait and a
store; then the wait for the stores), and thirty-two events in each item's final part (per stage
and chunk a load and its wait). With `n` the trips and `V = 2 (n - 1)` the votes of an item,
`S m` the nonzero ballots among the thread's first `m`, the rescale of vote `m` of item `i` starts
at ordinal `25 S m + 32 i` and the final part of item `i` at `25 S (V (i + 1)) + 32 i`
(`corr_tc_pos`, from `Counts.tcColl`, `Counts.voteN` and `Counts.rsNz`).

The `k`-th ballots of the lanes of a warp are equal: no lane exits before its `k`-th ballot
(a lane exits after its `V T` ballots, `T` its items, `corr_no_vote_exit`), so each bit of either
ballot is the predicate of its lane (`ballot_eq`). The lanes' counts `S` therefore agree, and the
ordinal of an event fixes its block and its offset in the block (`blk_rr`, `blk_ff`, `blk_rf`):
the site, hence the position and the static operands, which name the warp's Tensor Memory lanes.
At its exit a lane has made `25 S (V T) + 32 T` of them, more than the ordinal of any. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Correction

/-- The static operands of a site's warp-collective `tcgen05` event. -/
@[expose] def tcStat (L : Launch) (g : Nat) : Site → TcKind
  | .rld s j | .fld s j => .ld (tmem L g (256 + 128 * s.val + 16 * j.val)) [] .s32x32b
  | .rst s j => .st (tmem L g (256 + 128 * s.val + 16 * j.val)) [] .s32x32b
  | .rwait _ => .waitSt
  | _ => .waitLd

/-- The offset of a rescale site's event in its rescale. -/
@[expose] def rsOff : Site → Nat
  | .rld _ j => 3 * j.val
  | .rldW _ j => 3 * j.val + 1
  | .rst _ j => 3 * j.val + 2
  | _ => 24

/-- The stage of a site. -/
@[expose] def stOf : Site → Nat
  | .rld s _ | .rldW s _ | .rst s _ | .rwait s | .fld s _ | .fldW s _ => s.val
  | _ => 0

/-- A site of a rescale. -/
@[expose] def IsRs (s : Site) : Prop :=
  (∃ st j, s = .rld st j) ∨ (∃ st j, s = .rldW st j) ∨ (∃ st j, s = .rst st j) ∨
    ∃ st, s = .rwait st

/-- A site of a final part with a warp-collective `tcgen05` event. -/
@[expose] def IsFin (s : Site) : Prop := (∃ st j, s = .fld st j) ∨ ∃ st j, s = .fldW st j

/-- **The sites of warp-collective `tcgen05` events**, with their static operands. -/
theorem tc_site {g pc : Nat} {kd : TcKind} {d : D} (hev : Ev L g d ⟨pc, .tc kd⟩) :
    (IsRs d.site ∨ IsFin d.site) ∧ tcStatic kd = tcStat L g d.site := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, i, t, aw, a, o⟩ := d
  cases site <;> simp only [Kind.tc.injEq, reduceCtorEq, exists_false, false_and] at hk
  all_goals try (obtain ⟨_, rfl⟩ := hk)
  all_goals first
    | exact ⟨.inl (.inl ⟨_, _, rfl⟩), rfl⟩
    | exact ⟨.inl (.inr (.inl ⟨_, _, rfl⟩)), rfl⟩
    | exact ⟨.inl (.inr (.inr (.inl ⟨_, _, rfl⟩))), rfl⟩
    | exact ⟨.inl (.inr (.inr (.inr ⟨_, rfl⟩))), rfl⟩
    | exact ⟨.inr (.inl ⟨_, _, rfl⟩), rfl⟩
    | exact ⟨.inr (.inr ⟨_, _, rfl⟩), rfl⟩

theorem vote_site {g pc m : Nat} {a : Bool} {b : BitVec 32} {d : D}
    (hev : Ev L g d ⟨pc, .vote m a b⟩) : ∃ st, d.site = .vote st := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, i, t, aw, a, o⟩ := d
  cases site <;> simp only [reduceCtorEq, exists_false, false_and] at hk
  all_goals exact ⟨_, rfl⟩

theorem rs_tc_facts {d : D} (h : IsRs d.site) :
    tcLack d = 25 - rsOff d.site ∧ rsOff d.site < 25 ∧ finTc d = 0 ∧ stOf d.site < 2 ∧
      votePos L 0 d + votePos L 1 d = 2 * d.t + stOf d.site + 1 ∧ d.site.inTrip = true ∧
      d.site.inItem = true := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only at h ⊢
  rcases h with ⟨st, j, rfl⟩ | ⟨st, j, rfl⟩ | ⟨st, j, rfl⟩ | ⟨st, rfl⟩ <;> fin_cases st <;>
    simp [tcLack, rsOff, finTc, stOf, votePos, Site.inTrip, Site.inItem] <;> omega

theorem fin_facts {d : D} (h : IsFin d.site) :
    tcLack d = 0 ∧ finTc d < 32 ∧ votePos L 0 d + votePos L 1 d = 2 * (trips L - 1) ∧
      d.site.inItem = true := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only at h ⊢
  rcases h with ⟨st, j, rfl⟩ | ⟨st, j, rfl⟩ <;> fin_cases st <;>
    simp [tcLack, finTc, votePos, Site.inItem] <;> omega

theorem vote_facts {d : D} {st : Fin 2} (h : d.site = .vote st) :
    votePos L 0 d + votePos L 1 d = 2 * d.t + st.val ∧ d.site.inTrip = true ∧
      d.site.inItem = true := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only at h ⊢
  subst h
  fin_cases st <;> simp [votePos, Site.inTrip, Site.inItem] <;> omega

theorem rs_site_eq {x y : Site} (hx : IsRs x) (hy : IsRs y) (hs : stOf x = stOf y)
    (ho : rsOff x = rsOff y) : x = y := by
  rcases hx with ⟨s, j, rfl⟩ | ⟨s, j, rfl⟩ | ⟨s, j, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases hy with ⟨s', j', rfl⟩ | ⟨s', j', rfl⟩ | ⟨s', j', rfl⟩ | ⟨s', rfl⟩ <;>
    simp only [stOf, rsOff] at hs ho <;>
    simp only [Site.rld.injEq, Site.rldW.injEq, Site.rst.injEq, Site.rwait.injEq, Fin.ext_iff,
      reduceCtorEq] <;> omega

theorem fin_site_eq {d d' : D} (hx : IsFin d.site) (hy : IsFin d'.site) (ho : finTc d = finTc d') :
    d.site = d'.site := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  obtain ⟨site', i', t', aw', a', o'⟩ := d'
  simp only at hx hy ho ⊢
  rcases hx with ⟨s, j, rfl⟩ | ⟨s, j, rfl⟩ <;> rcases hy with ⟨s', j', rfl⟩ | ⟨s', j', rfl⟩ <;>
    simp only [finTc] at ho <;>
    simp only [Site.fld.injEq, Site.fldW.injEq, Fin.ext_iff, reduceCtorEq] <;> omega

/-- A correction ballot event is a ballot event (`isBallot`). -/
theorem isVote_eq_isBallot : isVote = isBallot := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> rfl

end Correction

/-- The nonzero ballots among thread `g`'s first `m` ballot events. -/
@[expose] def vS (X : Execution) (g m : Nat) : Nat := (List.range m).countP (voteNz X g)

theorem vS_mono (g : Nat) {a b : Nat} (h : a ≤ b) : vS X g a ≤ vS X g b :=
  (List.range_sublist.2 h).countP_le

theorem vS_succ {g m : Nat} (hz : voteNz X g m = true) : vS X g (m + 1) = vS X g m + 1 := by
  simp [vS, List.range_succ, List.countP_append, hz]

theorem vS_congr {g h M : Nat} (hz : ∀ k < M, voteNz X g k = voteNz X h k) :
    vS X g M = vS X h M :=
  List.countP_congr fun k hk => by rw [hz k (List.mem_range.1 hk)]

/-! ### The arithmetic of the blocks -/

theorem lt_of_mul {V i i' m m' : Nat} (h1 : V * i ≤ m) (h2 : m ≤ m') (h3 : m' < V * (i' + 1)) :
    i ≤ i' := by
  have := Nat.lt_of_mul_lt_mul_left (a := V) (by omega : V * i < V * (i' + 1))
  omega

/-- Two rescale events with one ordinal are of one vote, at one offset. -/
theorem blk_rr {S : Nat → Nat} (hmono : ∀ a b, a ≤ b → S a ≤ S b) {V i i' m m' o o' N : Nat}
    (h1 : V * i ≤ m) (h2 : m < V * (i + 1)) (h1' : V * i' ≤ m') (h2' : m' < V * (i' + 1))
    (hz : S (m + 1) = S m + 1) (hz' : S (m' + 1) = S m' + 1) (ho : o < 25) (ho' : o' < 25)
    (hN : N = 25 * S m + 32 * i + o) (hN' : N = 25 * S m' + 32 * i' + o') : m = m' ∧ o = o' := by
  rcases Nat.lt_trichotomy m m' with h | rfl | h
  · have := lt_of_mul h1 h.le h2'
    have := hmono (m + 1) m' h
    omega
  · have := lt_of_mul h1 le_rfl h2'
    have := lt_of_mul h1' le_rfl h2
    omega
  · have := lt_of_mul h1' h.le h2
    have := hmono (m' + 1) m h
    omega

/-- Two final-part events with one ordinal are of one item, at one offset. -/
theorem blk_ff {S : Nat → Nat} (hmono : ∀ a b, a ≤ b → S a ≤ S b) {V i i' o o' N : Nat}
    (ho : o < 32) (ho' : o' < 32) (hN : N = 25 * S (V * (i + 1)) + 32 * i + o)
    (hN' : N = 25 * S (V * (i' + 1)) + 32 * i' + o') : i = i' ∧ o = o' := by
  rcases Nat.lt_trichotomy i i' with h | rfl | h
  · have := hmono _ _ (Nat.mul_le_mul_left V (show i + 1 ≤ i' + 1 by omega))
    omega
  · omega
  · have := hmono _ _ (Nat.mul_le_mul_left V (show i' + 1 ≤ i + 1 by omega))
    omega

/-- A rescale event and a final-part event have different ordinals. -/
theorem blk_rf {S : Nat → Nat} (hmono : ∀ a b, a ≤ b → S a ≤ S b) {V i i' m o o' N : Nat}
    (h1 : V * i ≤ m) (h2 : m < V * (i + 1)) (hz : S (m + 1) = S m + 1) (ho : o < 25)
    (ho' : o' < 32) (hN : N = 25 * S m + 32 * i + o)
    (hN' : N = 25 * S (V * (i' + 1)) + 32 * i' + o') : False := by
  rcases Nat.lt_or_ge i' i with h | h
  · have := hmono _ _ (show V * (i' + 1) ≤ m from
      (Nat.mul_le_mul_left V (show i' + 1 ≤ i by omega)).trans h1)
    omega
  · have := hmono _ _ (show m + 1 ≤ V * (i' + 1) from
      h2.trans_le (Nat.mul_le_mul_left V (by omega)))
    omega

theorem corr_items_eq {g h : Nat} (hs : SameWarp L g h) :
    Correction.items L g = Correction.items L h := by
  obtain ⟨⟨-, -, hc⟩, -⟩ := hs
  simp only [Correction.items, clusterOf, ctaOf]
  rw [hc]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **The block and the offset of a correction thread's warp-collective `tcgen05` event.** -/
theorem corr_tc_pos {g k pc : Nat} {kd : TcKind} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (he : X.get (g, k) = some ⟨pc, .tc kd⟩) :
    ∃ d : Correction.D, pc = d.site.pc ∧ tcStatic kd = Correction.tcStat L g d.site ∧
      d.i < Correction.items L g ∧
      ((Correction.IsRs d.site ∧ ∃ m, 2 * (Correction.trips L - 1) * d.i ≤ m ∧
          m < 2 * (Correction.trips L - 1) * (d.i + 1) ∧ m % 2 = Correction.stOf d.site ∧
          voteNz X g m = true ∧ m + 1 ≤ ((X.tr g).take k).countP Correction.isVote ∧
          ((X.tr g).take k).countP isTcColl =
            25 * vS X g m + 32 * d.i + Correction.rsOff d.site) ∨
        (Correction.IsFin d.site ∧
          2 * (Correction.trips L - 1) * (d.i + 1) ≤ ((X.tr g).take k).countP Correction.isVote ∧
          ((X.tr g).take k).countP isTcColl =
            25 * vS X g (2 * (Correction.trips L - 1) * (d.i + 1)) + 32 * d.i +
              Correction.finTc d ∧ Correction.finTc d < 32)) := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩
  · cases hk
  have hev := hev (by simp)
  obtain ⟨hcls, hst⟩ := Correction.tc_site hev
  have hpc : pc = d.site.pc := hev.1
  have hvN := hc.voteN
  have htc := hc.tcColl
  rw [countP_nz_take, ← Correction.isVote_eq_isBallot] at htc
  have hm2 : ∀ x y : Nat, 2 * (Correction.trips L - 1) * (x + y) =
      2 * (Correction.trips L - 1) * x + 2 * (Correction.trips L - 1) * y := fun x y => by ring
  rcases hcls with hr | hf
  · obtain ⟨hlack, hoff, hfin, hs2, hvp, htrip, hitem⟩ := Correction.rs_tc_facts (L := L) hr
    have htr := hi.trip htrip
    -- the vote of the rescale has a nonzero ballot
    have hz : voteNz X g (2 * (Correction.trips L - 1) * d.i +
        (2 * d.t + Correction.stOf d.site)) = true := by
      obtain ⟨v, hv, vpc, vm, va, vb, hget, hb, hcnt⟩ := hc.rsNz (by omega)
      have hvk : v < k := by rw [List.length_take] at hv; omega
      rw [take_get hvk] at hget
      rw [take_take_le hvk.le] at hcnt
      have hn := nthEv_eq (p := Correction.isVote) hget rfl
      rw [show ((X.tr g).take v).countP Correction.isVote =
        2 * (Correction.trips L - 1) * d.i + (2 * d.t + Correction.stOf d.site) by omega] at hn
      unfold voteNz
      rw [← Correction.isVote_eq_isBallot, hn, hget]
      simpa [isNzVote] using hb
    refine ⟨d, hpc, hst, hi.item hitem, .inl ⟨hr, 2 * (Correction.trips L - 1) * d.i +
      (2 * d.t + Correction.stOf d.site), by omega, ?_, ?_, hz, by omega, ?_⟩⟩
    · rw [hm2, Nat.mul_one]; omega
    · rw [Nat.mul_assoc]; omega
    · rw [show ((X.tr g).take k).countP Correction.isVote =
        2 * (Correction.trips L - 1) * d.i + (2 * d.t + Correction.stOf d.site) + 1 by omega,
        List.range_succ, List.countP_append, List.countP_singleton, hz] at htc
      unfold vS
      simp only [ite_true] at htc
      omega
  · obtain ⟨hlack, hfin, hvp, hitem⟩ := Correction.fin_facts (L := L) hf
    refine ⟨d, hpc, hst, hi.item hitem, .inr ⟨hf, ?_, ?_, hfin⟩⟩
    · rw [hm2, Nat.mul_one]; omega
    · rw [show ((X.tr g).take k).countP Correction.isVote =
        2 * (Correction.trips L - 1) * (d.i + 1) by rw [hm2, Nat.mul_one]; omega] at htc
      unfold vS
      omega

/-- A correction thread makes no mode vote. -/
theorem corr_no_voteMode {g k pc m : Nat} {mode : VoteMode} {a r : Bool} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, k) = some ⟨pc, .voteMode mode m a r⟩) : False := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩
  · cases hk
  obtain ⟨-, hk⟩ := hev (by simp)
  obtain ⟨site, i, tt, aw, aa, o'⟩ := d
  cases site <;> simp at hk

/-- A correction thread's votes with the full member mask are its ballot events. -/
theorem corr_maskCount {g k : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) :
    ((X.tr g).take k).countP (fun ev => (voteClass ev.kind).any (·.mask == 2 ^ 32 - 1)) =
      ((X.tr g).take k).countP Correction.isVote := by
  apply List.countP_congr
  intro ev hev
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hev)
  have he : X.get (g, i) = some ev := hi
  obtain ⟨pc, kd⟩ := ev
  cases kd
  case vote m a b =>
    have hm := corr_vote_mask hpre hX ht hw hw' he
    generalize (2 ^ 32 - 1 : Nat) = M at hm ⊢
    subst hm
    simp only [voteClass, Correction.isVote, Option.any_some, beq_self_eq_true]
  case voteMode mode m a r => exact (corr_no_voteMode hpre hX ht hw hw' he).elim
  all_goals rfl

/-- A correction thread's ballot event with `k` earlier ones has `k` below `V T`. -/
theorem corr_vote_bound {g j k pc m : Nat} {a : Bool} {b : BitVec 32} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, j) = some ⟨pc, .vote m a b⟩)
    (hcnt : ((X.tr g).take j).countP Correction.isVote = k) :
    k < 2 * (Correction.trips L - 1) * Correction.items L g := by
  rcases corr_origin hpre hX ht he hw hw' (fun _ _ h => by cases h) with ⟨p, -, hk⟩ |
    ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩
  · cases hk
  obtain ⟨st, hs⟩ := Correction.vote_site (hev (by simp))
  obtain ⟨hvp, htrip, hitem⟩ := Correction.vote_facts (L := L) hs
  have htr := hi.trip htrip
  have hit := hi.item hitem
  have hvN := hc.voteN
  have hle := Nat.mul_le_mul_left (2 * (Correction.trips L - 1)) (show d.i + 1 ≤ _ from hit)
  rw [Nat.mul_add, Nat.mul_one] at hle
  have := st.isLt
  omega

/-- At its exit a correction thread has made `V T` ballot events and `25 S (V T) + 32 T`
warp-collective `tcgen05` events. -/
theorem corr_exit_counts {y kk pc : Nat} (hw : 8 ≤ warpOf L y) (hw' : warpOf L y < 12)
    (he : X.get (y, kk) = some ⟨pc, .exit⟩) :
    ((X.tr y).take kk).countP Correction.isVote =
        2 * (Correction.trips L - 1) * Correction.items L y ∧
      ((X.tr y).take kk).countP isTcColl =
        25 * vS X y (2 * (Correction.trips L - 1) * Correction.items L y) +
          32 * Correction.items L y := by
  obtain ⟨d, -, hc, hi, hs⟩ := corr_exit_state hpre hX ht hw hw' he
  have hti := hi.tail (by rw [hs]; rfl) (by rw [hs]; simp) (by rw [hs]; simp)
    (fun _ => by rw [hs]; simp)
  have hvN := hc.voteN
  have htc := hc.tcColl
  rw [countP_nz_take, ← Correction.isVote_eq_isBallot] at htc
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only at hs hti hvN htc
  subst hs hti
  simp only [Correction.votePos, Correction.tcLack, Correction.finTc, Nat.add_zero] at hvN htc
  refine ⟨hvN, ?_⟩
  rw [hvN] at htc
  exact htc

/-- **No lane of a correction warp exits before the warp's `k`-th ballot.** -/
theorem corr_no_vote_exit {g y j k pc m : Nat} {a : Bool} {b : BitVec 32}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hs : SameWarp L g y)
    (he : X.get (g, j) = some ⟨pc, .vote m a b⟩)
    (hcnt : ((X.tr g).take j).countP Correction.isVote = k) :
    ¬ MaskExited voteClass X y (2 ^ 32 - 1) k := by
  rintro ⟨kk, pc', he', hle⟩
  have hwy : warpOf L y = warpOf L g := hs.2.symm
  have hb := corr_vote_bound hpre hX ht hw hw' he hcnt
  rw [corr_maskCount hpre hX ht (by omega) (by omega),
    (corr_exit_counts hpre hX ht (by omega) (by omega) he').1, ← corr_items_eq hs] at hle
  omega

/-- **The `k`-th ballots of two lanes of a correction warp are equally nonzero.** -/
theorem corr_voteNz_eq {g h j k pc m : Nat} {a : Bool} {b : BitVec 32}
    (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12) (hs : SameWarp L g h)
    (he : X.get (g, j) = some ⟨pc, .vote m a b⟩)
    (hcnt : ((X.tr g).take j).countP Correction.isVote = k) : voteNz X g k = voteNz X h k := by
  obtain rfl := corr_vote_mask hpre hX ht hw hw' he
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  have hK : X.MaskK voteClass (g, j) (2 ^ 32 - 1) k :=
    ⟨⟨_, ⟨_, .ballot, a⟩, he, rfl, rfl⟩, (corr_maskCount hpre hX ht hw hw').trans hcnt⟩
  have hlh : laneOf L h < 32 := Nat.mod_lt _ (by decide)
  have hbit : (2 ^ 32 - 1 : Nat).testBit (laneOf L h) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlh
  rcases ballot_lane hX he hK hlh hbit with ⟨v', j', pc', kd, he', hc', hK'⟩ | hx
  · rw [← sameWarp_lane L hs] at he' hK'
    obtain ⟨b', rfl⟩ : ∃ b', kd = .vote (2 ^ 32 - 1) v' b' := by
      cases kd with
      | vote m a b =>
        simp only [voteClass, Option.some.injEq, WarpPart.mk.injEq] at hc'
        obtain ⟨rfl, -, rfl⟩ := hc'
        exact ⟨_, rfl⟩
      | voteMode => exact (corr_no_voteMode hpre hX ht (by omega) (by omega) he').elim
      | _ => simp [voteClass] at hc'
    have hblk : L.block % 32 = 0 := by rw [hpre.block]
    obtain ⟨part, hpart⟩ := ballot_instance hX he hK
    have hbb := ballot_eq hX.vote hblk hs he hK he' hK' hpart
      (fun y hy => corr_no_vote_exit hpre hX ht hw hw' hy he hcnt)
    subst hbb
    have hc2 : ((X.tr h).take j').countP isBallot = k := by
      rw [← Correction.isVote_eq_isBallot, ← corr_maskCount hpre hX ht (by omega) (by omega)]
      exact hK'.2
    have h1 := nthEv_eq (p := isBallot) he rfl
    have h2 := nthEv_eq (p := isBallot) he' rfl
    rw [← Correction.isVote_eq_isBallot, hcnt, Correction.isVote_eq_isBallot] at h1
    rw [hc2] at h2
    unfold voteNz
    rw [h1, h2, he, he']
    rfl
  · exact absurd hx (by
      rw [← sameWarp_lane L hs]
      exact corr_no_vote_exit hpre hX ht hw hw' hs he hcnt)

/-- The lanes of a correction warp agree on the nonzero ballots among the first `M`, when one of
them made `M` ballot events. -/
theorem corr_vS_eq {g h kk M : Nat} (hw : 8 ≤ warpOf L g) (hw' : warpOf L g < 12)
    (hs : SameWarp L g h) (hM : M ≤ ((X.tr g).take kk).countP Correction.isVote) :
    vS X g M = vS X h M := by
  refine vS_congr fun k hk => ?_
  obtain ⟨j, e, -, he, hv, hc⟩ :=
    exists_nthEv (X := X) (p := Correction.isVote) (g := g) (k := kk) (n := k) (by omega)
  obtain ⟨epc, ek⟩ := e
  cases ek with
  | vote m a b => exact corr_voteNz_eq hpre hX ht hw hw' hs he hc
  | _ => simp [Correction.isVote] at hv

/-- **The correction part of `Cross.TcAgree`.** -/
theorem Cross.TcAgree_corr {g h k k' pc pc' n : Nat} {kd kd' : TcKind} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .tc kd⟩)
    (he' : X.get (h, k') = some ⟨pc', .tc kd'⟩) (hn : X.TcK (g, k) n) (hn' : X.TcK (h, k') n) :
    pc = pc' ∧ tcStatic kd = tcStatic kd' := by
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  have hhs : SameWarp L h g := ⟨⟨hs.1.2.1, hs.1.1, hs.1.2.2.symm⟩, hs.2.symm⟩
  obtain ⟨d, hpc, hst, hit, hA⟩ := corr_tc_pos hpre hX ht hw hw' he
  obtain ⟨d', hpc', hst', hit', hB⟩ := corr_tc_pos hpre hX ht (by omega) (by omega) he'
  have hN := hn.2
  have hN' := hn'.2
  have hmono : ∀ a b, a ≤ b → vS X g a ≤ vS X g b := fun a b => vS_mono g
  have htm : ∀ c, Correction.tmem L g c = Correction.tmem L h c := fun c => by
    simp only [Correction.tmem]
    rw [corr_kOf hw hw', corr_kOf (by omega) (by omega), hwh]
  have hstat : ∀ s, Correction.tcStat L g s = Correction.tcStat L h s := fun s => by
    cases s <;> simp only [Correction.tcStat, htm]
  suffices hsite : d.site = d'.site by
    refine ⟨by rw [hpc, hpc', hsite], ?_⟩
    rw [hst, hst', hsite, hstat]
  have hE : ∀ {M}, M ≤ ((X.tr h).take k').countP Correction.isVote → vS X h M = vS X g M :=
    fun hM => corr_vS_eq hpre hX ht (by omega) (by omega) hhs hM
  simp only at hN hN'
  rcases hA with ⟨hr, m, h1, h2, hm2, hz, hcm, hcnt⟩ | ⟨hf, hcm, hcnt, hfo⟩ <;>
    rcases hB with ⟨hr', m', h1', h2', hm2', hz', hcm', hcnt'⟩ | ⟨hf', hcm', hcnt', hfo'⟩
  · have hzS := vS_succ hz
    have hzS' : vS X g (m' + 1) = vS X g m' + 1 := by
      rw [← hE hcm', ← hE (by omega)]; exact vS_succ hz'
    rw [hE (by omega)] at hcnt'
    obtain ⟨rfl, ho⟩ := blk_rr hmono h1 h2 h1' h2' hzS hzS'
      (Correction.rs_tc_facts (L := L) hr).2.1 (Correction.rs_tc_facts (L := L) hr').2.1
      (hN.symm.trans hcnt) (hN'.symm.trans hcnt')
    exact Correction.rs_site_eq hr hr' (hm2.symm.trans hm2') ho
  · rw [hE hcm'] at hcnt'
    exact (blk_rf hmono h1 h2 (vS_succ hz) (Correction.rs_tc_facts (L := L) hr).2.1 hfo'
      (hN.symm.trans hcnt) (hN'.symm.trans hcnt')).elim
  · have hzS' : vS X g (m' + 1) = vS X g m' + 1 := by
      rw [← hE hcm', ← hE (by omega)]; exact vS_succ hz'
    rw [hE (by omega)] at hcnt'
    exact (blk_rf hmono h1' h2' hzS' (Correction.rs_tc_facts (L := L) hr').2.1 hfo
      (hN'.symm.trans hcnt') (hN.symm.trans hcnt)).elim
  · rw [hE hcm'] at hcnt'
    obtain ⟨-, ho⟩ := blk_ff hmono hfo hfo' (hN.symm.trans hcnt) (hN'.symm.trans hcnt')
    exact Correction.fin_site_eq hf hf' ho

/-- **The correction part of `Cross.TcExitAgree`.** -/
theorem Cross.TcExitAgree_corr {g h k k' pc pc' : Nat} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (he' : X.get (h, k') = some ⟨pc', .exit⟩) :
    ((X.tr g).take k).countP isTcColl = ((X.tr h).take k').countP isTcColl := by
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  obtain ⟨hv, hc⟩ := corr_exit_counts hpre hX ht hw hw' he
  obtain ⟨-, hc'⟩ := corr_exit_counts hpre hX ht (by omega) (by omega) he'
  rw [hc, hc', ← corr_items_eq hs, corr_vS_eq hpre hX ht hw hw' hs hv.ge]

/-- **The correction part of `Cross.TcExitAbove`.** -/
theorem Cross.TcExitAbove_corr {g h k k' pc n : Nat} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : SameWarp L g h) (he' : X.get (h, k') = some ⟨pc, .exit⟩)
    (hn : X.TcK (g, k) n) : n < ((X.tr h).take k').countP isTcColl := by
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  have hhs : SameWarp L h g := ⟨⟨hs.1.2.1, hs.1.1, hs.1.2.2.symm⟩, hs.2.symm⟩
  obtain ⟨⟨⟨epc, ek⟩, hx, hcl⟩, hN⟩ := hn
  obtain ⟨tk, rfl⟩ : ∃ tk, ek = .tc tk := by cases ek <;> simp_all [isTcColl]
  obtain ⟨hv, hc⟩ := corr_exit_counts hpre hX ht (by omega) (by omega) he'
  rw [hc, ← corr_items_eq hs, corr_vS_eq hpre hX ht (by omega) (by omega) hhs
    (by rw [hv, corr_items_eq hs])]
  simp only at hN
  subst hN
  have hmono : ∀ a b, a ≤ b → vS X g a ≤ vS X g b := fun a b => vS_mono g
  obtain ⟨d, -, -, hit, hA⟩ := corr_tc_pos hpre hX ht hw hw' hx
  have hle := Nat.mul_le_mul_left (2 * (Correction.trips L - 1))
    (show d.i + 1 ≤ Correction.items L g from hit)
  rcases hA with ⟨hr, m, -, h2, -, hz, -, hcnt⟩ | ⟨hf, -, hcnt, hfo⟩
  · have := hmono (m + 1) _ (h2.trans_le hle)
    have := vS_succ hz
    have := (Correction.rs_tc_facts (L := L) hr).2.1
    omega
  · have := hmono _ _ hle
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrPollRest =====
/-! # The correction part of `Cross.PollRest`

Two lanes `g`, `h` of a correction warp poll one position, `g` in an earlier round than `h`.

* At the tail's wait no lane has a successful poll there before (`corr_tail_round0`: such a poll
  leads to the end barrier's arrival, which a tail state has not made), so both rounds are zero.
* At the O-full and staging-free waits of item `i` the round is `i` (`corr_round_item`), so `h` is
  at a later item `i' > i`. Both are past the last sync of stage 0's statistics barrier of their
  items: `g` has made `G = (n + 1) (i + 1)` syncs of it, `h` more. The sync of `h` with ordinal
  `G` is before its poll and passed, so `g` has its sync of ordinal `G` too (every participant of
  a passed generation arrived, `Sources.member_arrival_any`; a lane that exited made all its
  syncs, `Cross.barExit_corr`). That sync of `g` is after its poll, and it is a witness of the
  return of `h`'s sync, which precedes `h`'s poll in the execution-dependency order
  (`arrive_sync_depBefore`).

The barrier's group and sources are a premise (`StatsGroup`: the statistics barriers' shape and
sources, `Stats.shape` and `Stats.sources`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The group of stage 0's statistics barrier of each correction warp. -/
@[expose] def StatsGroup (L : Launch) (X : Execution) : Prop :=
  ∀ k < 4, ∃ p : Finset Nat, NamedBar.Shape L (some 64) p (statsId 0 k) ∧
    NamedBar.Sources L X (some 64) p (statsId 0 k) ∧ 8 + k ∈ p

namespace Correction

end Correction

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- At an O-full or staging-free wait, the round is the item. -/
theorem corr_round_item {g k : Nat} {d : Correction.D} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hc : Correction.Counts L g d ((X.tr g).take k))
    (hi : Correction.Inv L g d)
    (hs : d.site = .oWait 0 ∨ d.site = .oWait 1 ∨ d.site = .fWait 0 ∨ d.site = .fWait 1) :
    pollRound d.site.pc ((X.tr g).take k) = d.i := by
  rcases hs with hs | hs | hs | hs
  · rw [hs, corr_round_eq hpre hX ht hw hw' (.inl ⟨rfl, rfl⟩)]
    have := hc.oFull 0 (by decide)
    simp only [Correction.oPos, hs] at this
    simpa using this
  · rw [hs, corr_round_eq hpre hX ht hw hw' (.inr (.inl ⟨rfl, rfl⟩))]
    have := hc.oFull 1 (by decide)
    simp only [Correction.oPos, hs] at this
    simpa using this
  · rw [hs, corr_round_eq hpre hX ht hw hw' (.inr (.inr ⟨rfl, rfl⟩))]
    have := hc.oFree 0 (by decide)
    simp only [Correction.fPos, hs] at this
    simpa using this
  · rw [hs]
    exact corr_round_f1 hpre hX ht hw hw' hc hi hs

/-- At the tail's wait, the thread has no successful poll there before. -/
theorem corr_tail_round0 {g k : Nat} {d : Correction.D} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.corr d))))
    (hc : Correction.Counts L g d ((X.tr g).take k)) (hs : d.site = .tailWait)
    (hk : k < (X.tr g).length) :
    pollRound Correction.Site.tailWait.pc ((X.tr g).take k) = 0 := by
  by_contra hne
  obtain ⟨j, hjk, e, hej, hq, -⟩ :=
    exists_nth (okPollAt Correction.Site.tailWait.pc) (X.tr g) (n := 0) (k := k)
      (by unfold pollRound at hne; omega)
  have he : X.get (g, j) = some e := hej
  obtain ⟨epc, ek⟩ := e
  cases ek <;> simp only [okPollAt, Bool.false_eq_true] at hq
  rename_i m p ok acq sc
  cases ok <;> simp only [Bool.false_eq_true, beq_iff_eq] at hq
  subst hq
  obtain ⟨d2, hσ2, -, -, hpc2, hs2⟩ := corr_wait hpre hX ht hw hw' he
  have h2 : d2.site = .tailWait := by
    rcases hs2 with ⟨st, hsd, -⟩ | ⟨st, hsd, -⟩ | ⟨hsd, -⟩
    · exact absurd (corr_wait_pc_inj (s := d2.site) (by fin_cases st <;> simp [hsd])
        (by simp) hpc2) (by rw [hsd]; simp)
    · exact absurd (corr_wait_pc_inj (s := d2.site) (by fin_cases st <;> simp [hsd])
        (by simp) hpc2) (by rw [hsd]; simp)
    · exact hsd
  have hsucc := corr_succ he hσ2
  have hσ3 : V5.Frame.stateAt (code L) X g (j + 1) =
      some (some (.inr (.corr { d2 with site := .barEnd }))) := by
    have : V5.Frame.stateAt (code L) X g (j + 1) = _ := hsucc
    rw [this]
    obtain ⟨site, i, tt, aw, a, o⟩ := d2
    simp only at h2
    subst h2
    rfl
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hjk) with hlt | heq
  · obtain ⟨e1, he1⟩ : ∃ e1, X.get (g, j + 1) = some e1 :=
      ⟨_, List.getElem?_eq_getElem (show j + 1 < (X.tr g).length by omega)⟩
    rcases corr_origin hpre hX ht he1 hw hw' (corr_noUb hpre hX hσ3 he1) with
      ⟨p0, hp0, -⟩ | ⟨d4, t, ins, o, hσ4, -, -, -, -, -, hev⟩
    · rw [hσ3] at hp0; cases hp0
    rw [hσ3] at hσ4
    simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ4
    subst hσ4
    obtain ⟨epc1, ek1⟩ := e1
    have hk1 : ek1 = .bar 2 (some 416) .arrive := by
      by_cases hx : ek1 = .exit
      · subst hx
        obtain ⟨d5, hσ5, -, -, hs5⟩ := corr_exit_state hpre hX ht hw hw' he1
        rw [hσ3] at hσ5
        simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ5
        rw [← hσ5] at hs5
        cases hs5
      · exact (hev hx).2
    subst hk1
    have h2a := hc.bar2.2
    simp only [Correction.bar2Arrive, hs] at h2a
    have hpos : 0 < barEvents 2 416 .arrive ((X.tr g).take k) := by
      unfold barEvents
      refine List.countP_pos_iff.mpr ⟨⟨epc1, .bar 2 (some 416) .arrive⟩, ?_, by simp [barIs]⟩
      exact List.mem_iff_getElem?.mpr ⟨j + 1, by rw [List.getElem?_take]; simp [hlt]; exact he1⟩
    omega
  · subst heq
    rw [hσ3] at hσ
    simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ
    rw [← hσ] at hs
    cases hs

omit hpre hX ht in
/-- **`bar.arrive` → `bar.sync` dependency.** An arrival of either form of one thread and a
passed `bar.sync` of another thread of the same CTA with the same ordinal: the arrival is a witness
of the `bar.sync`'s return (`Witness.of_ctaBarCounted`), which precedes the later events of its
thread. -/
theorem arrive_sync_depBefore {K : Kernel} {A : List Assumption} {count : Option Nat}
    {p : Finset Nat} {id : Nat} (hX : Consistent L K A mem0 X)
    (hS : NamedBar.Sources L X count p id) (hG : NamedBar.Shape L count p id)
    {g h i j after pc pc' : Nat} {cnt cnt' : Option Nat} {m : BarMode}
    (hsame : SameCta L g h) (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩)
    (hf : X.IsBarrier (h, j) id cnt' pc') (hpassed : j + 1 < (X.tr h).length)
    (hordinal : ((X.tr g).take i).countP (Execution.isBarId id) =
      ((X.tr h).take j).countP (Execution.isBarId id))
    (hafter : j < after) (hlen : after < (X.tr h).length) :
    DepBefore L K X (g, i) (h, after) := by
  have hke := hS.arrive_key_of_credit hX hG he hsame.1 hsame.2.2.symm hf hpassed
    hordinal.symm
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpassed
  have hkey := hS.arrival_key hX hG hf (CtaBarK.arrival hkf)
  simp only at hkey hke
  rw [hkey, ← hordinal] at hkf hdone
  obtain ⟨ic, hc⟩ := hdone
  have hw := Witness.of_ctaBarCounted hkf hc hke hsame.2.2
  exact .tail (.single (.inl (DepStep.of_witness L hw)))
    (.inl (DepStep.of_resumes L (Resumes.of_blocking (b := false) hf rfl ⟨rfl, hafter, hlen⟩)))

/-- **The correction part of `Cross.PollRest`**: two lanes of a correction warp polling at one
position in different rounds are ordered through stage 0's statistics barrier. -/
theorem Cross.PollRest_corr (hgrp : StatsGroup L X) {g h k k' pc p p' : Nat} {m m' : Loc}
    {ok ok' acq acq' : Bool} {sc sc' : MbarScope} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : SameWarp L g h)
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hr : pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k')) :
    ∃ a, k < a ∧ DepBefore L kernel X (g, a) (h, k') := by
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  have hk' : k' < (X.tr h).length := (List.getElem?_eq_some_iff.mp he').1
  obtain ⟨d, hσ, hc, hi, hpc, hsd⟩ := corr_wait hpre hX ht hw hw' he
  obtain ⟨d', hσ', hc', hi', hpc', hsd'⟩ := corr_wait hpre hX ht (by omega) (by omega) he'
  have h5 : ∀ {d : Correction.D}, ((∃ st : Fin 2, d.site = .oWait st ∧ True) ∨
      (∃ st : Fin 2, d.site = .fWait st ∧ True) ∨ d.site = .tailWait) →
      d.site = .oWait 0 ∨ d.site = .oWait 1 ∨ d.site = .fWait 0 ∨ d.site = .fWait 1 ∨
        d.site = .tailWait := by
    intro d hd
    rcases hd with ⟨st, hsd, -⟩ | ⟨st, hsd, -⟩ | hsd <;> (try fin_cases st) <;> simp [hsd]
  have hs5 := h5 (by
    rcases hsd with ⟨st, hsd, -⟩ | ⟨st, hsd, -⟩ | ⟨hsd, -⟩
    · exact .inl ⟨st, hsd, trivial⟩
    · exact .inr (.inl ⟨st, hsd, trivial⟩)
    · exact .inr (.inr hsd))
  have hs5' := h5 (d := d') (by
    rcases hsd' with ⟨st, hsd, -⟩ | ⟨st, hsd, -⟩ | ⟨hsd, -⟩
    · exact .inl ⟨st, hsd, trivial⟩
    · exact .inr (.inl ⟨st, hsd, trivial⟩)
    · exact .inr (.inr hsd))
  have hss := corr_wait_pc_inj hs5 hs5' (hpc.trans hpc'.symm)
  -- the tail: both rounds are zero
  by_cases htl : d.site = .tailWait
  · have := corr_tail_round0 hpre hX ht (g := h) (by omega) (by omega) hσ' hc' (hss ▸ htl) hk'
    rw [← hpc', ← hss, htl] at hr
    omega
  have hs4 : d.site = .oWait 0 ∨ d.site = .oWait 1 ∨ d.site = .fWait 0 ∨ d.site = .fWait 1 := by
    rcases hs5 with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h)), absurd h htl]
  have r1 := corr_round_item hpre hX ht hw hw' hc hi hs4
  have r2 := corr_round_item hpre hX ht (g := h) (by omega) (by omega) hc' hi' (hss ▸ hs4)
  rw [← hpc, hss] at hr
  rw [hss] at r1
  rw [r1, r2] at hr
  -- the syncs of stage 0's statistics barrier
  have hitem : d'.i < Correction.items L h := hi'.item (by rcases hss ▸ hs4 with h | h | h | h <;>
    rw [h] <;> rfl)
  have hitems : Correction.items L h = Correction.items L g := (corr_items_eq hs).symm
  set n := Correction.trips L with hn
  set id := statsId 0 (warpOf L g - 8) with hid
  have hid2 : id ≠ 2 := by simp only [hid, statsId]; omega
  have hkg := corr_kOf hw hw'
  have hkh := corr_kOf (g := h) (show 8 ≤ warpOf L h by omega) (show warpOf L h < 12 by omega)
  have hsp : ∀ {d : Correction.D}, (d.site = .oWait 0 ∨ d.site = .oWait 1 ∨ d.site = .fWait 0 ∨
      d.site = .fWait 1) → Correction.syncPos L 0 d = n + 1 := by
    intro d hd
    rcases hd with h | h | h | h <;> simp [Correction.syncPos, h, hn]
  have hG : barOrd X g k id = (n + 1) * (d.i + 1) := by
    rw [corr_barOrd hpre hX ht hw hw' k hid2,
      show id = Correction.kOf L g + 3 + 4 * 0 by simp only [hid, statsId]; omega,
      hc.sync 0 (by decide), hsp hs4]
    ring
  have hG' : barOrd X h k' id = (n + 1) * (d'.i + 1) := by
    rw [corr_barOrd hpre hX ht (by omega) (by omega) k' hid2,
      show id = Correction.kOf L h + 3 + 4 * 0 by simp only [hid, statsId]; omega,
      hc'.sync 0 (by decide), hsp (hss ▸ hs4)]
    ring
  have hlt : (n + 1) * (d.i + 1) < (n + 1) * (d'.i + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  -- `h`'s sync of ordinal `G`, before its poll
  obtain ⟨x, hxk, ev, hev, hq, hcnt⟩ := exists_nth (Execution.isBarId id) (X.tr h)
    (n := (n + 1) * (d.i + 1)) (k := k') (by unfold barOrd at hG'; omega)
  have hxe : X.get (h, x) = some ev := hev
  obtain ⟨xpc, xk⟩ := ev
  cases xk <;> simp only [Execution.isBarId, Bool.false_eq_true] at hq
  rename_i xid xcnt xm
  simp only [beq_iff_eq] at hq
  subst hq
  obtain ⟨h2, -⟩ | ⟨rfl, rfl, -⟩ := corr_bar hpre hX ht (g := h) (show 8 ≤ warpOf L h by omega)
    (show warpOf L h < 12 by omega) hxe
  · exact absurd h2 hid2
  obtain ⟨pp, hshape, hsrc, hmem⟩ := hgrp (warpOf L g - 8) (by omega)
  rw [← hid] at hshape hsrc
  have hxb : X.IsBarrier (h, x) id (some 64) xpc := hxe
  have hpassed : x + 1 < (X.tr h).length := by omega
  have hcta : g / L.block = h / L.block := hs.1.2.2
  have hwp : (g % L.block) / 32 ∈ pp := by
    have : (g % L.block) / 32 = 8 + (warpOf L g - 8) := by simp only [warpOf] at hw ⊢; omega
    rw [this]; exact hmem
  -- `g`'s sync of ordinal `G`
  obtain ⟨ig, pcg, mg, hgig, hcg⟩ := NamedBar.Sources.member_arrival_any hX hsrc hshape hxb
    hpassed hcta hwp (fun ⟨j, pcx, hex⟩ => by
      have htot := (Cross.barExit_corr hpre hX ht hw hw' hex).2 0 (by decide)
      have hlt2 : (n + 1) * (d.i + 1) < (X.tr g).countP (Execution.isBarId id) := by
        rw [htot, ← hitems]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      obtain ⟨y, -, ey, hey, hqy, hcy⟩ := exists_nth (Execution.isBarId id) (X.tr g)
        (n := (n + 1) * (d.i + 1)) (k := (X.tr g).length) (by rw [List.take_length]; exact hlt2)
      have hye : X.get (g, y) = some ey := hey
      obtain ⟨ypc, yk⟩ := ey
      cases yk <;> simp only [Execution.isBarId, Bool.false_eq_true] at hqy
      rename_i yid ycnt ym
      simp only [beq_iff_eq] at hqy
      subst hqy
      obtain ⟨h2, -⟩ | ⟨rfl, -, -⟩ := corr_bar hpre hX ht hw hw' hye
      · exact absurd h2 hid2
      exact ⟨y, ypc, ym, hye, by rw [hcy]; exact hcnt.symm⟩)
  obtain ⟨h2, -⟩ | ⟨-, hmg, -⟩ := corr_bar hpre hX ht hw hw' hgig
  · exact absurd h2 hid2
  subst hmg
  simp only at hcg
  rw [hcnt] at hcg
  -- it is after the poll
  have hkig : k < ig := by
    rcases Nat.lt_or_ge ig k with h1 | h1
    · have a1 := PTX.V5.Core.countP_take_succ (p := Execution.isBarId id) hgig
        (by simp [Execution.isBarId])
      have a2 := PTX.V5.Core.countP_take_mono (Execution.isBarId id) (X.tr g)
        (show ig + 1 ≤ k by omega)
      unfold barOrd at hG
      omega
    rcases Nat.lt_or_eq_of_le h1 with h2 | h2
    · exact h2
    · subst h2
      rw [he] at hgig
      cases hgig
  exact ⟨ig, by omega, arrive_sync_depBefore hX hsrc hshape hs.1 hgig hxb hpassed
    (by rw [hcg]; exact hcnt.symm) hxk hk'⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrOAccSt =====
/-! # A correction store and the rescale's wait (`OAccFacts.corr_st`)

A correction `tcgen05.st` is the store of rescale chunk `j` of stage `st` (`corr_tst`), in the
trip's credit `q = n i + 1 + t` of the stage's P-ready barrier, after the chunk's load in the
same credit (`Counts.rsLd`). From its state the machine runs through the rescale's sites (the
remaining chunks' loads, waits and stores) to the rescale's wait, each in the same item and trip
(`Correction.rs_next`); a chunk's wait may stop the machine. A later event that is neither a
`tcgen05` event nor undefined behaviour fires from a followed state (`V5.Frame.event_state`) that is
not a site of the rescale but the wait (whose event is a `tcgen05` event), so the rescale's
`wait::st` is before it, in the same credit (`OAccFacts_corr_st`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Correction

/-- A site of stage `st`'s rescale. -/
@[expose] def RsIn (st : Fin 2) (d : D) : Prop :=
  (∃ j, d.site = .rld st j) ∨ (∃ j, d.site = .rldW st j) ∨ (∃ j, d.site = .rst st j) ∨
    d.site = .rwait st

theorem rs_freePos {L : Launch} {st : Fin 2} {d : D} (h : RsIn st d) :
    freePos L st.val d = 1 + d.t := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only [RsIn] at h ⊢
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;> fin_cases st <;> simp [freePos]

/-- **A step from a rescale site before its wait** stops the machine or is at a site of the
rescale, in the same item and trip. -/
theorem rs_next {L : Launch} {g : Nat} {st : Fin 2} {d : D} {e : Event} (h : RsIn st d)
    (hne : d.site ≠ .rwait st) (hev : Ev L g d e) :
    next L g d e = none ∨
      ∃ d', next L g d e = some (some d') ∧ RsIn st d' ∧ d'.i = d.i ∧ d'.t = d.t := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨epc, ek⟩ := e
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only [RsIn] at h hne hk ⊢
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  · obtain ⟨vals, hk⟩ := hk
    subst hk
    exact .inr ⟨_, rfl, .inr (.inl ⟨j, rfl⟩), rfl, rfl⟩
  · simp only [next]
    split_ifs
    · exact .inr ⟨_, rfl, .inr (.inr (.inl ⟨j, rfl⟩)), rfl, rfl⟩
    · exact .inl rfl
  · simp only [next]
    split_ifs with hj
    · exact .inr ⟨_, rfl, .inl ⟨_, rfl⟩, rfl, rfl⟩
    · exact .inr ⟨_, rfl, .inr (.inr (.inr rfl)), rfl, rfl⟩
  · exact absurd rfl hne

/-- The event of a rescale site is a `tcgen05` event. -/
theorem rs_tc {L : Launch} {g : Nat} {st : Fin 2} {d : D} {e : Event} (h : RsIn st d)
    (hev : Ev L g d e) : ∃ tk, e.kind = .tc tk := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only [RsIn] at h
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;> simp only at hk
  · obtain ⟨vals, hk⟩ := hk; exact ⟨_, hk⟩
  · exact ⟨_, hk⟩
  · obtain ⟨vals, hk⟩ := hk; exact ⟨_, hk⟩
  · exact ⟨_, hk⟩

end Correction

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`OAccFacts.corr_st`**: a correction store of credit `q ≥ 1` writes its row of one stage's
accumulator, after a load of the same credit; every later event of the thread that is neither a
`tcgen05` event nor undefined behaviour comes after the rescale's `wait::st`, of the same
credit. -/
theorem OAccFacts_corr_st {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : 8 ≤ warpOf L h) (hw' : warpOf L h < 12) (hs : X.TSt (h, i) a vals .s32x32b) :
    ∃ st < 2, (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧ 1 ≤ pArr L X h st i ∧
      (∃ i' a' vals', i' < i ∧ X.TLd (h, i') a' vals' .s32x32b ∧
        (∀ j < vals'.length, InO st (tcDataCell32 L h a' j)) ∧
          pArr L X h st i' = pArr L X h st i) ∧
      ∀ e, NonTcAfter X h i e →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          pArr L X h st w = pArr L X h st i := by
  obtain ⟨pc, he⟩ := hs
  obtain ⟨d, st, j0, hσ, hc, hi, hsd, rfl, hl⟩ := corr_tst hpre hX ht hw hw' he
  have hrs : Correction.RsIn st d := .inr (.inr (.inl ⟨j0, hsd⟩))
  have hcell : ∀ j < 16, InO st.val
      (tcDataCell32 L h (Correction.tmem L h (256 + 128 * st.val + 16 * j0.val)) j) := by
    intro j hj
    have hcol := tmem_column L h h (256 + 128 * st.val + 16 * j0.val) j (by omega)
    simp only [InO, hcol]
    omega
  -- the credit of a state of the rescale
  have hq : ∀ {q : Nat} {dq : Correction.D}, Correction.Counts L h dq ((X.tr h).take q) →
      Correction.RsIn st dq → dq.i = d.i → dq.t = d.t →
      pArr L X h st.val q = Correction.trips L * d.i + (1 + d.t) := by
    intro q dq hcq hr hi' ht'
    rw [pArr, pReadyBar_lead, hcq.free st.val st.isLt, Correction.rs_freePos hr, hi', ht']
  have hqi := hq hc hrs rfl rfl
  refine ⟨st.val, st.isLt, fun j hj => hcell j (by omega), by rw [hqi]; omega, ?_, ?_⟩
  · -- the chunk's load in the same credit
    obtain ⟨r, hr, pcl, hgl, hcl⟩ := hc.rsLd st j0 (by unfold Correction.rsChunk; exact .inr hsd)
    rw [List.length_take] at hr
    have hri : r < i := by omega
    rw [take_get hri] at hgl
    rw [take_take_le hri.le] at hcl
    obtain ⟨_, _, _, -, -, -, -, -, hlen⟩ := corr_tld hpre hX ht hw hw' hgl
    refine ⟨r, _, d.o, hri, ⟨pcl, hgl⟩, fun j hj => hcell j (by omega), ?_⟩
    rw [hqi, pArr, pReadyBar_lead, hcl]
  · rintro e ⟨hie, ev, hev, hnt, hnu⟩
    have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
    -- along the rescale: a site of it, or past its wait
    have hR : ∀ m, i + m ≤ e →
        (∃ w pc, i < w ∧ w < i + m ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          pArr L X h st.val w = pArr L X h st.val i) ∨
        ∃ dq : Correction.D, V5.Frame.stateAt (code L) X h (i + m) = some (some (.inr (.corr dq))) ∧
          Correction.RsIn st dq ∧ dq.i = d.i ∧ dq.t = d.t := by
      intro m
      induction m with
      | zero => intro _; exact .inr ⟨d, hσ, hrs, rfl, rfl⟩
      | succ m ih =>
        intro hle
        rcases ih (by omega) with ⟨w, pcw, h1, h2, h3, h4⟩ | ⟨dq, hσq, hr, hiq, htq⟩
        · exact .inl ⟨w, pcw, h1, by omega, h3, h4⟩
        -- the event at `i + m`
        have hlen : i + m < (X.tr h).length := by
          have : e < (X.tr h).length := (List.getElem?_eq_some_iff.mp hev).1
          omega
        obtain ⟨eq, heq⟩ : ∃ eq, X.get (h, i + m) = some eq :=
          ⟨_, List.getElem?_eq_getElem hlen⟩
        rcases corr_origin hpre hX ht heq hw hw' (corr_noUb hpre hX hσq heq) with
          ⟨p0, hp0, -⟩ | ⟨dq', t, ins, o, hσq', hcq, -, -, -, -, hevq⟩
        · rw [hσq] at hp0; cases hp0
        rw [hσq] at hσq'
        simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσq'
        subst hσq'
        have hnx : eq.kind ≠ .exit := by
          intro hx
          obtain ⟨epc, ek⟩ := eq
          simp only at hx
          subst hx
          obtain ⟨d5, hσ5, -, -, hs5⟩ := corr_exit_state hpre hX ht hw hw' heq
          rw [hσq] at hσ5
          simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ5
          rw [← hσ5] at hs5
          rcases hr with ⟨_, h5⟩ | ⟨_, h5⟩ | ⟨_, h5⟩ | h5 <;> rw [h5] at hs5 <;> cases hs5
        have hevq' := hevq hnx
        by_cases hw8 : dq.site = .rwait st
        · -- the rescale's wait
          have hk := hevq'.2
          obtain ⟨epc, ek⟩ := eq
          simp only [hw8] at hk
          subst hk
          have him : 0 < m := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0
              rw [Nat.add_zero, hσ] at hσq
              simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσq
              rw [← hσq, hsd] at hw8
              cases hw8
            · exact h0
          exact .inl ⟨i + m, epc, by omega, by omega, heq, by rw [hq hcq hr hiq htq, hqi]⟩
        · have hsucc := corr_succ heq hσq
          rcases Correction.rs_next hr hw8 hevq' with hn | ⟨d', hn, hr', hi', ht'⟩
          · -- the machine stopped: no followed state after it
            exfalso
            have hnone : V5.Frame.stateAt (code L) X h (i + m + 1) = none := by
              have : V5.Frame.stateAt (code L) X h (i + m + 1) = _ := hsucc
              rw [this, hn]; rfl
            obtain ⟨dz, hz⟩ := V5.Frame.event_state hC hX ht hev
              (fun pc f hf => hnu f (by rw [hf]))
            rw [V5.Frame.stateAt_none_mono hnone (show i + m + 1 ≤ e by omega)] at hz
            cases hz
          · refine .inr ⟨d', ?_, hr', by rw [hi', hiq], by rw [ht', htq]⟩
            have : V5.Frame.stateAt (code L) X h (i + m + 1) = _ := hsucc
            rw [show i + (m + 1) = i + m + 1 by omega, this, hn]
            rfl
    rcases hR (e - i) (by omega) with ⟨w, pcw, h1, h2, h3, h4⟩ | ⟨dq, hσq, hr, -, -⟩
    · exact ⟨w, pcw, h1, by omega, h3, h4⟩
    · -- the event at `e` would be a `tcgen05` event
      exfalso
      rw [show i + (e - i) = e by omega] at hσq
      rcases corr_origin hpre hX ht hev hw hw' (fun pc f hf => hnu f (by rw [hf])) with
        ⟨p0, hp0, -⟩ | ⟨dq', t, ins, o, hσq', -, -, -, -, -, hevq⟩
      · rw [hσq] at hp0; cases hp0
      rw [hσq] at hσq'
      simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσq'
      subst hσq'
      have hnx : ev.kind ≠ .exit := by
        intro hx
        obtain ⟨epc, ek⟩ := ev
        simp only at hx
        subst hx
        obtain ⟨d5, hσ5, -, -, hs5⟩ := corr_exit_state hpre hX ht hw hw' hev
        rw [hσq] at hσ5
        simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ5
        rw [← hσ5] at hs5
        rcases hr with ⟨_, h5⟩ | ⟨_, h5⟩ | ⟨_, h5⟩ | h5 <;> rw [h5] at hs5 <;> cases hs5
      obtain ⟨tk, htk⟩ := Correction.rs_tc hr (hevq hnx)
      exact hnt tk htk

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsCorrStops =====
/-! # The correction part of `Cross.NextStopsAtExitOrBadRead`

The correction machine stops (`next = none`) at the exit, or where a step on a value it reads
faults:

* at a load of `α`, a word the comparison `α < 1` rejects; at a load of `l`, a word that does
  not rebuild; a canonical single-precision float passes both (`ltOneE_fin`);
* at the credit after a load of `l`, a word the reciprocal rejects; the word read earlier
  (`Counts.finSt`) is a canonical float, whose reciprocal is a number (`recipE_fin`);
* at a chunk's wait, the products' check (`chunkOk`, and at a final chunk the conversions'
  check `finOk`): it passes when the chunk's values are single-precision floats (a load with
  other values is a `BadRead`, `Counts.rsLd`, `Counts.finLd`) and the pair's halves read as
  numbers (`chunkOk_of`, `finOk_of`): the factor is a canonical word (`Counts.rsSt`), a payload
  or a 32-bit pattern that packs with itself into two copies of itself (`split_join_bits`);
  the reciprocal of a canonical row sum `l` is the payload `1 / l'` (`split_fcPair`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Correction

/-- The sites where the machine can stop. -/
theorem next_none {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e)
    (hn : next L g d e = none) :
    d.site = .exit ∨ (∃ st, d.site = .ldA st) ∨ (∃ st, d.site = .ldL st) ∨ d.site = .credit 4 ∨
      d.site = .credit 5 ∨ (∃ st j, d.site = .rldW st j) ∨ ∃ st j, d.site = .fldW st j := by
  obtain ⟨-, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals simp only [next, nextItem, afterTrip] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals simp_all

end Correction

/-- The products' check passes for sixteen single-precision floats and a pair whose halves read
as numbers. -/
theorem chunkOk_of {o : List Value} {c : Value} {y0 y1 : ℝ} (ho : F32s o) (hl : o.length = 16)
    (h1 : valFloat .f32 (splitValue 64 c).1 = .ok y0)
    (h2 : valFloat .f32 (splitValue 64 c).2 = .ok y1) : Correction.chunkOk o c = true := by
  unfold Correction.chunkOk
  rw [List.all_eq_true]
  intro q hq
  have hq8 := List.mem_range.mp hq
  obtain ⟨x, hx⟩ := ho _ (List.getElem_mem (show 2 * q < o.length by omega))
  obtain ⟨y, hy⟩ := ho _ (List.getElem_mem (show 2 * q + 1 < o.length by omega))
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show 2 * q < o.length by omega),
    List.getElem?_eq_getElem (show 2 * q + 1 < o.length by omega), Option.getD_some,
    Option.getD_some, hx, hy]
  have hj : splitValue 64 (joinValue (.float .f32 x) (.float .f32 y)) =
      (.float .f32 x, .float .f32 y) := split_join_l rfl
  rw [Correction.mulE_fin2 (by rw [hj]; exact valFloat_fl x) (by rw [hj]; exact valFloat_fl y)
    h1 h2]
  rfl

/-- The final check passes for sixteen single-precision floats and a pair whose halves read as
numbers: the products are numbers, which convert to halves. -/
theorem finOk_of {o : List Value} {c : Value} {y0 y1 : ℝ} (ho : F32s o) (hl : o.length = 16)
    (h1 : valFloat .f32 (splitValue 64 c).1 = .ok y0)
    (h2 : valFloat .f32 (splitValue 64 c).2 = .ok y1) : Correction.finOk o c = true := by
  unfold Correction.finOk
  rw [chunkOk_of ho hl h1 h2, Bool.true_and, List.all_eq_true]
  intro q hq
  have hq8 := List.mem_range.mp hq
  obtain ⟨x, hx⟩ := ho _ (List.getElem_mem (show 2 * q < o.length by omega))
  obtain ⟨y, hy⟩ := ho _ (List.getElem_mem (show 2 * q + 1 < o.length by omega))
  have hp : Correction.prodV o c q = .pair (.float .f32 (x * y0)) (.float .f32 (y * y1)) := by
    unfold Correction.prodV
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 2 * q < o.length by omega),
      List.getElem?_eq_getElem (show 2 * q + 1 < o.length by omega), Option.getD_some,
      Option.getD_some, hx, hy]
    have hj : splitValue 64 (joinValue (.float .f32 x) (.float .f32 y)) =
        (.float .f32 x, .float .f32 y) := split_join_l rfl
    exact okVal_of_ok (Correction.mulE_fin2 (by rw [hj]; exact valFloat_fl x)
      (by rw [hj]; exact valFloat_fl y) h1 h2)
  rw [hp]
  simp only [splitValue]
  rw [cvtPairE_of_valFloat (va := .float .f32 _) (vb := .float .f32 _) (valFloat_fl _)
    (valFloat_fl _)]
  rfl

/-- The halves of a canonical factor word packed with itself read as the factor. -/
theorem rcPair_halves {d : Correction.D} {x : ℝ} (h : F32Val d.aw x) :
    valFloat .f32 (splitValue 64 (Correction.rcPair d)).1 = .ok x ∧
      valFloat .f32 (splitValue 64 (Correction.rcPair d)).2 = .ok x := by
  rw [rcPair_split h, h.2]
  exact ⟨rfl, rfl⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

omit hpre hX ht in
/-- A correction thread's read that is not a `BadRead` reads a canonical float. -/
theorem corr_read_ok {g j pc : Nat} {a : Acc} {bs : List (Option Byte)} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, j) = some ⟨pc, .rd a bs⟩)
    (hb : ¬ BadRead L X g j) : ∃ x, F32Read bs x := by
  by_contra hn
  exact hb (.inr (.inl ⟨pc, a, bs, he, hw, hw', hn⟩))

omit hpre hX ht in
/-- A load that is not a `BadRead` returns single-precision floats. -/
theorem load_ok {g j pc a : Nat} {vals : List Value}
    (he : X.get (g, j) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) (hb : ¬ BadRead L X g j) :
    F32s vals := by
  by_contra hn
  exact hb (.inl ⟨pc, a, vals, he, hn⟩)

/-- **The correction part of `Cross.NextStopsAtExitOrBadRead`.** -/
theorem Cross.NextStops_corr {g i : Nat} {d : Correction.D} {e : Event} (hg : g < L.threads)
    (hσ : St L X g i = some (some (.inr (.corr d)))) (he : X.get (g, i) = some e)
    (hn : (code L g).next (.inr (.corr d)) e = none) :
    (∃ pc, e = ⟨pc, .exit⟩) ∨ ∃ j ≤ i, BadRead L X g j := by
  have hσ' : V5.Frame.stateAt (code L) X g i = some (some (.inr (.corr d))) := hσ
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hwr := role_warp_run hpre hg (V5.Frame.trace (C := code L) hC hX hg) i (.corr d) hσ'
  obtain ⟨hw, hw'⟩ : 8 ≤ warpOf L g ∧ warpOf L g < 12 := hwr
  have hn' : Correction.next L g d e = none := by
    simp only [code] at hn
    cases h : Correction.next L g d e with
    | none => rfl
    | some o => rw [h] at hn; cases hn
  by_cases hx : ∃ pc, e = ⟨pc, .exit⟩
  · exact .inl hx
  right
  by_contra hbad
  have hok : ∀ j ≤ i, ¬ BadRead L X g j := fun j hj hb => hbad ⟨j, hj, hb⟩
  rcases corr_origin hpre hX ht he hw hw' (corr_noUb hpre hX hσ' he) with
    ⟨p0, hp0, -⟩ | ⟨d', t, ins, o, hσ'', hc, hi, -, -, -, hev⟩
  · rw [hσ'] at hp0; cases hp0
  rw [hσ'] at hσ''
  simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at hσ''
  subst hσ''
  have hnx : e.kind ≠ .exit := fun h => hx ⟨e.pc, by obtain ⟨epc, ek⟩ := e; simp_all⟩
  have hevE := hev hnx
  have hsites := Correction.next_none hevE hn'
  obtain ⟨-, hk⟩ := hevE
  -- the earlier read and load named by the invariant are not `BadRead`s
  have hrd : ∀ {r : Nat} {pc : Nat} {ac : Acc} {bs : List (Option Byte)},
      r < ((X.tr g).take i).length → ((X.tr g).take i)[r]? = some ⟨pc, .rd ac bs⟩ →
      ∃ x, F32Read bs x := by
    intro r pc ac bs hr hget
    rw [List.length_take] at hr
    rw [take_get (by omega)] at hget
    exact corr_read_ok hw hw' hget (hok r (by omega))
  have hld : ∀ {r : Nat} {pc a : Nat} {vals : List Value},
      r < ((X.tr g).take i).length → ((X.tr g).take i)[r]? = some ⟨pc, .tc (.ld a vals .s32x32b)⟩ →
      F32s vals ∧ vals.length = 16 := by
    intro r pc a vals hr hget
    rw [List.length_take] at hr
    rw [take_get (by omega)] at hget
    obtain ⟨_, _, _, -, -, -, -, -, hlen⟩ := corr_tld hpre hX ht hw hw' hget
    exact ⟨load_ok hget (hok r (by omega)), hlen⟩
  obtain ⟨epc, ek⟩ := e
  obtain ⟨site, ii, tt, aw, aa, oo⟩ := d
  cases site <;> simp only at hk
  all_goals try (simp [Correction.next] at hn'; done)
  case ldA st =>
    obtain ⟨ac, bs, rfl, -⟩ := hk
    obtain ⟨x, v, hv, hF⟩ := corr_read_ok hw hw' he (hok i le_rfl)
    simp [Correction.next, hv, Correction.ltOneE_fin hF.2] at hn'
  case ldL st =>
    obtain ⟨ac, bs, rfl, -⟩ := hk
    obtain ⟨x, v, hv, hF⟩ := corr_read_ok hw hw' he (hok i le_rfl)
    simp [Correction.next, hv] at hn'
  case credit a =>
    fin_cases a <;> simp [Correction.next] at hn'
    · obtain ⟨r, hr, pc, ac, bs, hget, -, hreb, -⟩ :=
        hc.finSt 0 (.inl ⟨rfl, rfl⟩)
      obtain ⟨x, v, hv, hF⟩ := hrd hr hget
      rw [hv] at hreb
      injection hreb with hreb
      subst hreb
      simp [Correction.recipE_fin hF.2] at hn'
    · obtain ⟨r, hr, pc, ac, bs, hget, -, hreb, -⟩ :=
        hc.finSt 1 (.inr (.inl ⟨rfl, rfl⟩))
      obtain ⟨x, v, hv, hF⟩ := hrd hr hget
      rw [hv] at hreb
      injection hreb with hreb
      subst hreb
      simp [Correction.recipE_fin hF.2] at hn'
  case rldW st j =>
    obtain ⟨r, hr, pc, hget, -⟩ := hc.rsLd st j (.inl rfl)
    obtain ⟨ho, hl⟩ := hld hr hget
    obtain ⟨r', hr', pc', ac, bs, hget', -, hreb, -⟩ :=
      hc.rsSt st (.inr (.inr (.inl ⟨j, .inl rfl⟩)))
    obtain ⟨x, v, hv, hF⟩ := hrd hr' hget'
    rw [hv] at hreb
    injection hreb with hreb
    subst hreb
    obtain ⟨h1, h2⟩ := rcPair_halves (d := ⟨.rldW st j, ii, tt, v, aa, oo⟩) hF
    have hch := chunkOk_of ho hl h1 h2
    simp only [Correction.next, hF.bytes_eq, hch, and_self, ↓reduceIte, reduceCtorEq] at hn'
  case fldW st j =>
    obtain ⟨r, hr, pc, hget, -⟩ := hc.finLd st j (.inl rfl)
    obtain ⟨ho, hl⟩ := hld hr hget
    obtain ⟨r', hr', pc', ac, bs, hget', -, hreb, -⟩ := hc.finSt st (by
      unfold Correction.finStat Correction.finRecip Correction.finChunk
      exact .inr (.inr (.inr (.inr (.inr ⟨j, .inl rfl⟩)))))
    obtain ⟨x, v, hv, hF⟩ := hrd hr' hget'
    rw [hv] at hreb
    injection hreb with hreb
    subst hreb
    have hsp := split_fcPair ⟨.fldW st j, ii, tt, v, aa, oo⟩ hF.2
    have hch := finOk_of ho hl (c := Correction.fcPair ⟨.fldW st j, ii, tt, v, aa, oo⟩)
      (by rw [hsp]; exact valFloat_fl _) (by rw [hsp]; exact valFloat_fl _)
    simp only [Correction.next, hch, ↓reduceIte, reduceCtorEq] at hn'
  all_goals first
    | (subst hk; simp [Correction.next] at hn'; done)
    | (obtain ⟨_, hk⟩ := hk; subst hk; simp [Correction.next] at hn'; done)
    | (obtain ⟨_, _, _, hk⟩ := hk; subst hk; simp [Correction.next] at hn'; done)
    | (subst hk; exact hnx rfl)
    | (simp at hsites)

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLoaderWarp =====
/-! # The loader's part of the warp-level premises

No loader site is a `tcgen05` instruction (`kernel_tc_pcs`, `Loader.site_not_tc`), so a thread
of warp 14 makes no `tcgen05` event (`Cross.loader_no_tc`), and no named-barrier event
(`bar_warp13`). The premises `TcAgree`, `TcExitAgree`, `TcExitAbove` and `BarAgree` hold for
two lanes of warp 14 vacuously or with both counts zero. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader

/-- The kernel's `tcgen05` instructions. -/
abbrev tcPcs : List Nat :=
  Ref.Sites.tmemAlloc.toList ++ Ref.Sites.mma.toList ++ Ref.Sites.tcCommit.toList ++
    Ref.Sites.tmemRelinquish.toList ++ Ref.Sites.tmemDealloc.toList ++ Ref.Sites.tmemLoad.toList ++
    Ref.Sites.tmemStore.toList ++ Ref.Sites.tmemWait.toList

theorem kernel_tc_pcs : OpPcsFast kernel.code tcAnyOp tcPcs = true := by
  decide +kernel

theorem site_not_tc (s : Site) : s.pc ∉ tcPcs := by
  cases s <;> site_decide

end Loader

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A thread of warp 14 makes no `tcgen05` event.** -/
theorem Cross.loader_no_tc {g k pc : Nat} {kd : TcKind} (hw : warpOf L g = 14) :
    X.get (g, k) ≠ some ⟨pc, .tc kd⟩ := by
  intro he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  have hop : tcAnyOp ins.op = true := by
    by_contra hne
    exact fires_notTc (by simpa using hne) hf kd rfl
  exact Loader.site_not_tc d.site (OpPcsFast.mem Loader.kernel_tc_pcs hc hop)

/-- A thread of warp 14 makes no warp-collective `tcgen05` event. -/
theorem Cross.loader_tcColl {g k : Nat} {ev : Event} (hw : warpOf L g = 14)
    (he : X.get (g, k) = some ev) : isTcColl ev = false := by
  obtain ⟨pc, kd⟩ := ev
  cases kd <;> try rfl
  exact absurd he (Cross.loader_no_tc hpre hX ht hw)

theorem Cross.loader_tcColl_count {g k : Nat} (hw : warpOf L g = 14) :
    ((X.tr g).take k).countP isTcColl = 0 := by
  refine List.countP_eq_zero.mpr fun ev hev => ?_
  obtain ⟨j, -, hj⟩ := get_of_mem_take hev
  simp [Cross.loader_tcColl hpre hX ht hw hj]

/-- **`Cross.TcAgree` for warp 14**: vacuous. -/
theorem Cross.TcAgree_loader : ∀ {g h k k' pc pc' n : Nat} {kd kd' : TcKind} {d d' : ThreadD},
    warpOf L g = 14 → SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .tc kd⟩ → X.get (h, k') = some ⟨pc', .tc kd'⟩ →
    X.TcK (g, k) n → X.TcK (h, k') n → pc = pc' ∧ tcStatic kd = tcStatic kd' := by
  intro g h k k' pc pc' n kd kd' d d' hw _ _ _ he
  exact absurd he (Cross.loader_no_tc hpre hX ht hw)

/-- **`Cross.TcExitAgree` for warp 14**: both lanes exit with no `tcgen05` event. -/
theorem Cross.TcExitAgree_loader : ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD},
    warpOf L g = 14 → SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
    ((X.tr g).take k).countP isTcColl = ((X.tr h).take k').countP isTcColl := by
  intro g h k k' pc pc' d d' hw hs _ _ _ _
  rw [Cross.loader_tcColl_count hpre hX ht hw,
    Cross.loader_tcColl_count hpre hX ht (by have := hs.2; simp only [warpOf] at hw ⊢; omega)]

/-- **`Cross.TcExitAbove` for warp 14**: vacuous. -/
theorem Cross.TcExitAbove_loader : ∀ {g h k k' pc n : Nat} {d d' : ThreadD},
    warpOf L g = 14 → SameWarp L g h →
    St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (h, k') = some ⟨pc, .exit⟩ → X.TcK (g, k) n →
    n < ((X.tr h).take k').countP isTcColl := by
  intro g h k k' pc n d d' hw _ _ _ _ hK
  obtain ⟨⟨ev, he, hc⟩, -⟩ := hK
  rw [Cross.loader_tcColl hpre hX ht hw he] at hc
  cases hc

/-- **`Cross.BarAgree` for warp 14**: vacuous (no thread of warps 13-15 makes a named-barrier
event, `bar_warp13`). -/
theorem Cross.BarAgree_loader : ∀ {g h i j : Nat} {x y : Event}, warpOf L g = 14 →
    SameWarp L g h → X.get (g, i) = some x → X.get (h, j) = some y →
    Execution.isBar x = true → Execution.isBar y = true →
    ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar →
      x = y := by
  intro g h i j x y hw _ hx _ hbx _ _
  obtain ⟨pc, kd⟩ := x
  cases kd <;> simp only [Execution.isBar, Bool.false_eq_true] at hbx
  have := Cross.bar_warp13 hpre hX ht hx
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaReg =====
/-! # The MMA warp never returns to its register request

The MMA warp's successor function never yields its `setmaxnreg` site (`Mma.next_ne_setMaxReg`):
its successor site is that of the site table `sStep` (`next_eq`), which names `setMaxReg` for no
site and outcome (`check_noReg`). This is the MMA warp's part of `Cross.NoRegReentry`
(`Cross.NoRegReentry_mma`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Mma

/-- No step of the site table enters the register request. -/
theorem check_noReg : allSites.all (fun s => [false, true].all fun x => [false, true].all fun y =>
    !(match (sStep s x y).1 with | .setMaxReg => true | _ => false)) = true := by
  decide +kernel

/-- The MMA warp's successor is never its register request. -/
theorem next_ne_setMaxReg {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) : d'.site ≠ .setMaxReg := by
  intro h
  have hc := all_of check_noReg d.site (outcome L g e) (cond L g d)
  rw [← (next_eq hn).1, h] at hc
  simp at hc

end Mma

/-- **The MMA warp's part of `Cross.NoRegReentry`**: a step from an MMA state never reaches a
register request. -/
theorem Cross.NoRegReentry_mma {L : Launch} {g : Nat} {d : Mma.D} {r' : Role} {e : Event}
    (h : (code L g).next (.inr (.mma d)) e = some (some (.inr r'))) :
    nextKind (.inr r') ≠ .reg := by
  simp only [code] at h
  rcases hm : Mma.next L g d e with _ | _ | d'
  · rw [hm] at h
    cases h
  · rw [hm] at h
    cases h
  · rw [hm] at h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Sum.inr.injEq] at h
    subst h
    have hs := Mma.next_ne_setMaxReg hm
    simp only [nextKind]
    cases hd : d'.site <;> simp_all [mmaKind]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaUb =====
/-! # The MMA warp's sites are not undefined behaviour

At every site of the MMA warp, the instruction's event is not undefined behaviour
(`Mma.tmpl_ok`, the MMA warp's part of `Cross.SitesTmplOk`):

* the polls, the commits, the hand-off arrival and the MMAs fire the event of their site
  (`site_event`), which is no undefined behaviour;
* the register request, the relinquishment and the return are plain (`plainOk_tmpl`);
* the elections have the immediate full mask (`elect_imm_ok`) and the broadcasts shuffle a
  32-bit register with the full mask (`shfl_imm_ok`);
* the two `bar.sync 2, 416` are barrier events (`fires_barSyncN_imm`);
* the allocation and the read-back address the base word of the thread's CTA, a 4-aligned shared
  word (`tcAlloc_off_ok`, `ld_off_ok`);
* the deallocation reads 512 columns and the carried address, which has a bit pattern there
  (`tcDealloc_regBits_ok`; the machine's `BaseOk`, part of its state invariant). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **No site of the MMA warp has an undefined-behaviour template** (the role's `tmplOk`; the
machine's invariant includes `BaseOk`). -/
theorem tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState} {ins : Instr}
    (h : AtD L g d t) (hi : (machine L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (f : Fault) : eventTmpl asms L g t ins.op ≠ .ub f :=
  tmplOk hpre hg d t ins h hi hc f

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

/-- **The MMA warp's part of `Cross.SitesTmplOk`**: at an MMA state of the composed machine,
the site's instruction has no undefined-behaviour template. -/
theorem Cross.SitesTmplOk_mma {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {g : Nat} (hg : g < L.threads) (d : Mma.D) (t : TState) (ins : Instr)
    (hat : (code L g).AtD (.inr (.mma d)) t) (hi : (code L g).inv (.inr (.mma d)))
    (hc : kernel.code[(code L g).pc (.inr (.mma d))]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  Mma.tmpl_ok hpre hg hat hi hc f

end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaStop =====
/-! # Where the MMA warp's machine stops

The MMA warp's part of `Cross.NextStopsAtExitOrBadRead` (`Cross.NextStops_mma`). An event at a
followed MMA state fires from its site's instruction (`V5.Frame.fired_site`):

* an event that ends the thread is the exit, since no MMA site has an undefined-behaviour
  template (`Mma.tmpl_ok`);
* a continuing event is of its site's kind, so `Mma.next` rejects it only at the read-back,
  when its bytes rebuild to nothing, or at the hand-off poll, when the carried address has no
  bit pattern (`Mma.next_none_site`). The first is a read the machine does not follow; for the
  second, the carried address is the value the read-back's bytes rebuild to
  (`Mma.Counts.baseRead`), so that read is one. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

namespace Mma

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem mma_fires_elect {A : List Assumption} {t u : TState} {pc : Nat} {e : Event}
    {ty : Option DType} {dst : Option Nat} {p : Nat} {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e
      (some u)) :
    ∃ mk inst ld, e.kind = .elect mk inst ld := by
  have hrule : WarpInstr.rule ⟨.elect, ty, [dst, some p], [], some mask⟩ = some .threadElect :=
    rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl] at hf
  split at hf
  · simp [Fires] at hf
  · split_ifs at hf
    · obtain ⟨inst, ld, rfl, -⟩ := hf
      exact ⟨_, inst, ld, rfl⟩
    · simp [Fires] at hf

private theorem mma_fires_shfl {A : List Assumption} {t u : TState} {pc : Nat} {e : Event}
    {mode : ShflMode} {ty : Option DType} {d : Nat} {a b c mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl mode, ty, [some d], [a, b, c], some mask⟩))
      e (some u)) :
    ∃ av bv cv recv ok, e.kind = .shfl mode av bv cv recv ok := by
  have hrule : WarpInstr.rule ⟨.shfl mode, ty, [some d], [a, b, c], some mask⟩ =
      some .threadShfl := by cases mode <;> rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl] at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, -⟩ := hf
      exact ⟨_, _, _, recv, ok, rfl⟩
    · simp [Fires] at hf
    · simp [Fires] at hf
  all_goals simp [Fires] at hf

/-- **The successor function rejects a continuing event** only at the read-back, when its
bytes rebuild to nothing, or at the hand-off poll, when the carried address has no bit
pattern. -/
theorem next_none_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t u : TState}
    {ins : Instr} {e : Event} (h : AtD L g d t) (hi : (machine L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u))
    (hn : next L g d e = none) :
    (d.site = .ldBase ∧ ∃ a bs, e.kind = .rd a bs ∧ ∀ v, rebuild 3 bs ≠ .ok v) ∨
      (d.site = .waitDealloc ∧ d.base.regBits = none) := by
  have hev := site_event hpre hg (d := d) h hi hc hf
  obtain ⟨site, i, tt, base⟩ := d
  cases site with
  | qWait k =>
    obtain ⟨ok, acq, sc, hk⟩ := hev
    simp only [next, hk] at hn
    split_ifs at hn
  | kvWait k =>
    obtain ⟨ok, acq, sc, hk⟩ := hev
    simp only [next, hk] at hn
    split_ifs at hn
  | pWait k =>
    obtain ⟨ok, acq, sc, hk⟩ := hev
    simp only [next, hk] at hn
    split_ifs at hn
  | p2Wait k lead =>
    obtain ⟨ok, acq, sc, hk⟩ := hev
    simp only [next, hk] at hn
    split_ifs at hn
  | waitDealloc =>
    obtain ⟨ok, acq, sc, hk⟩ := hev
    simp only [next, hk] at hn
    split_ifs at hn with hok hb
    exact .inr ⟨rfl, Option.not_isSome_iff_eq_none.mp hb⟩
  | ldBase =>
    obtain ⟨a, bs, hk, -⟩ := ldBase_site hpre rfl h hc hf
    refine .inl ⟨rfl, a, bs, hk, fun v hv => ?_⟩
    simp [next, hk, hv] at hn
  | shflQ =>
    code_at hc
    subst hc
    obtain ⟨av, bv, cv, recv, ok, hk⟩ := mma_fires_shfl hf
    simp only [next, hk] at hn
    split_ifs at hn
  | shfl k =>
    fin_cases k <;> code_at hc <;> subst hc <;>
      obtain ⟨av, bv, cv, recv, ok, hk⟩ := mma_fires_shfl hf <;>
      simp only [next, hk] at hn <;> split_ifs at hn
  | elM b =>
    fin_cases b <;> code_at hc <;> subst hc <;>
      obtain ⟨mk, inst, ld, hk⟩ := mma_fires_elect hf <;> simp [next, hk] at hn
  | elC c =>
    fin_cases c <;> code_at hc <;> subst hc <;>
      obtain ⟨mk, inst, ld, hk⟩ := mma_fires_elect hf <;> simp only [next, hk] at hn <;>
      split_ifs at hn
  | exit =>
    code_at hc
    subst hc
    simp [eventTmpl, Fires] at hf
  | _ => first | (simp only [next] at hn; simp at hn) | (simp only [next] at hn; split_ifs at hn)

end Mma

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The MMA warp's part of `Cross.NextStopsAtExitOrBadRead`.** -/
theorem Cross.NextStops_mma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) :
    ∀ {g i : Nat} {d : Mma.D} {e : Event}, g < L.threads →
      St L X g i = some (some (.inr (.mma d))) → X.get (g, i) = some e →
      (code L g).next (.inr (.mma d)) e = none →
      (∃ pc, e = ⟨pc, .exit⟩) ∨ ∃ j ≤ i, BadRead L X g j := by
  intro g i d e hg hσ he hn
  have hσ' : V5.Frame.stateAt (code L) X g i = some (some (.inr (.mma d))) := hσ
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ :=
    V5.Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ' (.inl rfl)
  have hn' : Mma.next L g d e = none := by
    simpa [code, Option.map_eq_none_iff] using hn
  have hw : warpOf L g = 12 := Cross.role_of_state hpre hX hg hσ'
  cases o with
  | none =>
    rcases fires_none_ends hf with ⟨f, hk⟩ | hk
    · obtain ⟨pc, k⟩ := e
      simp only at hk
      subst hk
      exact absurd (fires_ub hf rfl) (Mma.tmpl_ok hpre hg hat hinv hc f)
    · exact .inl ⟨e.pc, by rw [← hk]⟩
  | some u =>
    rcases Mma.next_none_site hpre hg hat hinv hc hf hn' with
      ⟨hs, a, bs, hk, hbs⟩ | ⟨hs, hb⟩
    · have hloc := Mma.ldBase_site hpre hs hat hc hf
      obtain ⟨a', bs', hk', hl, hsz⟩ := hloc
      rw [hk] at hk'
      obtain ⟨rfl, rfl⟩ := Kind.rd.inj hk'
      refine .inr ⟨i, le_refl i, .inr (.inr (.inl ⟨e.pc, a, bs, ?_, hw, hl, hsz,
        fun v hv => absurd hv (hbs v)⟩))⟩
      rw [he, ← hk]
    · have hi : i < (X.tr g).length := by
        by_contra hc'
        have he' : (X.tr g)[i]? = some e := he
        rw [List.getElem?_eq_none (by omega)] at he'
        cases he'
      have hJ : Mma.Counts L g d ((X.tr g).take i) :=
        RunInv.holds hpre hX hg (roleJ_run hpre hg) hi hσ'
      obtain ⟨x, hx, a, bs, hk, hl, hsz, hr⟩ := hJ.baseRead (by rw [hs]; decide)
      obtain ⟨j, hj, hxj⟩ := mem_take_get hx
      refine .inr ⟨j, by omega, .inr (.inr (.inl ⟨x.pc, a, bs, ?_, hw, hl, hsz,
        fun v hv => ?_⟩))⟩
      · rw [hxj, ← hk]
      · rw [hr] at hv
        obtain rfl := Except.ok.inj hv
        exact hb

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaWarp =====
/-! # The lanes of the MMA warp agree on their barrier and Tensor Memory events

A lane of warp 12 makes no named-barrier event but its two `bar.sync 2, 416` and no
warp-collective `tcgen05` event but its three paired Tensor Memory operations: its prologue's
events are of other kinds, and of its role's sites only the two `bar.sync 2` are barrier
instructions and none is a Tensor Memory load, store or wait (`mma_event_class`). So the `n`-th
barrier event of every lane is the same `bar.sync` (`Cross.BarAgree_mma`), and every lane exits
after three collective events, more than the ordinal of any (`Cross.TcExitAgree_mma`,
`Cross.TcExitAbove_mma`). The `n`-th collective event of every lane is the same operation at
the same site; the deallocation frees the column every lane read back from the base word, which
is lane 0's address store when the base-word protocol gives the read value
(`TmemAlloc.BaseRead`; `Cross.TcAgree_mma`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- No site of the MMA role is a Tensor Memory load, store or wait. -/
theorem Mma.tcData_ops : Mma.OpsOff (fun _ => false) tcDataOp := by
  unfold Mma.OpsOff
  decide +kernel

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **An event of warp 12** is a barrier event exactly when it is one on barrier 2, and a
warp-collective `tcgen05` event exactly when it is a paired Tensor Memory operation. -/
theorem mma_event_class {g j : Nat} {x : Event} (hw : warpOf L g = 12) (he : X.get (g, j) = some x)
    :
    Execution.isBar x = Execution.isBarId 2 x ∧ isTcColl x = Tmem.Pair.isTmemOp x := by
  obtain ⟨pc, k⟩ := x
  by_cases hend : EventEnds ⟨pc, k⟩
  · rcases hend with ⟨f, h⟩ | h <;> simp only at h <;> subst h <;>
      simp [Execution.isBar, Execution.isBarId, isTcColl, Tmem.Pair.isTmemOp]
  by_cases hp : Prologue.ProKind k
  · cases k <;> simp_all [Prologue.ProKind, Execution.isBar, Execution.isBarId, isTcColl,
      Tmem.Pair.isTmemOp]
  obtain ⟨d, t, ins, u, -, -, -, -, -, -, hc, hf⟩ := mma_state_cont hpre hX ht he hw hp hend
  have hb := Mma.bar2_site hpre hc hf
  have hd := Mma.tcData_ops.op (s := d.site) rfl hc
  refine ⟨?_, ?_⟩
  · cases hx : Execution.isBar ⟨pc, k⟩
    · cases hy : Execution.isBarId 2 ⟨pc, k⟩
      · rfl
      · simp [Execution.isBar, Execution.isBarId] at hx hy
        cases k <;> simp_all
    · have hk : ∃ id c m, k = .bar id c m := by
        cases k <;> simp_all [Execution.isBar]
      obtain ⟨id, c, m, rfl⟩ := hk
      have hop := fires_bar_op hf rfl
      cases hs : d.site.isBar2
      · rw [Mma.bar_ops.op hs hc] at hop
        cases hop
      · have : Mma.bar2Ev d.site (Mma.outcome L g ⟨pc, .bar id c m⟩) = true := by
          obtain ⟨site, _⟩ := d
          cases site <;> simp_all [Mma.Site.isBar2, Mma.bar2Ev]
        rw [hb.1, this]
  · cases k with
    | tc kd =>
      cases kd
      all_goals first
        | rfl
        | (exfalso
           have := fires_tcData_op hf (by simp [isTcData])
           rw [hd] at this
           cases this)
    | _ => rfl

/-- The barrier events of warp 12 before a position are those on barrier 2, and its collective
`tcgen05` events its paired Tensor Memory operations. -/
theorem mma_counts_class {g : Nat} (hw : warpOf L g = 12) (k : Nat) :
    ((X.tr g).take k).countP Execution.isBar = ((X.tr g).take k).countP (Execution.isBarId 2) ∧
      ((X.tr g).take k).countP isTcColl = Tmem.Pair.tmemOps ((X.tr g).take k) := by
  have hcl : ∀ x ∈ (X.tr g).take k, Execution.isBar x = Execution.isBarId 2 x ∧
      isTcColl x = Tmem.Pair.isTmemOp x := fun x hx => by
    obtain ⟨j, -, hj⟩ := mem_take_get hx
    exact mma_event_class hpre hX ht hw hj
  refine ⟨List.countP_congr fun x hx => by rw [(hcl x hx).1], ?_⟩
  exact List.countP_congr fun x hx => by rw [(hcl x hx).2]

/-- A barrier event of warp 12 is its first or its second `bar.sync 2, 416`. -/
theorem mma_bar_event {g i : Nat} {x : Event} (hw : warpOf L g = 12) (he : X.get (g, i) = some x)
    (hb : Execution.isBar x = true) :
    (x = ⟨Mma.Site.bar0.pc, .bar 2 (some 416) .sync⟩ ∧
        ((X.tr g).take i).countP Execution.isBar = 0) ∨
      (x = ⟨Mma.Site.bar1.pc, .bar 2 (some 416) .sync⟩ ∧
        ((X.tr g).take i).countP Execution.isBar = 1) := by
  have h2 : Execution.isBarId 2 x = true := by
    rw [← (mma_event_class hpre hX ht hw he).1, hb]
  have hk : ∃ c m, x.kind = .bar 2 c m := by
    obtain ⟨pc, k⟩ := x
    cases k <;> simp_all [Execution.isBarId]
  obtain ⟨c, m, hk⟩ := hk
  obtain ⟨d, t, ins, u, -, hJ, -, -, -, -, hc, hf⟩ :=
    mma_state_cont hpre hX ht he hw (by rw [hk]; simp [Prologue.ProKind])
      (by rintro (⟨f, h⟩ | h) <;> rw [hk] at h <;> cases h)
  have hkind := (Mma.bar2_site hpre hc hf).2 h2
  have hpc := fires_pc hf
  have hcnt := hJ.bar2
  rw [← (mma_counts_class hpre hX ht hw i).1] at hcnt
  have hb2 := (Mma.bar2_site hpre hc hf).1
  rw [h2] at hb2
  obtain ⟨site, _⟩ := d
  obtain ⟨pc', k'⟩ := x
  simp only at hkind hpc
  subst hkind hpc
  cases site <;> simp [Mma.bar2Ev] at hb2
  · exact .inl ⟨rfl, hcnt⟩
  · exact .inr ⟨rfl, hcnt⟩

/-- **`Cross.BarAgree`, for warp 12.** -/
theorem Cross.BarAgree_mma :
    ∀ {g h i j : Nat} {x y : Event}, SameWarp L g h → warpOf L g = 12 → X.get (g, i) = some x →
      X.get (h, j) = some y → Execution.isBar x = true → Execution.isBar y = true →
      ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar →
      x = y := by
  intro g h i j x y hs hw he he' hx hy hc
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  rcases mma_bar_event hpre hX ht hw he hx with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases mma_bar_event hpre hX ht hw' he' hy with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    first | rfl | omega

/-- **`Cross.TcExitAgree`, for warp 12.** -/
theorem Cross.TcExitAgree_mma :
    ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, SameWarp L g h → warpOf L g = 12 →
      St L X g k = some (some d) → St L X h k' = some (some d') →
      X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
      ((X.tr g).take k).countP isTcColl = ((X.tr h).take k').countP isTcColl := by
  intro g h k k' pc pc' d d' hs hw _ _ he he'
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  rw [(mma_counts_class hpre hX ht hw k).2, (mma_counts_class hpre hX ht hw' k').2,
    TmemFacts_exit hpre hX ht hs.1.1 hw he, TmemFacts_exit hpre hX ht hs.1.2.1 hw' he']

/-- **`Cross.TcExitAbove`, for warp 12.** -/
theorem Cross.TcExitAbove_mma :
    ∀ {g h k k' pc n : Nat} {d d' : ThreadD}, SameWarp L g h → warpOf L g = 12 →
      St L X g k = some (some d) → St L X h k' = some (some d') →
      X.get (h, k') = some ⟨pc, .exit⟩ → X.TcK (g, k) n →
      n < ((X.tr h).take k').countP isTcColl := by
  intro g h k k' pc n d d' hs hw _ _ he' ⟨⟨ev, hev, hcol⟩, hn⟩
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  rw [(mma_counts_class hpre hX ht hw' k').2, TmemFacts_exit hpre hX ht hs.1.2.1 hw' he', ← hn,
    (mma_counts_class hpre hX ht hw k).2]
  rw [(mma_event_class hpre hX ht hw hev).2] at hcol
  obtain ⟨pce, ke⟩ := ev
  unfold Tmem.Pair.isTmemOp at hcol
  split at hcol
  · rename_i grp dst act hk
    simp only at hk
    subst hk
    exact Tmem.Pair.lt_of_tmemShape (TmemFacts_event hpre hX ht hs.1.1 hev).2.2.1
  · cases hcol

/-- **A warp-collective `tcgen05` event of warp 12** is its `n`-th paired Tensor Memory operation,
at the site `n` names; a deallocation frees the column its carried address register holds. -/
theorem mma_tc_coll {g k pc n : Nat} {kd : TcKind} (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .tc kd⟩) (hK : X.TcK (g, k) n) :
    ∃ (d : Mma.D) (t : TState), Mma.Counts L g d ((X.tr g).take k) ∧ n = Mma.tmemA d.site ∧
      pc = d.site.pc ∧
      ((d.site = .alloc ∧ kd = .resource .two (some (Mma.baseAt L g)) (.alloc 512)) ∨
        (d.site = .relinquish ∧ kd = .resource .two none .relinquish) ∨
        (d.site = .dealloc ∧ t.regs 379 = some d.base ∧ ∃ v,
          readBits L g t 32 (.reg 379) = .ok v ∧ kd = .resource .two none (.dealloc v.toNat 512)))
    := by
  obtain ⟨⟨ev, hev, hcol⟩, hn⟩ := hK
  rw [he] at hev
  obtain rfl := Option.some.inj hev
  rw [(mma_event_class hpre hX ht hw he).2] at hcol
  have hk : ∃ grp dst act, kd = .resource grp dst act := by
    cases kd <;> simp_all [Tmem.Pair.isTmemOp]
  obtain ⟨grp, dst, act, rfl⟩ := hk
  obtain ⟨-, d, t, ins, u, hJ, -, -, -, h, hc, hf⟩ := tmem_state hpre hX ht he
  have hn' : n = Mma.tmemA d.site := by
    rw [← hn, (mma_counts_class hpre hX ht hw k).2, hJ.tmem]
  refine ⟨d, t, hJ, hn', fires_pc hf, ?_⟩
  rcases tmem_site hpre h hc hf with ⟨hd, rfl, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩ | ⟨hd, rfl, -⟩
  · exact .inl ⟨hd, rfl⟩
  · refine .inr (.inl ⟨hd, ?_⟩)
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hd hc hf
    subst hd
    code_at hc
    subst hc
    obtain ⟨-, rfl, -⟩ := fires_tcRelinquish_resource hf rfl
    rfl
  · refine .inr (.inr ⟨hd, ?_⟩)
    obtain ⟨site, i, tt, base⟩ := d
    simp only at hd h hc hf ⊢
    subst hd
    have hr : t.regs 379 = some base := (Mma.atD_regs h).mem (by simp [Mma.regTbl])
    have hn : t.regs 960 = some (b32 512) := (Mma.atD_regs h).mem (by simp [Mma.regTbl])
    code_at hc
    subst hc
    obtain ⟨-, rfl, -⟩ := fires_tcDealloc_resource hf rfl
    obtain ⟨a, n, ha, hn', hact⟩ := mma_fires_tcDealloc_ops hf rfl
    rw [V5.Core.readBits_b32 hn (by decide)] at hn'
    obtain rfl := (Except.ok.inj hn').symm
    refine ⟨hr, a, ha, ?_⟩
    rw [hact]
    simp

/-- Two allocations of a thread are one. -/
theorem alloc_unique' {q j j' pc pc' n n' : Nat} {grp grp' : CtaGroup} {dst dst' : Option Loc}
    (hq : q < L.threads) (h : X.get (q, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (h' : X.get (q, j') = some ⟨pc', .tc (.resource grp' dst' (.alloc n'))⟩) : j = j' := by
  have hz : ∀ {j pc n grp dst}, X.get (q, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
      Tmem.Pair.tmemOps ((X.tr q).take j) = 0 := fun h =>
    (Tmem.Pair.shape_alloc (TmemFacts_event hpre hX ht hq h).2.2.1).1
  have hs : ∀ {j pc n grp dst}, X.get (q, j) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
      Tmem.Pair.tmemOps ((X.tr q).take (j + 1)) = 1 := fun h => by
    unfold Tmem.Pair.tmemOps
    rw [PTX.V5.Core.countP_take_succ h rfl]
    exact congrArg (· + 1) (hz h)
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · have := PTX.V5.Core.countP_take_mono Tmem.Pair.isTmemOp (X.tr q) (show j + 1 ≤ j' by omega)
    have h1 := hs h
    have h2 := hz h'
    unfold Tmem.Pair.tmemOps at h1 h2
    omega
  · exact heq
  · have := PTX.V5.Core.countP_take_mono Tmem.Pair.isTmemOp (X.tr q) (show j' + 1 ≤ j by omega)
    have h1 := hs h'
    have h2 := hz h
    unfold Tmem.Pair.tmemOps at h1 h2
    omega

/-- **The lanes of a CTA's warp 12 carry one base address** after their read-backs, when the
read-back returns lane 0's address store. -/
theorem base_agree (hbr : TmemAlloc.BaseRead L X) {g h k k' : Nat} {d d' : Mma.D}
    (hs : SameWarp L g h) (hw : warpOf L g = 12) (hJ : Mma.Counts L g d ((X.tr g).take k))
    (hJ' : Mma.Counts L h d' ((X.tr h).take k')) (h5 : 5 ≤ d.site.start) (h5' : 5 ≤ d'.site.start)
    : d.base = d'.base := by
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  have hcta : ctaOf L g = ctaOf L h := hs.1.2.2
  obtain ⟨x, hx, ra, bs, hk, hloc, hsz, hreb⟩ := hJ.baseRead h5
  obtain ⟨x', hx', ra', bs', hk', hloc', hsz', hreb'⟩ := hJ'.baseRead h5'
  obtain ⟨j, -, hj⟩ := mem_take_get hx
  obtain ⟨j', -, hj'⟩ := mem_take_get hx'
  obtain ⟨ja, pca, grp, dst, n, pcw, wa, wbs, ha, hwr, hbs⟩ :=
    hbr hs.1.1 (get_kind hj hk) hloc hsz hw
  obtain ⟨ja', pca', grp', dst', n', pcw', wa', wbs', ha', hwr', hbs'⟩ :=
    hbr hs.1.2.1 (get_kind hj' hk') hloc' hsz' hw'
  rw [← hcta] at ha' hwr'
  have hq : TmemAlloc.lane0 L (ctaOf L g) < L.threads := V5.Frame.lt_of_get hX ha
  obtain rfl := alloc_unique' hpre hX ht hq ha ha'
  rw [hwr] at hwr'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at hwr'
  rw [hbs, hwr'.2.2, ← hbs'] at hreb
  rw [hreb] at hreb'
  exact Except.ok.inj hreb'

/-- **`Cross.TcAgree`, for warp 12**, given the base-word protocol's read value. -/
theorem Cross.TcAgree_mma (hbr : TmemAlloc.BaseRead L X) :
    ∀ {g h k k' pc pc' n : Nat} {kd kd' : TcKind} {d d' : ThreadD}, SameWarp L g h →
      warpOf L g = 12 → St L X g k = some (some d) → St L X h k' = some (some d') →
      X.get (g, k) = some ⟨pc, .tc kd⟩ → X.get (h, k') = some ⟨pc', .tc kd'⟩ →
      X.TcK (g, k) n → X.TcK (h, k') n → pc = pc' ∧ tcStatic kd = tcStatic kd' := by
  intro g h k k' pc pc' n kd kd' _ _ hs hw _ _ he he' hK hK'
  have hw' : warpOf L h = 12 := by rw [← hw]; exact hs.2.symm
  obtain ⟨m, t, hJ, hn, hpc, hcase⟩ := mma_tc_coll hpre hX ht hw he hK
  obtain ⟨m', t', hJ', hn', hpc', hcase'⟩ := mma_tc_coll hpre hX ht hw' he' hK'
  have hcta : g / L.block = h / L.block := hs.1.2.2
  rcases hcase with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, hr, v, hv, rfl⟩ <;>
    rcases hcase' with ⟨hd', rfl⟩ | ⟨hd', rfl⟩ | ⟨hd', hr', v', hv', rfl⟩ <;>
    rw [hd] at hn hpc <;> rw [hd'] at hn' hpc' <;>
    simp only [Mma.tmemA] at hn hn' <;> try omega
  · exact ⟨hpc.trans hpc'.symm, by simp [tcStatic, Mma.baseAt, hcta]⟩
  · exact ⟨hpc.trans hpc'.symm, rfl⟩
  · have hb := base_agree hpre hX ht hbr hs hw hJ hJ' (by rw [hd]; decide) (by rw [hd']; decide)
    rw [readBits_reg_congr (L' := L) (g' := h) (t' := t') (by rw [hr, hr', hb]), hv'] at hv
    obtain rfl := Except.ok.inj hv
    exact ⟨hpc.trans hpc'.symm, rfl⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsResid3Warp =====
/-! # The store and idle warps' parts of the warp-level premises

The store warp (13) and the idle warp (15) make no `tcgen05` event (no store or idle site is a
`tcgen05` instruction, `Store.Ev`, `Idle.site_not_tc`; `Cross.hi_no_tc`) and no
named-barrier event (`bar_warp13`). The idle warp makes no arrival and no poll
(`Cross.idle_no_arrive`, `Cross.idle_no_wait`); the store warp's arrivals and polls name its
CTA's free and staged barriers (`Store.Ev`). Hence, for a
thread of warp 13 or 15:

* `Cross.SyncNamed_hi`: its arrivals and polls name barriers of the table of its CTA;
* `Cross.PeerBar2High_hi`: it makes no use of the other CTA;
* `Cross.TcAgree_hi`, `TcExitAgree_hi`, `TcExitAbove_hi`, `BarAgree_hi`: vacuous, or both
  counts zero;
* `Cross.PollAgree_idle`, `Cross.PollRest_idle`: the idle warp has no poll. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem Idle.site_not_tc (s : Idle.Site) : s.pc ∉ Loader.tcPcs := by
  cases s <;> site_decide

theorem Idle.site_not_arrive (s : Idle.Site) : s.pc ∉ Ref.Sites.mbarArrive.toList := by
  cases s <;> site_decide

theorem Idle.site_not_wait (s : Idle.Site) : s.pc ∉ Ref.Sites.mbarWait.toList := by
  cases s <;> site_decide

/-- Two lanes of one warp are of one warp index. -/
theorem SameWarp.warp_eq {g h : Nat} (hs : SameWarp L g h) : warpOf L h = warpOf L g := by
  have := hs.2
  simp only [warpOf] at this ⊢
  omega

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **The origin of an idle-warp event**: an event of a thread of warp 15 that the prologue does
not fire is fired at an idle site. -/
theorem Cross.idle_origin {g k : Nat} {e : Event} (hw : warpOf L g = 15)
    (he : X.get (g, k) = some e) (hpk : ¬ Prologue.ProKind e.kind)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ (s : Idle.Site) (t : TState) (ins : Instr) (o : Option TState),
      kernel.code[s.pc]? = some ins ∧ Fires s.pc (eventTmpl asms L g t ins.op) e o := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, -, -, -, hc, hf⟩ :=
    event_origin hpre hX ht (J := fun _ _ _ => True) (fun g _ => trueJ_run L g) he hub
  rcases d with p | r
  · refine absurd (pro_event hpre hX he hσ fun f h => hub e.pc f ?_).proKind hpk
    obtain ⟨pc, k⟩ := e
    simp only at h
    subst h
    rfl
  · have hw' := role_of_state hpre hX hg hσ
    cases r with
    | idle s => exact ⟨s.site, t, ins, o, hc, hf⟩
    | _ => simp [Role.kind, RoleKind.Warp, hw] at hw'

/-- A thread of warp 15 makes no arrival. -/
theorem Cross.idle_no_arrive {g k pc : Nat} {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hw : warpOf L g = 15) : X.get (g, k) ≠ some ⟨pc, .arrive m tx c rel sc⟩ := by
  intro he
  obtain ⟨s, t, ins, o, hc, hf⟩ :=
    Cross.idle_origin hpre hX ht hw he (by simp [Prologue.ProKind]) (fun _ _ h => by cases h)
  obtain ⟨b, off, tx', c', cl, sc0, st, hop, -⟩ := fires_arrive_flags hf rfl
  exact Idle.site_not_arrive s (OpPcsFast.mem kernel_arrive_pcs hc (by rw [hop]; rfl))

/-- A thread of warp 15 makes no poll. -/
theorem Cross.idle_no_wait {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : warpOf L g = 15) : X.get (g, k) ≠ some ⟨pc, .wait m p ok acq sc⟩ := by
  intro he
  obtain ⟨s, t, ins, o, hc, hf⟩ :=
    Cross.idle_origin hpre hX ht hw he (by simp [Prologue.ProKind]) (fun _ _ h => by cases h)
  obtain ⟨p', b, off, par, sc0, hop, -⟩ := fires_wait_flags hf rfl
  exact Idle.site_not_wait s (OpPcsFast.mem kernel_poll_pcs hc (by rw [hop]; rfl))

/-- **A thread of warp 13 or 15 makes no `tcgen05` event.** -/
theorem Cross.hi_no_tc {g k pc : Nat} {kd : TcKind} (hw : warpOf L g = 13 ∨ warpOf L g = 15) :
    X.get (g, k) ≠ some ⟨pc, .tc kd⟩ := by
  intro he
  have hg := V5.Frame.lt_of_get hX he
  have hop : ∀ {op : Op} {t : TState} {pc' : Nat} {o : Option TState},
      Fires pc' (eventTmpl asms L g t op) ⟨pc, .tc kd⟩ o → tcAnyOp op = true := by
    intro op t pc' o hf
    by_contra hne
    exact fires_notTc (by simpa using hne) hf kd rfl
  rcases hw with hw | hw
  · obtain ⟨⟨site, i⟩, -, -, -, hev, -⟩ :=
      Facts.store_ev' hpre hX ht hg hw he (by simp [Prologue.ProKind]) nofun
    cases site <;> simp [Store.EvT, Store.Ev] at hev
  · obtain ⟨s, t, ins, o, hc, hf⟩ :=
      Cross.idle_origin hpre hX ht hw he (by simp [Prologue.ProKind]) (fun _ _ h => by cases h)
    exact Idle.site_not_tc s (OpPcsFast.mem Loader.kernel_tc_pcs hc (hop hf))

theorem Cross.hi_tcColl {g k : Nat} {ev : Event} (hw : warpOf L g = 13 ∨ warpOf L g = 15)
    (he : X.get (g, k) = some ev) : isTcColl ev = false := by
  obtain ⟨pc, kd⟩ := ev
  cases kd <;> try rfl
  exact absurd he (Cross.hi_no_tc hpre hX ht hw)

theorem Cross.hi_tcColl_count {g k : Nat} (hw : warpOf L g = 13 ∨ warpOf L g = 15) :
    ((X.tr g).take k).countP isTcColl = 0 := by
  refine List.countP_eq_zero.mpr fun ev hev => ?_
  obtain ⟨j, -, hj⟩ := get_of_mem_take hev
  simp [Cross.hi_tcColl hpre hX ht hw hj]

/-- **`Cross.TcAgree` for warps 13 and 15**: vacuous. -/
theorem Cross.TcAgree_hi {g k pc pc' : Nat} {kd kd' : TcKind}
    (hw : warpOf L g = 13 ∨ warpOf L g = 15) (he : X.get (g, k) = some ⟨pc, .tc kd⟩) :
    pc = pc' ∧ tcStatic kd = tcStatic kd' :=
  absurd he (Cross.hi_no_tc hpre hX ht hw)

/-- **`Cross.TcExitAgree` for warps 13 and 15**: both lanes exit with no `tcgen05` event. -/
theorem Cross.TcExitAgree_hi {g h k k' : Nat} (hw : warpOf L g = 13 ∨ warpOf L g = 15)
    (hs : SameWarp L g h) :
    ((X.tr g).take k).countP isTcColl = ((X.tr h).take k').countP isTcColl := by
  rw [Cross.hi_tcColl_count hpre hX ht hw,
    Cross.hi_tcColl_count hpre hX ht (SameWarp.warp_eq hs ▸ hw)]

/-- **`Cross.TcExitAbove` for warps 13 and 15**: vacuous. -/
theorem Cross.TcExitAbove_hi {g h k k' n : Nat} (hw : warpOf L g = 13 ∨ warpOf L g = 15)
    (hK : X.TcK (g, k) n) : n < ((X.tr h).take k').countP isTcColl := by
  obtain ⟨⟨ev, he, hc⟩, -⟩ := hK
  rw [Cross.hi_tcColl hpre hX ht hw he] at hc
  cases hc

/-- **`Cross.BarAgree` for warps 13 and 15**: vacuous (`bar_warp13`). -/
theorem Cross.BarAgree_hi {g i : Nat} {x y : Event} (hw : 13 ≤ warpOf L g)
    (hx : X.get (g, i) = some x) (hbx : Execution.isBar x = true) : x = y := by
  obtain ⟨pc, kd⟩ := x
  cases kd <;> simp only [Execution.isBar, Bool.false_eq_true] at hbx
  have := Cross.bar_warp13 hpre hX ht hx
  omega

/-- **The store and idle warps' part of `Cross.SyncNamed`**: an arrival or a poll of a thread of
warp 13 names its CTA's free or staged barrier; warp 15 makes neither. -/
theorem Cross.SyncNamed_hi {g k pc : Nat} {m : Loc} {kd : Kind} (hg : g < L.threads)
    (hw : warpOf L g = 13 ∨ warpOf L g = 15) (he : X.get (g, k) = some ⟨pc, kd⟩)
    (hk : (∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨
      (∃ p ok acq sc, kd = .wait m p ok acq sc)) :
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L g / 2 ∧ ∀ i st, b ≠ .spare i st := by
  rcases hw with hw | hw
  · rcases hk with ⟨tx, c, rel, sc, rfl⟩ | ⟨p, ok, acq, sc, rfl⟩
    · obtain ⟨d, -, -, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
      obtain ⟨st, -, rfl, -⟩ := Store.ev_arrive hev
      exact ⟨.oFree st, ctaOf L g, by rw [Store.freeAt_eq, freeBar_eq], rfl, nofun⟩
    · obtain ⟨d, -, -, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
      obtain ⟨st, -, rfl, -⟩ := Store.ev_wait hev
      exact ⟨.oStaged st, ctaOf L g, by rw [Store.stagedAt_eq, stagedBar_eq], rfl, nofun⟩
  · rcases hk with ⟨tx, c, rel, sc, rfl⟩ | ⟨p, ok, acq, sc, rfl⟩
    · exact absurd he (Cross.idle_no_arrive hpre hX ht hw)
    · exact absurd he (Cross.idle_no_wait hpre hX ht hw)

/-- **The store and idle warps' part of `Cross.PeerBar2High`**: a thread of warp 13 or 15 makes no
use of the other CTA: its arrivals name barriers of its own CTA, and it makes no commit. -/
theorem Cross.PeerBar2High_hi {g k : Nat} {ev : Event} (hg : g < L.threads)
    (hw : warpOf L g = 13 ∨ warpOf L g = 15) (he : X.get (g, k) = some ev) :
    ¬ PeerEvent L g ev := by
  rintro (⟨m, tx, cnt, rel, sc, hk, hne, -⟩ | ⟨sp, hk⟩)
  · obtain ⟨pc, kd⟩ := ev
    simp only at hk
    subst hk
    obtain ⟨b, c, rfl, -, -⟩ := Cross.SyncNamed_hi hpre hX ht hg hw he (.inl ⟨_, _, _, _, rfl⟩)
    rcases hw with hw | hw
    · obtain ⟨d, -, -, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
      obtain ⟨st, -, hm, -⟩ := Store.ev_arrive hev
      rw [hm, Store.freeAt_eq] at hne
      exact hne rfl
    · exact Cross.idle_no_arrive hpre hX ht hw he
  · obtain ⟨pc, kd⟩ := ev
    simp only at hk
    subst hk
    exact Cross.hi_no_tc hpre hX ht hw he

/-- **`Cross.PollAgreeRest` for warp 15**: vacuous (the idle warp has no poll). -/
theorem Cross.PollAgree_idle {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    {C : Prop} (hw : warpOf L g = 15) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩) : C :=
  absurd he (Cross.idle_no_wait hpre hX ht hw)

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsResid3Loader =====
/-! # The loader's part of `Cross.PollRest`

The loader polls at its six item polls, which are rendezvous positions (`Loader.wait_rdv`), and
in its drain (`drain k`, `drainQ`), which are not. A drain poll is made once per thread: the
drain only moves forward (`Loader.dRank_le`), and a successful poll at a drain site moves past it
(`Loader.dRank_lt`). So, by the run invariant `drainJ` (no successful poll yet at a drain site at
or after the current one), a loader lane's poll at a position that is not a rendezvous position
is in round 0 (`loader_round_zero`), and no lane of the warp polls there in an earlier round:
the premise of `PollRest` that asks for an order fails (`Cross.PollRest_loader`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Loader

/-- A site's place in the drain: `drain k` is `k + 1`, `drainQ` 7, the tail 8, the sites before
the drain 0. -/
@[expose] def dRank : Site → Nat
  | .drain k => k.val + 1
  | .drainQ => 7
  | .elTail | .arriveTail | .exit => 8
  | _ => 0

/-- The item polls are rendezvous positions. -/
theorem wait_rdv (u : UseK) :
    rdvPos ((Site.wait u).pc + 1) = true := by
  cases u <;> decide +kernel

/-- **The drain only moves forward.** -/
theorem dRank_le {g : Nat} {d d' : D} {e : Event} (hn : next L g d e = some (some d')) :
    dRank d.site ≤ dRank d'.site := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  cases site <;> simp only [dRank, Nat.zero_le]
  all_goals simp only [next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp
  all_goals omega

/-- **A successful poll at a drain site moves past it.** -/
theorem dRank_lt {g : Nat} {d d' : D} {e : Event} {m : Loc} {p : Nat} {acq : Bool}
    {sc : MbarScope} (hr : 0 < dRank d.site) (hk : e.kind = .wait m p true acq sc)
    (hn : next L g d e = some (some d')) : dRank d.site < dRank d'.site := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  cases site <;> simp only [dRank, Nat.lt_irrefl] at hr
  all_goals simp only [next, hk, ↓reduceIte] at hn
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try split_ifs)
  all_goals simp [dRank]
  all_goals omega

end Loader

/-- No successful poll yet at a drain site at or after the loader's current site (and none at
any drain site in the prologue). -/
@[expose] def drainJ : ThreadD → List Event → Prop
  | .inl _, es => ∀ s : Loader.Site, 0 < Loader.dRank s → pollRound s.pc es = 0
  | .inr (.loader d), es => ∀ s : Loader.Site, 0 < Loader.dRank s →
      Loader.dRank d.site ≤ Loader.dRank s → pollRound s.pc es = 0
  | .inr _, _ => True

theorem pollRound_snoc (pc : Nat) (es : List Event) (e : Event) :
    pollRound pc (es ++ [e]) = pollRound pc es + if okPollAt pc e then 1 else 0 := by
  simp [pollRound, List.countP_append]

theorem okPollAt_proKind {pc : Nat} {e : Event} (h : Prologue.ProKind e.kind) :
    okPollAt pc e = false := by
  obtain ⟨epc, k⟩ := e
  cases k <;> simp_all [Prologue.ProKind, okPollAt]

/-- **`drainJ` is a run invariant.** -/
theorem drainJ_run (hpre : Pre P L mem0) {g : Nat} : RunInv L g drainJ where
  init := fun _ _ => rfl
  step := by
    intro d d' pre e t u ins hJ hat hi hc hf hn
    rcases d with p | r
    · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
      have hat' : Prologue.AtD L g p t :=
        hat
      cases hx : Prologue.next L g p e with
      | none => rw [hx] at hn; cases hn
      | some x =>
        cases x with
        | none => rw [hx] at hn; cases hn
        | some x =>
          have hk := (Prologue.event_ok hpre hat' hc hf hx).proKind
          have H : ∀ s : Loader.Site, 0 < Loader.dRank s → pollRound s.pc (pre ++ [e]) = 0 := by
            intro s hs
            rw [pollRound_snoc, okPollAt_proKind hk, hJ s hs]
            rfl
          rcases d' with p' | r'
          · exact H
          · cases r' <;> first | trivial | exact fun s hs _ => H s hs
    · obtain ⟨r', rfl, hk⟩ := code_next_inr hn
      cases r with
      | loader d =>
        cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
        rename_i d''
        have hn' := next_role (fun _ _ h => Role.loader.inj h) hn
        have hle := Loader.dRank_le hn'
        intro s hs hs'
        rw [pollRound_snoc, hJ s hs (by omega)]
        cases hok : okPollAt s.pc e
        · rfl
        · exfalso
          obtain ⟨epc, ek⟩ := e
          cases ek <;> simp only [okPollAt, Bool.false_eq_true] at hok
          rename_i m pp okb acq sc
          cases okb <;> simp only [Bool.false_eq_true, beq_iff_eq] at hok
          have hpc : epc = d.site.pc := Loader.fires_pc hf
          have hwp : d.site.pc ∈ Loader.waitPcs :=
            OpPcsFast.mem Loader.kernel_wait_pcs hc (Loader.waitOp_of hf rfl)
          have hds : d.site = s :=
            Loader.poll_site_inj _ _ hwp (by rw [← hok, hpc]; exact hwp) (by rw [← hpc, hok])
          have hlt := Loader.dRank_lt (hds ▸ hs) rfl hn'
          rw [hds] at hlt
          omega
      | _ => cases r' <;> trivial

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A loader poll at a position that is not a rendezvous position is in round 0.** -/
theorem loader_round_zero {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : warpOf L g = 14) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (hu : rdvPos (pc + 1) = false) :
    pollRound pc ((X.tr g).take k) = 0 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, -, -, -, hc, hf⟩ :=
    Loader.origin hpre hX ht he nofun (by simp [Prologue.ProKind]) hw
  have hpc : pc = d.site.pc := Loader.fires_pc hf
  have hwp := OpPcsFast.mem Loader.kernel_wait_pcs hc (Loader.waitOp_of hf rfl)
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hJ := RunInv.holds hpre hX hg (drainJ_run hpre) hk hσ
  have hr : 0 < Loader.dRank d.site := by
    rcases Loader.site_wait d.site hwp with ⟨u, hs⟩ | ⟨kk, hs⟩ | hs
    · rw [hpc, hs, Loader.wait_rdv] at hu
      cases hu
    · rw [hs]
      simp [Loader.dRank]
    · rw [hs]
      simp [Loader.dRank]
  rw [hpc]
  exact hJ d.site hr le_rfl

/-- **`Cross.PollRest`, loader part**: two lanes of the loader warp polling at one position that
is not a rendezvous position are both in round 0, so the premise that asks for an order fails. -/
theorem Cross.PollRest_loader {g h k k' pc p' : Nat} {m' : Loc} {ok' acq' : Bool}
    {sc' : MbarScope} (hw : warpOf L g = 14) (hs : SameWarp L g h)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hu : rdvPos (pc + 1) = false) :
    ¬ pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') := by
  rw [loader_round_zero hpre hX ht (SameWarp.warp_eq hs ▸ hw) he' hu]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsLoaderUb =====
/-! # The loader's sites are not undefined behaviour

At every site of the loader, the instruction's event is not undefined behaviour
(`Loader.tmpl_ok`, the loader's part of `Cross.SitesTmplOk`): every event a site fires has the
site's shape (`Loader.site_event`), and no shape is undefined behaviour. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow Work PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

/-- **No site of the loader has an undefined-behaviour template** (the role's `tmplOk`). -/
theorem tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr}
    (h : AtD L g d t) (hi : Inv L g d)
    (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  tmplOk hpre hg d t ins h hi hc f

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

/-- **The loader's part of `Cross.SitesTmplOk`**: at a loader state of the composed machine,
the site's instruction has no undefined-behaviour template. -/
theorem Cross.SitesTmplOk_loader {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {g : Nat} (hg : g < L.threads) (d : Loader.D) (t : TState) (ins : Instr)
    (hat : (code L g).AtD (.inr (.loader d)) t) (hi : (code L g).inv (.inr (.loader d)))
    (hc : kernel.code[(code L g).pc (.inr (.loader d))]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  Loader.tmpl_ok hpre hg hat hi hc f

end PTX.Kernels.FlashAttn4Fwd.Proof
