-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Lib.Segments

public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Lemmas.Flow.RegBits
import Kernels.InklingRelDecode.Proof.Dispatch.Rounds
import Lemmas.Flow.NoUbSites
import Lemmas.Flow.UbStop
import Lemmas.Flow.Step.LoadVec
import Lemmas.Flow.Step.ShapeClasses
import Lemmas.Flow.LoadShared
import Lemmas.Flow.Final
import Lemmas.Flow.SegPieces
import Lemmas.Flow.Step.SiteCases
import Kernels.InklingRelDecode.Proof.Cert.Code4
import Kernels.InklingRelDecode.Proof.Cert.Code5

public section

/-! # The sites of dispatch are not undefined behaviour

At a state that holds its site's facts the template of each of the fourteen sites is not
undefined behaviour (`safe_site`), and the machine stops only on the exit (`live_site`): the byte
read at 2340 is the warp's byte of a published role word, which decodes. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

private def roleLoad : MemAccess :=
  { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 8,
    ext := .zero 32, addr := ⟨.reg 536 32, 213332⟩, dsts := [some 535] }

private theorem role_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {v : Nat}
    (reg : t.regs 536 = some (b32 v)) (small : v + 213332 < 2 ^ 32) (sub : t.sub = 0)
    (f : Fault) : eventTmpl A L g t (.mem roleLoad) ≠ .ub f := by
  have rule : roleLoad.rule = some .threadAccess := rfl
  have space : roleLoad.locSpace? = none := rfl
  have bits := readBits_b32 (L := L) (g := g) reg (show v < 2 ^ 32 by omega)
  have wrap : wrapAddr 32 (BitVec.ofNat 64 v) 213332 = v + 213332 := by
    simp only [wrapAddr, BitVec.ofInt_ofNat, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  have bound : v % 2 ^ 64 < 2 ^ 32 := by omega
  simp only [eventTmpl, memTmpl, rule, space, accessTmpl]
  rw [accessAcc_of_weak (a := roleLoad) rfl]
  simp only [roleLoad, accessLoc, readReg, reg, b32, bits, bind, Except.bind, pure, Except.pure,
    BitVec.toNat_ofNat, bound, wrap, elemAcc, sub, Loc.at, DType.width]
  simp only [↓reduceIte, show (false || ({ } : CacheHints).globalOnly || 1 == 8 ||
    1 == 4 && 8 == 64) = false by decide, Bool.false_and, Bool.false_eq_true]
  have ok : ¬(8 / 8 = 0 ∨ (v + 213332) % (8 / 8 * 1) ≠ 0) := by omega
  simp only [ok, ↓reduceIte]
  intro h; cases h

variable {L : Launch} {g first w : Nat} {regs : Nat → Value} {x : BitVec 64}

private theorem reg_at {d : D} {t : TState} (hat : (code L g regs x first).AtD d t) {r : Nat}
    (hr : r ∈ Flow.live d.site.pc) : t.regs r = some (valueOf L g x regs r) := by
  obtain ⟨-, -, -, -, hF⟩ := hat; exact holds_mem hF (Flow.mem_factsFrom hr)

/-- **The template of a site of dispatch is not undefined behaviour**, at a state that holds its
facts, for the warp index `x` of a worker warp and the recorded allocation word's register. -/
theorem safe_site (hb : L.block % 32 = 0) (hr : L.sharedBase + 213340 ≤ 2 ^ 18)
    (hx : x.toNat < 8) (w : ∃ y, (regs 463).regBits = some y) {d : D} {t : TState} {ins : Instr}
    (hat : (code L g regs x first).AtD d t) (hc : kernel.code[d.site.pc]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨s, rd⟩ := d
  have hsub : t.sub = 0 := hat.2.1
  cases s
  case head =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2337)
    exact plainOk_tmpl hb (by decide) f
  case idleInc =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2336)
    exact plainOk_tmpl hb (by decide) f
  case loaderEntry =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2344)
    exact plainOk_tmpl hb (by decide) f
  case mmaEntry =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2422)
    exact plainOk_tmpl hb (by decide) f
  case idleDec =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2333)
    exact plainOk_tmpl hb (by decide) f
  case sync =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2338)
    exact barSync_imm_ok (by decide) f
  case idleSync =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2334)
    exact barSync_imm_ok (by decide) f
  case idleSyncAgain =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2335)
    exact barSync_imm_ok (by decide) f
  case badSync =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2557)
    exact barSync_imm_ok (by decide) f
  case badSyncAgain =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2558)
    exact barSync_imm_ok (by decide) f
  case exitSync =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2853)
    exact barSync_imm_ok (by decide) f
  case ret =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2855)
    exact plainOk_tmpl hb (by decide) f
  case exitDealloc =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2854)
    obtain ⟨y, hy⟩ := w
    have h := reg_at hat (r := 463) (by show 463 ∈ Flow.live 2854; decide)
    exact tcDealloc_imm_ok hb h hy f
  case read =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2340)
    have h := reg_at hat (r := 536) (by show 536 ∈ Flow.live 2340; decide)
    have hv : valueOf L g x regs 536 = b32 (L.sharedBase + x.toNat) := by
      simp only [valueOf, b32, Nat.add_zero]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
      have := x.isLt
      omega
    rw [hv] at h
    exact role_ok h (by omega) hsub f

/-- **Dispatch stops only on the exit**: the byte read is the warp's byte of a published word,
which decodes, and the return fires the exit. -/
theorem live_site {d : D} {t : TState} {ins : Instr} {o : Option TState} {v : Event}
    (low : 4 ≤ w) (high : w < 8) (initial : Bool) (hu : ∀ f, v.kind ≠ .ub f)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hfi : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) v o)
    (words : d.site = .read → ∀ ac bs, v.kind = .rd ac bs →
      bs = [(b32 (if initial then 16777730 else 50529027)).toBytes[w - 4]?])
    (hn : next L g d v = none) : v.kind = .exit := by
  obtain ⟨s, rd⟩ := d
  cases s
  case read =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2340)
    have h := role_target ⟨w - 4, by omega⟩ initial
    refine absurd hn (shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) →
      (∀ ac bs, e.kind = .rd ac bs →
        bs = [(b32 (if initial then 16777730 else 50529027)).toBytes[w - 4]?]) →
      next L g ⟨.read, rd⟩ e ≠ none) hfi ⟨nofun, nofun⟩ ?_ (fun f hu' => absurd rfl (hu' f))
      hu (words rfl))
    intro u hf hu' words'
    obtain ⟨a, bs, rfl, -⟩ := Code.fires_accessLoad (by rfl) (by rfl) (by rfl) hf
    simp only [next, words' a bs rfl, h, Option.map_some]
    nofun
  case ret =>
    obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2855)
    simp only [eventTmpl, Fires] at hfi
    rw [hfi.1]
  all_goals simp [next] at hn

end
end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof PTX.Flow

noncomputable section

local macro "byte_frame" h:term : tactic => `(tactic| seg_fp $h using rfl)

private abbrev liveFacts (val : Nat → Value) (pc : Nat) := factsFrom (Flow.live pc) val

private theorem compareByte (val : Nat → Value) (y : BitVec 64) {L : Launch} {g : Nat} :
    Seg kernel Assumptions.all L g 1 2341 ((535, .bits 32 y) :: liveFacts val 2340) 2342
      ((5, .pred (decide (3 < (truncBits 32 y).toNat))) ::
        (535, .bits 32 y) :: liveFacts val 2340) := by
  intro t h
  seg_fp h using (simp [PTX.compare]; rfl)

private theorem keepTarget (k : Nat) :
    ∀ r ∈ Flow.live (target k).pc, r ∈ Flow.live 2340 := by
  match k with
  | 0 | 1 | 2 | 3 | _ + 4 => simp only [target, Site.pc]; decide

private theorem byteRoute {L : Launch} {g : Nat} (val : Nat → Value) (y : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 2341 ((535, .bits 32 y) :: liveFacts val 2340)
      (target (truncBits 32 y).toNat).pc (liveFacts val (target (truncBits 32 y).toNat).pc) := by
  let k := (truncBits 32 y).toNat
  have htest := compareByte (L := L) (g := g) val y
  change Seg kernel Assumptions.all L g 1 _ _ _ ((5, .pred (decide (3 < k))) :: _) at htest
  by_cases h : 3 < k
  · rw [decide_eq_true h] at htest
    have hpc : (target k).pc = 2557 := by
      match k, h with
      | _ + 4, _ => rfl
    refine ⟨1 + 1, htest.comp ?_⟩
    rw [hpc]
    intro t ht
    byte_frame ht
  · rw [decide_eq_false h] at htest
    have htgt : [2344, 2422, 2333, 2853][k]? = some (target k).pc := by
      interval_cases k <;> rfl
    let F := (5, Value.pred false) :: (535, Value.bits 32 y) :: liveFacts val 2340
    have hb : Seg kernel Assumptions.all L g 1 2342 F 2343 F := by
      dsimp only [F]
      intro t h
      byte_frame h
    have hj : Seg kernel Assumptions.all L g 1 2343 F (target k).pc F :=
      Seg.brxIdx Flow.code_2343 (List.mem_cons_of_mem _ List.mem_cons_self) rfl htgt
        (fun t _ a ha => by
          simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | rfl | simp [Assumptions.lg2Exact, Assumptions.divFullExact,
            Assumptions.negExact]) (segFree (by decide))
    refine ⟨1 + (1 + 1), htest.comp (hb.comp (hj.weaken_end ?_))⟩
    rintro _ ⟨_, _, hr⟩
    exact holds_factsFrom_mono hr (keepTarget k)

theorem read_step {L : Launch} {g first round : Nat} {regs : Nat → Value} {x : BitVec 64} :
    (code L g regs x first).StepAt ⟨.read, round⟩ := by
  refine ⟨fun _ => ⟨_, Flow.code_2340, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2340)
  obtain ⟨a, bs, rfl, rfl⟩ := Code.fires_accessLoad (by rfl) (by rfl) (by rfl) hf
  let F := liveFacts (valueOf L g x regs) 2340
  have h : At t 2340 F := hat
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inr ⟨by simp [code, next, readTarget, Except.toOption, hv],
      Machine.dead_of_fault (f := f)
      (by simp [afterAccessLoad, hv, bind, Except.bind])⟩
  | ok v =>
    cases hb : v.bitPattern with
    | none =>
      have he : extendLoaded (.zero 32) 8 v = .error .typeMismatch := by
        simp [extendLoaded, hb]; rfl
      refine .inr ⟨by simp [code, next, readTarget, Except.toOption, hv, he],
        Machine.dead_of_fault (f := .typeMismatch) ?_⟩
      change (afterAccessLoad t (.zero 32) 8 [535] bs).fault = _
      simp [afterAccessLoad, hv, he, bind, Except.bind]
    | some bits =>
      let y := truncBits 8 (BitVec.ofNat 64 bits)
      have he : extendLoaded (.zero 32) 8 v = .ok (.bits 32 y) := by
        simp only [extendLoaded, hb]; rfl
      have hn : (code L g regs x first).next ⟨.read, round⟩ ⟨2340, .rd a bs⟩ =
          some (some ⟨target (truncBits 32 y).toNat, round⟩) := by
        simp [code, next, readTarget, Except.toOption, hv, he]
      have ht : At (afterAccessLoad t (.zero 32) 8 [535] bs) 2341
          ((535, .bits 32 y) :: F) := by
        obtain ⟨_, hsub, hacc, _, _⟩ := hat
        have ha : afterAccessLoad t (.zero 32) 8 [535] bs =
            PTX.next (setReg t 535 (.bits 32 y)) := by
          simp [afterAccessLoad, hv, he, bind, Except.bind, hsub, hacc, PTX.next, setRegs, setReg]
        rw [ha]
        apply At.set h
        intro p hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact (show ∀ q ∈ Flow.live 2340, q ≠ 535 by decide) r hr
      obtain ⟨n, hseg⟩ := byteRoute (L := L) (g := g) (valueOf L g x regs) y
      obtain ⟨t', run', at'⟩ := hseg _ ht
      refine .inl (.inr ⟨_, t', hn, run_rtg run', at', ?_⟩)
      change target _ = .exitDealloc → _
      generalize (truncBits 32 y).toNat = k
      match k with
      | 0 | 1 | 2 | 3 | _ + 4 => intro hs; cases hs

end
end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX PTX.Proof PTX.Flow

variable {L : Launch} {g first round : Nat} {regs : Nat → Value} {x : BitVec 64}

local macro "dispatch_issue" : tactic => `(tactic| (
  site_step trans [next] seg_by (intro t h; seg_fp h using (first | rfl | simp only [valueOf]))
    inv_by (intro _ h; cases h) guard_by (first | trivial | fail "expected an unguarded site")))

theorem head_step : (code L g regs x first).StepAt ⟨.head, round⟩ := by
  dispatch_issue

theorem idleDec_step : (code L g regs x first).StepAt ⟨.idleDec, round⟩ := by
  dispatch_issue

theorem idleSync_step : (code L g regs x first).StepAt ⟨.idleSync, round⟩ := by
  dispatch_issue

theorem idleSyncAgain_step : (code L g regs x first).StepAt ⟨.idleSyncAgain, round⟩ := by
  dispatch_issue

theorem idleInc_step : (code L g regs x first).StepAt ⟨.idleInc, round⟩ := by
  dispatch_issue

theorem badSync_step : (code L g regs x first).StepAt ⟨.badSync, round⟩ := by
  dispatch_issue

theorem loaderEntry_step : (code L g regs x first).StepAt ⟨.loaderEntry, round⟩ := by
  dispatch_issue

theorem mmaEntry_step : (code L g regs x first).StepAt ⟨.mmaEntry, round⟩ := by
  dispatch_issue

theorem badSyncAgain_step : (code L g regs x first).StepAt ⟨.badSyncAgain, round⟩ := by
  dispatch_issue

theorem sync_step : (code L g regs x first).StepAt ⟨.sync, round⟩ := by
  dispatch_issue

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem exitSync_step : (code L g regs x first).StepAt ⟨.exitSync, round⟩ := by
  by_cases h : g % L.block < 32
  · site_step trans [next, h] seg_by (intro t ht; seg_fp ht using rfl)
      inv_by (intro _ _; exact h) guard_by (trivial)
  · site_step trans [next, h] seg_by (intro t ht; seg_fp ht using (simp [valueOf, h]))
      inv_by (intro _ h; cases h) guard_by (trivial)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem exitDealloc_step : (code L g regs x first).StepAt ⟨.exitDealloc, round⟩ := by
  site_step trans [next] seg_by (intro t ht; seg_fp ht using rfl)
    inv_by (intro _ h; cases h)
    guard_by (rename_i hi; simp [valueOf, hi rfl])

theorem ret_step : (code L g regs x first).StepAt ⟨.ret, round⟩ := by
  refine ⟨fun _ => ⟨_, Flow.code_2855, rfl, trivial⟩, ?_⟩
  intro t e u ins _ _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2855)
  cases hf.2

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch
open PTX.Flow

theorem steps {L : Launch} {g first : Nat} {regs : Nat → Value} {x : BitVec 64} (d : D) :
    (code L g regs x first).StepAt d := by
  obtain ⟨site, round⟩ := d
  cases site with
  | head => exact head_step
  | sync => exact sync_step
  | read => exact read_step
  | idleDec => exact idleDec_step
  | idleSync => exact idleSync_step
  | idleSyncAgain => exact idleSyncAgain_step
  | idleInc => exact idleInc_step
  | badSync => exact badSync_step
  | badSyncAgain => exact badSyncAgain_step
  | loaderEntry => exact loaderEntry_step
  | mmaEntry => exact mmaEntry_step
  | exitSync => exact exitSync_step
  | exitDealloc => exact exitDealloc_step
  | ret => exact ret_step

theorem stepsU {L : Launch} {g first : Nat} {regs : Nat → Value} {x : BitVec 64} (d : D) :
    (code L g regs x first).StepAtU d := (steps d).toStepAtU

end PTX.Kernels.InklingRelDecode.Proof.Dispatch
end
