-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Proof.Ref.Mma
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Core.Tmpl
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Lemmas.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.V5.Progress.Warp
import Mathlib.Tactic.FinCases
import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Lemmas.V5.Core.Exec

/-! ## Mma.Machine -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX
open PTX.V5.Core (b64)

noncomputable section
abbrev descHi : Nat := 1073758272

/-- A 64-bit shared-memory descriptor of an MMA operand with low word `lo` (the Q and K
descriptors). -/
@[expose] def desc (lo : Nat) : Value := b64 (lo + descHi * 2 ^ 32)

/-- A 64-bit descriptor of a V operand: the same high word with bit 26 of the low word set (the
leading-dimension byte offset field). -/
@[expose] def vdesc (lo : Nat) : Value := b64 (lo + 2 ^ 26 + descHi * 2 ^ 32)

/-- The start address field of the Q tile's descriptor: `(sharedBase + 196608) >> 4`. -/
@[expose] def qLo (L : Launch) : Nat := (L.sharedBase + 196608) / 16

/-- The start address field of the K tile of ring slot `s`. -/
@[expose] def kLo (L : Launch) (s : Nat) : Nat := (L.sharedBase + 32768 * s) / 16

/-- The start address field of the V tile of ring slot `s`. -/
@[expose] def vLo (L : Launch) (s : Nat) : Nat := (L.sharedBase + 98304 + 32768 * s) / 16

/-- The QK and PV instruction descriptors. -/
abbrev qkIdesc : Nat := 69207184
abbrev pvIdesc : Nat := 69272720


-- The pc of each site is the native machine's (`Ref.Mma.Site.pc`).
export Ref.Mma (qkPc pvPc)
namespace Site
export Ref.Mma.Site (pc)
end Site

@[expose] def low (v : Value) : Nat := Ref.Mma.low v
@[expose] def D.limit (d : D) := low d.word

@[expose] def iterNext (d : D) : D :=
  { d with i := d.i + 1, site := if d.i = d.limit then .finBar
      else if d.i + 1 < d.limit then .qkBar else .pvBar }

@[expose] def afterQk (d : D) : D :=
  if d.i = 0 then iterNext d else { d with site := .pvBar }

@[expose] def issueNext (f : Fin 8 → Site) (commit : Site) (j : Fin 8) : Site :=
  if h : j.val + 1 < 8 then f ⟨j.val + 1, h⟩ else commit

@[expose] def startSite (n : Nat) : Site := if n = 0 ∨ 2147483646 < n then .finBar else .qkBar

@[expose] def next (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go := fun s => some (some {d with site := s})
  let emit := fun x => some (some x)
  let poll := fun s => match e.kind with
    | .wait _ _ ok _ _ => if ok then go s else emit d
    | _ => none
  let broadcast := fun yes no => match e.kind with
    | .shfl _ _ _ _ v _ => go (if low v = 7 then yes else no)
    | _ => none
  let elect := fun yes other => match e.kind with
    | .elect _ _ lead => if laneOf L g = lead then go yes else emit other
    | _ => none
  match d.site with
  | .setMaxReg => go .ldNum
  | .ldNum => do
    let .rd _ bs := e.kind | none
    let v ← (rebuild 3 bs).toOption
    emit { d with word := v, site := .bar0 }
  | .bar0 => go (startSite d.limit)
  | .qkBar => go .kvWait
  | .kvWait => poll .qkShfl
  | .qkShfl => broadcast .qkBar2 .qkSkip
  | .qkSkip | .qkCommit => emit (afterQk d)
  | .qkBar2 => go .qkElect
  | .qkElect => elect (.qk 0) (afterQk d)
  | .qk j => go (issueNext .qk .qkCommit j)
  | .pvBar => go .pWait
  | .pWait => poll .pvShfl
  | .pvShfl => broadcast .pvBar2 .pvSkip
  | .pvSkip | .pvCommit2 => emit (iterNext d)
  | .pvBar2 => go .pvElect
  | .pvElect => elect (.pv 0) (iterNext d)
  | .pv j => go (issueNext .pv .pvCommit1 j)
  | .pvCommit1 => go .pvCommit2
  | .finBar => go .finElect
  | .finElect => elect .finCommit {d with site := .bar1}
  | .finCommit => go .bar1
  | .bar1 => go .setMaxRegInc
  | .setMaxRegInc => go .dispatch
  | .dispatch => some none

@[expose] def Inv (d : D) : Prop :=
  match d.site with
  | .setMaxReg | .ldNum | .bar0 => d.i = 0
  | .qkBar | .kvWait | .qkShfl | .qkBar2 | .qkSkip | .qkElect | .qk _ | .qkCommit =>
    d.i < d.limit ∧ d.limit ≤ 2147483646
  | .pvBar | .pWait | .pvShfl | .pvBar2 | .pvSkip | .pvElect | .pv _ | .pvCommit1 | .pvCommit2 =>
    0 < d.i ∧ d.i ≤ d.limit ∧ d.limit ≤ 2147483646
  | _ => True


end
end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Facts.Election -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

@[expose] def Site.won : Site → Bool
  | .qk _ | .qkCommit | .pv _ | .pvCommit1 | .pvCommit2 | .finCommit => true
  | _ => false

private theorem iter_not_won (d : D) : (iterNext d).site.won = false := by
  simp only [iterNext]
  split <;> first | rfl | (split <;> rfl)

private theorem after_not_won (d : D) : (afterQk d).site.won = false := by
  unfold afterQk
  split <;> first | exact iter_not_won _ | rfl

/-- Before the first winner-only instruction there is a successful election. Later
instructions of the same QK/PV family retain that witness. -/
theorem predecessor_won {L g d e d'} (hz : next L g d e = some (some d'))
    (hw : d'.site.won = true) :
    d.site.won = true ∨ ∃ mask inst, e.kind = .elect mask inst (laneOf L g) := by
  obtain ⟨s,i,v⟩ := d
  cases s
  all_goals try exact .inl rfl
  all_goals simp only [next] at hz
  all_goals repeat' split at hz
  all_goals try contradiction
  all_goals try (rename_i bs he; cases hv : (rebuild 3 bs).toOption <;>
    simp [hv] at hz; subst d'; cases hw)
  all_goals try (cases hz; done)
  all_goals try (obtain rfl := Option.some.inj (Option.some.inj hz))
  all_goals first
    | exact Or.inr (by rename_i h; rw [h]; exact ⟨_,_,by assumption⟩)
    | contradiction
    | exact (Bool.noConfusion ((iter_not_won _).symm.trans hw))
    | exact (Bool.noConfusion ((after_not_won _).symm.trans hw))
    | (simp only [startSite] at hw; split at hw <;> cases hw)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Facts.Final -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- The site is still on the entry side of the last commit. -/
@[expose] def Site.beforeFinal : Site → Bool
  | .bar1 | .setMaxRegInc | .dispatch => false
  | _ => true

private theorem iter_before_Final (d : D) : (iterNext d).site.beforeFinal = true := by
  unfold iterNext
  split <;> first | rfl | (split <;> rfl)

private theorem qk_before (d : D) : (afterQk d).site.beforeFinal = true := by
  unfold afterQk
  split <;> first | exact iter_before_Final _ | rfl

theorem stays_before {L g d e d'} (hz : next L g d e = some (some d'))
    (live : d.site.beforeFinal = true) (nf : d.site ≠ .finCommit)
    (elect : ∀ m i ld, e.kind = .elect m i ld → ld = laneOf L g) : d'.site.beforeFinal = true := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> try contradiction
  all_goals simp only [next] at hz
  all_goals repeat' split at hz
  all_goals try contradiction
  all_goals try (rename_i bs he; cases hv : (rebuild 3 bs).toOption <;>
    simp [hv] at hz; subst d'; rfl)
  all_goals try (obtain rfl := Option.some.inj (Option.some.inj hz))
  all_goals first
    | rfl
    | exact iter_before_Final _
    | exact qk_before _
    | (simp only [issueNext]; split <;> rfl)
    | (simp only [startSite]; split <;> rfl)
    | (rename_i hn; exact False.elim (hn ((elect _ _ _ (by assumption)).symm)))

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.InvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.Proof

theorem inv_iter {d : D} (hi : d.i ≤ d.limit) (hn : d.limit ≤ 2147483646) : Inv (iterNext d) := by
  unfold iterNext
  split_ifs <;> simp only [Inv, D.limit] at * <;> omega

theorem inv_after {d : D} (hi : d.i < d.limit) (hn : d.limit ≤ 2147483646) : Inv (afterQk d) := by
  unfold afterQk
  split
  · exact inv_iter hi.le hn
  · change 0 < d.i ∧ d.i ≤ d.limit ∧ d.limit ≤ _
    omega

theorem inv_next {L g d dn ev} (hi : Inv d) (move : next L g d ev=some (some dn)) : Inv dn := by
  obtain ⟨s,i,v⟩ := d
  cases s
  case ldNum =>
    simp only [next] at move
    split at move <;> try contradiction
    rename_i bs _
    cases h : (rebuild 3 bs).toOption <;> simp [h] at move
    cases move
    exact hi
  all_goals simp only [next,issueNext,startSite] at move
  all_goals repeat' split at move
  all_goals cases move
  all_goals first | trivial | exact inv_after hi.1 hi.2 | exact inv_iter hi.2.1 hi.2.2 |
    (simp_all [Inv,D.limit]; omega)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Ledger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.Proof

noncomputable section

/-- The number of loop blocks after the entry check. -/
@[expose] def runCount (n : Nat) : Nat := if n ≤ 2147483646 then n else 0

/-- Per-channel positions in the trace of the MMA lane. -/
@[expose] def polls (d : D) : Nat × Nat :=
  let i := d.i
  let n := d.limit
  match d.site with
  | .setMaxReg | .ldNum | .bar0 => (0, 0)
  | .qkBar | .kvWait => (i, i - 1)
  | .qkShfl | .qkBar2 | .qkSkip | .qkElect | .qk _ | .qkCommit => (i + 1, i - 1)
  | .pvBar | .pWait => (min (i + 1) n, i - 1)
  | .pvShfl | .pvBar2 | .pvSkip | .pvElect | .pv _ | .pvCommit1 | .pvCommit2 =>
    (min (i + 1) n, i)
  | _ => (runCount n, runCount n)

/-- Each successful poll leads directly to a broadcast. -/
@[expose] def broadcasts (d : D) : Nat :=
  (polls d).1 + (polls d).2 - (match d.site with | .qkShfl | .pvShfl => 1 | _ => 0)

theorem wait_counts (i : Nat) (w : Value) :
    polls ⟨.kvWait,i,w⟩ = (i, i - 1) ∧ polls ⟨.pWait,i,w⟩ = (min (i + 1) (low w), i - 1) :=
  ⟨rfl, rfl⟩

theorem return_counts (i : Nat) (w : Value) :
    broadcasts ⟨.dispatch,i,w⟩ = 2 * runCount (low w) := by
  simp [broadcasts, polls, D.limit, Nat.two_mul]

private theorem polls_iter (d : D) (hi : d.i ≤ d.limit) (hn : d.limit ≤ 2147483646) :
    polls (iterNext d) = (min (d.i + 1) d.limit, d.i) := by
  obtain ⟨s,i,w⟩ := d
  simp only [iterNext, D.limit] at *
  by_cases he : i = low w <;> by_cases hl : i + 1 < low w <;>
    simp [he, hl, polls, D.limit, runCount, hn] <;> omega

private theorem polls_after (d : D) (hi : d.i < d.limit) (hn : d.limit ≤ 2147483646) :
    polls (afterQk d) = (d.i + 1, d.i - 1) := by
  unfold afterQk
  split
  · rw [polls_iter d (by omega) hn]
    congr 1 <;> omega
  · change (min (d.i + 1) d.limit, d.i - 1) = _
    rw [Nat.min_eq_left hi]

/-- Increment the count of a successful poll at one of the two wait PCs. -/
@[expose] def receipt (s : Site) (e : Event) : Nat × Nat :=
  match s, e.kind with
  | .kvWait, .wait _ _ true _ _ => (1, 0)
  | .pWait, .wait _ _ true _ _ => (0, 1)
  | _, _ => (0, 0)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem polls_next {d d' : D} {L : Launch} {g : Nat} {e : Event} (hi : Inv d)
    (hz : next L g d e = some (some d')) :
    polls d' = polls d + receipt d.site e := by
  obtain ⟨s,i,v⟩ := d
  cases s
  case ldNum =>
    simp only [next] at hz
    split at hz <;> try contradiction
    rename_i bs _
    cases hw : (rebuild 3 bs).toOption <;> simp [hw] at hz
    subst d'
    rfl
  all_goals simp only [next, Inv, D.limit] at hz hi
  all_goals try (rename_i j; fin_cases j)
  all_goals try (simp only [issueNext, Fin.coe_ofNat_eq_mod, Fin.val_zero, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte] at hz)
  all_goals repeat' split at hz
  all_goals try contradiction
  all_goals try (simp only [Option.bind] at hz; split at hz <;> try contradiction)
  all_goals cases hz
  all_goals try rfl
  all_goals try (rw [polls_after _ (by exact hi.left) (by exact hi.right)])
  all_goals try (rw [polls_iter _ (by exact hi.right.left) (by exact hi.right.right)])
  all_goals simp_all [startSite, polls, receipt, D.limit, runCount, Prod.ext_iff]
  all_goals try split_ifs
  all_goals by_cases hn : low v ≤ 2147483646 <;>
    (try simp_all [polls, D.limit, runCount]) <;>
    first | omega | exact ite_eq_right_iff.mpr (fun h => by omega)

end
end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Measure -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

noncomputable section

/-- Within one iteration the QK half precedes the PV half. -/
@[expose] def Site.position : Site → Nat
  | .qkBar => 0 | .kvWait => 1 | .qkShfl => 2 | .qkBar2 | .qkSkip => 3 | .qkElect => 4
  | .qk j => 5 + j.val | .qkCommit => 13
  | .pvBar => 14 | .pWait => 15 | .pvShfl => 16 | .pvBar2 | .pvSkip => 17 | .pvElect => 18
  | .pv j => 19 + j.val | .pvCommit1 => 27 | .pvCommit2 => 28
  | _ => 0

@[expose] def measure (d : D) : Nat :=
  let top := 30 * (2 ^ 32 + 2)
  match d.site with
  | .setMaxReg => top + 2 | .ldNum => top + 1 | .bar0 => 30 * (d.limit + 1) + 29
  | .finBar => 5 | .finElect => 4 | .finCommit => 3 | .bar1 => 2 | .setMaxRegInc => 1
  | .dispatch => 0
  | s => 30 * (d.limit + 1 - d.i) + (28 - s.position)

theorem low_lt (v : Value) : low v < 2 ^ 32 := by
  simp only [low, Ref.Mma.low, truncBits, BitVec.toNat_ofNat]
  omega

theorem measure_bound (d : D) : measure d ≤ 30 * (2 ^ 32 + 2) + 2 := by
  obtain ⟨s,i,v⟩ := d
  have := low_lt v
  cases s <;> simp only [measure, D.limit, Site.position] <;> omega

end
end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Nc -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- No event payload stops an active Mma fragment. -/
public theorem no_stop {L g d e} (live : d.site ≠ .dispatch) :
    next L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first | (solve | cases stop) | (solve | simp [hs] at live) | split at stop
  all_goals rename_i bs _; cases h : (rebuild 3 bs).toOption <;> simp [h] at stop

end PTX.Kernels.InklingRelDecode.Proof.Mma

end

/-! ## Mma.OperandLayout -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Operands

open PTX.EventFrame

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat} {e : Event}
  {o : Option TState}

theorem ofExec_of_allOk {Q : Tmpl → Prop} {r : Exec Tmpl} (hub : ∀ f, Q (.ub f))
    (h : AllOk Q r) : Q (ofExec r) := by
  cases r with
  | error f => exact hub _
  | ok m => exact h

theorem allOk_okBind {α β : Type} {Q : β → Prop} {r : Exec α} {a : α} {f : α → Exec β}
    (hr : r = .ok a) (h : AllOk Q (f a)) : AllOk Q (r >>= f) := by
  subst hr
  exact h

/-- The operand fields of an MMA issue: D address `c`, A address `aT`, the descriptor decoded
from the word `i`, the CTAs of the descriptor's group, accumulate flag and output masks. -/
private def MmaFields (L : Launch) (g : Nat) (grp : CtaGroup) (ws : Bool) (kind : MmaKind)
    (c : Nat) (aT : Option Nat) (i : Nat) (acc : Bool) (ms : List Nat) (t : TState) :
    Tmpl → Prop
  | .tc (.mma d s acc' ms') u => d = c ∧ s.aTmem = aT ∧
      TcMma.decode grp ws kind i = some s.descriptor ∧
      (∃ ctas, L.ctaGroup (g / L.block) s.descriptor.group = some ctas ∧
        ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta) ∧
      acc' = acc ∧ ms' = ms ∧ u = PTX.next t
  | .ub _ => True
  | _ => False

/-- `makeOperands` keeps the descriptor, reads A from shared memory and takes the group's CTAs. -/
theorem makeOperands_fields {issuer : Nat} {d : TcMma.Descriptor} {a b : TcShared.Descriptor}
    {s : TcMma.OperandSpec} (h : TcMma.makeOperands L issuer d a b = some s) :
    s.descriptor = d ∧ s.aTmem = none ∧ ∃ ctas, L.ctaGroup issuer d.group = some ctas ∧
      ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta := by
  unfold TcMma.makeOperands at h
  cases hc : L.ctaGroup issuer d.group with
  | none => simp [hc] at h
  | some ctas =>
    cases hlo : ctas.head? <;> cases hhi : ctas.getLast? <;> simp [hc, hlo, hhi] at h
    subst h
    exact ⟨rfl, rfl, ctas, rfl, hlo, hhi⟩

private theorem mmaFields_event {grp : CtaGroup} {ws : Bool} {kind : MmaKind} {c : Nat}
    {aT : Option Nat} {i : Nat} {acc : Bool} {ms : List Nat} {tm : Tmpl}
    (hm : MmaFields L g grp ws kind c aT i acc ms t tm) (hf : Fires pc tm e o) :
    (∃ s, e.kind = .tc (.mma c s acc ms) ∧ s.aTmem = aT ∧
      TcMma.decode grp ws kind i = some s.descriptor ∧
      ∃ ctas, L.ctaGroup (g / L.block) s.descriptor.group = some ctas ∧
        ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta) ∨
      ∃ f, e.kind = .ub f := by
  cases tm <;> simp only [MmaFields] at hm
  case tc k u =>
    cases k <;> simp only at hm
    obtain ⟨rfl, h2, h3, h4, rfl, rfl, rfl⟩ := hm
    simp only [Fires] at hf
    exact .inl ⟨_, congrArg Event.kind hf.1, h2, h3, h4⟩
  case ub f =>
    simp only [Fires] at hf
    exact .inr ⟨f, congrArg Event.kind hf.1⟩

/-- **A `tcgen05.mma` with A in Tensor Memory** issues with the D address, the A address and the
descriptor of its registers, or is undefined behaviour. -/
theorem fires_tcMmaTmem_fields {m : TcMmaInstr} {ta : Nat} {aoff : Int} {vd va vi : BitVec 64}
    {a' : Nat} {msv : List (BitVec 64)} {acc : Bool} {rI : Opnd}
    (hr : m.rule = some .threadTc) (hmA : m.a = .tmem ta aoff) (hmI : m.idesc = rI)
    (hd : readBits L g t 32 (.reg m.d) = .ok vd) (hA : readBits L g t 32 (.reg ta) = .ok va)
    (ho : tmemOffset va.toNat aoff = .ok a') (hI : readBits L g t 32 rI = .ok vi)
    (hm : m.mask.mapM (readBits L g t 32) = .ok msv) (he : mmaEnable t m.enableD = .ok acc)
    (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e o) :
    (∃ s, e.kind = .tc (.mma vd.toNat s acc (msv.map BitVec.toNat)) ∧ s.aTmem = some a' ∧
      TcMma.decode m.group m.ws m.kind vi.toNat = some s.descriptor ∧
      ∃ ctas, L.ctaGroup (g / L.block) s.descriptor.group = some ctas ∧
        ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta) ∨
      ∃ f, e.kind = .ub f := by
  refine mmaFields_event (t := t) (tm := eventTmpl A L g t (.tcMma m)) ?_ hf
  have hmt : mmaTmpl L g t m = mmaTmemTmpl L g t m.group m.ws m.kind m.d ta aoff m.bdesc
      m.idesc m.mask m.enableD m.zeroColumnMask m.collectors := by
    simp only [mmaTmpl, hr, hmA]
  simp only [eventTmpl, tcTmpl, hmt, mmaTmemTmpl, hmI]
  refine ofExec_of_allOk (fun _ => trivial) ?_
  split
  · refine allOk_okBind hd ?_
    refine allOk_okBind hA ?_
    refine allOk_okBind ho ?_
    refine allOk_bind fun _ => ?_
    refine allOk_okBind hI ?_
    refine allOk_okBind hm ?_
    split
    · refine allOk_okBind he ?_
      refine allOk_bind fun _ => ?_
      split
      · split
        · rename_i desc hdi
          split
          · exact trivial
          · split
            · rename_i spec hs
              obtain ⟨h1, -, ctas, h3, h4, h5⟩ := makeOperands_fields hs
              refine ⟨rfl, rfl, ?_, ⟨ctas, ?_, h4, h5⟩, rfl, rfl, rfl⟩
              · rw [h1]; exact hdi
              · rw [h1]; exact h3
            · exact trivial
        · exact trivial
      · exact trivial
    · exact trivial
  · exact trivial

/-- **A `tcgen05.mma` with A in shared memory** issues with the D address and the descriptor of
its registers and no Tensor Memory A, or is undefined behaviour. -/
theorem fires_tcMmaSmem_fields {m : TcMmaInstr} {ad : Opnd} {vd vi : BitVec 64}
    {msv : List (BitVec 64)} {acc : Bool} {rI : Opnd}
    (hr : m.rule = some .threadTc) (hmA : m.a = .smem ad) (hmI : m.idesc = rI)
    (hd : readBits L g t 32 (.reg m.d) = .ok vd) (hI : readBits L g t 32 rI = .ok vi)
    (hm : m.mask.mapM (readBits L g t 32) = .ok msv) (he : mmaEnable t m.enableD = .ok acc)
    (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e o) :
    (∃ s, e.kind = .tc (.mma vd.toNat s acc (msv.map BitVec.toNat)) ∧ s.aTmem = none ∧
      TcMma.decode m.group m.ws m.kind vi.toNat = some s.descriptor ∧
      ∃ ctas, L.ctaGroup (g / L.block) s.descriptor.group = some ctas ∧
        ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta) ∨
      ∃ f, e.kind = .ub f := by
  refine mmaFields_event (t := t) (tm := eventTmpl A L g t (.tcMma m)) ?_ hf
  have hmt : mmaTmpl L g t m = mmaSmemTmpl L g t m.group m.ws m.kind m.d ad m.bdesc
      m.idesc m.mask m.enableD m.zeroColumnMask m.collectors := by
    simp only [mmaTmpl, hr, hmA]
  simp only [eventTmpl, tcTmpl, hmt, mmaSmemTmpl, hmI]
  refine ofExec_of_allOk (fun _ => trivial) ?_
  split
  · refine allOk_okBind hd ?_
    refine allOk_bind fun _ => ?_
    refine allOk_bind fun _ => ?_
    refine allOk_okBind hI ?_
    refine allOk_okBind hm ?_
    split
    · refine allOk_okBind he ?_
      refine allOk_bind fun _ => ?_
      split
      · split
        · split
          · rename_i desc hdi
            split
            · rename_i spec hs
              obtain ⟨h1, h2, ctas, h3, h4, h5⟩ := makeOperands_fields hs
              refine ⟨rfl, h2, ?_, ⟨ctas, ?_, h4, h5⟩, rfl, rfl, rfl⟩
              · rw [h1]; exact hdi
              · rw [h1]; exact h3
            · exact trivial
          · exact trivial
        · exact trivial
      · exact trivial
    · exact trivial
  · exact trivial

private def MmaDescs (wa wb : Nat) : Tmpl → Prop
  | .tc (.mma _ s _ _) _ => TcShared.decode wa = some s.a ∧ TcShared.decode wb = some s.b
  | .ub _ => True
  | _ => False

private theorem makeOperands_descs {issuer : Nat} {d : TcMma.Descriptor} {a b : TcShared.Descriptor}
    {s : TcMma.OperandSpec} (h : TcMma.makeOperands L issuer d a b = some s) :
    s.a = a ∧ s.b = b := by
  unfold TcMma.makeOperands at h
  cases hc : L.ctaGroup issuer d.group with
  | none => simp [hc] at h
  | some ctas =>
    cases hlo : ctas.head? <;> cases hhi : ctas.getLast? <;> simp [hc, hlo, hhi] at h
    subst h
    exact ⟨rfl, rfl⟩

private theorem mmaDescs_event {wa wb : Nat} {tm : Tmpl} (hm : MmaDescs wa wb tm)
    (hf : Fires pc tm e o)
    {c : Nat} {s : TcMma.OperandSpec} {acc : Bool} {ms : List Nat}
    (he : e.kind = .tc (.mma c s acc ms)) :
    TcShared.decode wa = some s.a ∧ TcShared.decode wb = some s.b := by
  cases tm <;> simp only [MmaDescs] at hm
  case tc k u =>
    cases k <;> simp only at hm
    simp only [Fires] at hf
    rw [hf.1] at he
    cases he
    exact hm
  case ub f =>
    simp only [Fires] at hf
    rw [hf.1] at he
    cases he

/-- **A `tcgen05.mma` with A in shared memory**: its descriptors decode its A and B words. -/
theorem fires_tcMmaSmem_desc {m : TcMmaInstr} {ad : Opnd} {va vb : BitVec 64}
    (hr : m.rule = some .threadTc) (hmA : m.a = .smem ad)
    (hA : readBits L g t 64 ad = .ok va) (hB : readBits L g t 64 m.bdesc = .ok vb)
    (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e o) {c : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {ms : List Nat} (he : e.kind = .tc (.mma c s acc ms)) :
    TcShared.decode va.toNat = some s.a ∧ TcShared.decode vb.toNat = some s.b := by
  refine mmaDescs_event (tm := eventTmpl A L g t (.tcMma m)) ?_ hf he
  have hmt : mmaTmpl L g t m = mmaSmemTmpl L g t m.group m.ws m.kind m.d ad m.bdesc
      m.idesc m.mask m.enableD m.zeroColumnMask m.collectors := by
    simp only [mmaTmpl, hr, hmA]
  simp only [eventTmpl, tcTmpl, hmt, mmaSmemTmpl]
  refine ofExec_of_allOk (fun _ => trivial) ?_
  split
  · refine allOk_bind fun _ => ?_
    refine allOk_okBind hA ?_
    refine allOk_okBind hB ?_
    refine allOk_bind fun _ => ?_
    refine allOk_bind fun _ => ?_
    split
    · refine allOk_bind fun _ => ?_
      refine allOk_bind fun _ => ?_
      split
      · rename_i da hda
        split
        · rename_i db hdb
          split
          · split
            · rename_i spec hs
              obtain ⟨h1, h2⟩ := makeOperands_descs hs
              exact ⟨by rw [hda, h1], by rw [hdb, h2]⟩
            · exact trivial
          · exact trivial
        · exact trivial
      · exact trivial
    · exact trivial
  · exact trivial

/-- **A `tcgen05.mma` with A in Tensor Memory**: both its descriptors decode its B word. -/
theorem fires_tcMmaTmem_desc {m : TcMmaInstr} {ta : Nat} {aoff : Int} {vb : BitVec 64}
    (hr : m.rule = some .threadTc) (hmA : m.a = .tmem ta aoff)
    (hB : readBits L g t 64 m.bdesc = .ok vb)
    (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e o) {c : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {ms : List Nat} (he : e.kind = .tc (.mma c s acc ms)) :
    TcShared.decode vb.toNat = some s.a ∧ TcShared.decode vb.toNat = some s.b := by
  refine mmaDescs_event (tm := eventTmpl A L g t (.tcMma m)) ?_ hf he
  have hmt : mmaTmpl L g t m = mmaTmemTmpl L g t m.group m.ws m.kind m.d ta aoff m.bdesc
      m.idesc m.mask m.enableD m.zeroColumnMask m.collectors := by
    simp only [mmaTmpl, hr, hmA]
  simp only [eventTmpl, tcTmpl, hmt, mmaTmemTmpl]
  refine ofExec_of_allOk (fun _ => trivial) ?_
  split
  · refine allOk_bind fun _ => ?_
    refine allOk_bind fun _ => ?_
    refine allOk_bind fun _ => ?_
    refine allOk_okBind hB ?_
    refine allOk_bind fun _ => ?_
    refine allOk_bind fun _ => ?_
    split
    · refine allOk_bind fun _ => ?_
      refine allOk_bind fun _ => ?_
      split
      · rename_i db hdb
        split
        · split
          · exact trivial
          · split
            · rename_i spec hs
              obtain ⟨h1, h2⟩ := makeOperands_descs hs
              exact ⟨by rw [hdb, h1], by rw [hdb, h2]⟩
            · exact trivial
        · exact trivial
      · exact trivial
    · exact trivial
  · exact trivial

/-- A descriptor word with zero reserved bits, the version 1 and a documented swizzle code
decodes. -/
private theorem sharedDecode_of {x : Nat} {sw : TcShared.Swizzle}
    (hs : TcShared.decodeSwizzle (x / 2 ^ 61 % 8) = some sw)
    (hc : x < 2 ^ 64 ∧ x / 2 ^ 15 % 2 = 0 ∧ x / 2 ^ 31 % 2 = 0 ∧ x / 2 ^ 46 % 8 = 1 ∧
      x / 2 ^ 54 % 128 = 0) :
    ∃ d, TcShared.decode x = some d := by
  unfold TcShared.decode
  rw [hs]
  simp only [hc, and_self, ↓reduceIte, Option.some.injEq, exists_eq']

/-- A descriptor `lo + hi·2^32` with bits 15 and 31 of `lo` clear and a high word with the
version 1, zero reserved bits and a documented swizzle code decodes. (Stated through
`sharedDecode_of`, so that the kernel never checks the decoder at the sum.) -/
theorem sharedDecode_some {lo hi : Nat} {sw : TcShared.Swizzle} (hlo : lo < 2 ^ 31)
    (h15 : lo / 2 ^ 15 % 2 = 0) (hhi : hi < 2 ^ 32) (hv : hi / 2 ^ 14 % 8 = 1)
    (hr : hi / 2 ^ 22 % 128 = 0) (hs : TcShared.decodeSwizzle (hi / 2 ^ 29 % 8) = some sw) :
    ∃ d, TcShared.decode (lo + hi * 2 ^ 32) = some d :=
  sharedDecode_of
    (by rw [show (lo + hi * 2 ^ 32) / 2 ^ 61 % 8 = hi / 2 ^ 29 % 8 by omega]; exact hs)
    (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Mma.Operands

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.EventFrame Operands

private def Layout (L : Launch) (g : Nat) (d : TcMma.Descriptor) (sharedA : Bool) : Tmpl → Prop
  | .tc (.mma _ s _ _) _ => s.descriptor=d ∧ s.aTmem.isNone=sharedA ∧
      ∃ ctas, L.ctaGroup (g/L.block) d.group=some ctas ∧
        ctas.head?=some s.lowCta ∧ ctas.getLast?=some s.highCta
  | .ub _ => True
  | _ => False

variable {A : List Assumption} {L : Launch} {g pc dst : Nat} {t : TState} {o : Option TState}
  {s : TcMma.OperandSpec} {acc : Bool} {ms : List Nat} {ins : TcMmaInstr}

private theorem layout_event {d share tm} (h : Layout L g d share tm)
    (fire : Fires pc tm ⟨pc,.tc (.mma dst s acc ms)⟩ o) :
    s.descriptor=d ∧ s.aTmem.isNone=share ∧
      ∃ ctas, L.ctaGroup (g/L.block) d.group=some ctas ∧
        ctas.head?=some s.lowCta ∧ ctas.getLast?=some s.highCta := by
  cases tm <;> simp only [Layout] at h
  case tc k u => cases k <;> simp only at h; cases fire.1; exact h
  case ub => cases fire.1

/-- Inverting an actual issue keeps the instruction descriptor independently of
the contents or representability of the Tensor Memory destination register. The operand
CTAs are the first and last of the issuer's group. -/
theorem issue_layout {v : BitVec 64} {d} (rule : ins.rule=some .threadTc)
    (word : readBits L g t 32 ins.idesc=.ok v)
    (decode : TcMma.decode ins.group ins.ws ins.kind v.toNat=some d)
    (fire : Fires pc (eventTmpl A L g t (.tcMma ins)) ⟨pc,.tc (.mma dst s acc ms)⟩ o) :
    s.descriptor=d ∧ s.aTmem.isNone=(match ins.a with | .smem _ => true | .tmem .. => false) ∧
      ∃ ctas, L.ctaGroup (g/L.block) d.group=some ctas ∧
        ctas.head?=some s.lowCta ∧ ctas.getLast?=some s.highCta := by
  apply layout_event (fire := fire)
  cases source : ins.a with
  | smem addr =>
    simp only [eventTmpl,tcTmpl,mmaTmpl,rule,source,mmaSmemTmpl]
    apply ofExec_of_allOk (fun _ => trivial)
    split
    · iterate 3 refine allOk_bind fun _ => ?_
      refine allOk_okBind word ?_
      refine allOk_bind fun _ => ?_
      split
      · iterate 2 refine allOk_bind fun _ => ?_
        split <;> try exact trivial
        split <;> try exact trivial
        rw [decode]
        simp only
        split
        · rename_i result ok
          obtain ⟨eq,none,ctas,grp,lo,hi⟩ := makeOperands_fields ok
          exact ⟨eq,by change result.aTmem.isNone=true; simp [none],ctas,grp,lo,hi⟩
        · trivial
      · trivial
    · trivial
  | tmem reg off =>
    simp only [eventTmpl,tcTmpl,mmaTmpl,rule,source,mmaTmemTmpl]
    apply ofExec_of_allOk (fun _ => trivial)
    split
    · iterate 4 refine allOk_bind fun _ => ?_
      refine allOk_okBind word ?_
      refine allOk_bind fun _ => ?_
      split
      · iterate 2 refine allOk_bind fun _ => ?_
        split <;> try exact trivial
        rw [decode]
        simp only
        split
        · trivial
        · split
          · rename_i result ok
            obtain ⟨eq,_,ctas,grp,lo,hi⟩ := makeOperands_fields ok
            exact ⟨eq,rfl,ctas,grp,lo,hi⟩
          · trivial
      · trivial
    · trivial

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Commit -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.Proof

inductive CommitSite where | qk | empty | done | final

@[expose] def CommitSite.site : CommitSite → Site
  | .qk => .qkCommit | .empty => .pvCommit1 | .done => .pvCommit2 | .final => .finCommit

@[expose] def CommitSite.reg : CommitSite → Nat
  | .qk => 549 | .empty => 567 | .done => 568 | .final => 572

@[expose] def CommitSite.offset (s : CommitSite) (i : Nat) : Nat :=
  match s with
  | .qk => Iface.sReady ⟨i % 2, by omega⟩
  | .empty => Iface.kvEmpty ⟨(i-1) % 3, by omega⟩
  | .done => Iface.oDone
  | .final => Iface.oFinal

@[expose] def CommitSite.spec (s : CommitSite) (L : Launch) (g i : Nat) : TcCommit.Spec :=
  let c := g / L.block
  ⟨.one, ⟨.shared,c,L.sharedBase + s.offset i⟩, 1, c, 1⟩

private theorem commit_code (s : CommitSite) :
    ∃ guard, kernel.code[s.site.pc]? = some ⟨guard,.tcCommit .one s.reg 0 none⟩ := by
  cases s
  · exact ⟨_,Cert.Shard4.code_tc_10⟩
  · exact ⟨_,Cert.Shard4.code_tc_11⟩
  · exact ⟨_,Cert.Shard4.code_tc_12⟩
  · exact ⟨_,Cert.Shard4.code_tc_13⟩

/-- The commit register of a native MMA state at a commit site holds the commit's mbarrier. -/
theorem commit_reg {L R i v t} (s : CommitSite) (hat : Ref.Mma.AtD L R ⟨s.site,i,v⟩ t) :
    t.regs s.reg = some (V5.Core.b32 (L.sharedBase + s.offset i)) := by
  cases s
  · obtain ⟨-,-,-,-,-,-,-,h,-⟩ := hat
    rw [Ref.Mma.regSReady_eq] at h
    show t.regs 549 = _
    rw [h]
    simp only [CommitSite.offset, Iface.sReady, ← Nat.add_assoc]
  · obtain ⟨-,-,-,-,-,-,-,-,h,-⟩ := hat
    rw [Ref.Mma.regKvEmpty_eq] at h
    show t.regs 567 = _
    rw [h]
    simp only [CommitSite.offset, Iface.kvEmpty, ← Nat.add_assoc]
  · obtain ⟨-,-,-,-,-,-,-,h,-⟩ := hat
    rw [Ref.Mma.regODone_eq] at h
    exact h
  · obtain ⟨-,-,-,-,-,-,h,-⟩ := hat
    rw [Ref.Mma.regOFinal_eq] at h
    exact h

private theorem commit_of_reg {Q L g m i t ins e o} (hp : Pre Q L m) (hg : g < L.threads)
    (s : CommitSite) (hr : t.regs s.reg = some (V5.Core.b32 (L.sharedBase + s.offset i)))
    (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .tc (.commit (s.spec L g i)) := by
  obtain ⟨guard,hins⟩ := commit_code s
  obtain rfl := Option.some.inj (hc.symm.trans hins)
  have hbase := hp.sharedRange
  have hal := hp.sharedAlignment
  have hoff : s.offset i < 213340 ∧ s.offset i % 8 = 0 := by
    cases s <;> simp [CommitSite.offset,Iface.sReady,Iface.kvEmpty,Iface.oDone,Iface.oFinal] <;>
      omega
  have hgrid : g / L.block < L.grid :=
    Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hn : g / L.block < L.nclusters := hp.nclusters ▸ hgrid
  have hplaces : ∀ k, (L.clusterPlaces k).shape = ⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have ht := V5.Core.tc_commit (group := .one) hr (by unfold sharedBytes at hbase; omega)
    (by omega) hg (s := s.spec L g i) (by
      simp [TcCommit.resolve, CommitSite.spec, Launch.rankOfCta_unit hplaces hn,
        Launch.clusterOfCta_unit hplaces hn, Launch.clusterStart_unit hplaces,
        Launch.clusterSizeOf_unit hplaces, hp.launchValid.1, hgrid])
  change Fires s.site.pc (tcCommitTmpl L g t (.tcCommit .one s.reg 0 none)) e o at hf
  rw [ht] at hf
  exact congrArg Event.kind hf.1

/-- **The commit of a native MMA state** at a commit site: on the site's mbarrier. -/
theorem commit_shape {Q L g m i v R t ins e o} (hp : Pre Q L m) (hg : g < L.threads)
    (s : CommitSite) (hat : Ref.Mma.AtD L R ⟨s.site,i,v⟩ t)
    (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .tc (.commit (s.spec L g i)) :=
  commit_of_reg hp hg s (commit_reg s hat) hc hf

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Shape -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX
open PTX.V5.Core (b32)

variable {Q : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {w : Value} {regs : Nat → Value}
  {i : Nat} {v : Value} {t : TState} {e : Event} {o : Option TState} {ins : Instr}

private theorem aligned_poll {pc dst base par a q : Nat}
    (ha : a < 2 ^ 32) (hal : a % 8 = 0) (hq : q < 2)
    (hb : t.regs base = some (b32 a)) (hr : t.regs par = some (b32 q))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait dst base 0 (.reg par) true .cta)) e o) :
    ∃ ok, e.kind = .wait ⟨.shared, g / L.block, a⟩ q ok true .cta := by
  have parity : (BitVec.ofNat 64 q).toNat % 2 = q := by
    simp only [BitVec.toNat_ofNat]
    omega
  have hw := Proof.Export.V5Ops.fires_wait_exact (by rfl) (V5.Core.mbarLoc_b32 hb ha hal)
    (V5.Core.readBits_b32 hr (by omega)) hf
  rwa [parity] at hw

/-- **The `kv_ready` poll** of a native MMA state at `kvWait`: slot `i % 3`, parity `i / 3 % 2`. -/
theorem ready_poll {R : Nat → Option Value} (hp : Pre Q L mem0)
    (ht : Ref.Mma.AtD L R ⟨.kvWait,i,v⟩ t)
    (hc : kernel.code[2462]? = some ins)
    (hf : Fires 2462 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e.kind = .wait ⟨.shared, g / L.block, L.sharedBase +
      Iface.kvReady ⟨i % 3, by omega⟩⟩ (i / 3 % 2) ok true .cta := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_3)
  obtain ⟨-, -, -, -, -, -, -, -, h474, h545⟩ := ht
  rw [Ref.Mma.regKvBar_eq] at h474
  rw [Ref.Mma.regKvPar_eq] at h545
  have hs := hp.sharedRange
  unfold sharedBytes at hs
  have ha := hp.sharedAlignment
  simp only [Iface.kvReady, ← Nat.add_assoc]
  exact aligned_poll (by omega) (by omega) (by omega) h474 h545 hf

/-- **The `p_ready` poll** of a native MMA state at `pWait`: buffer `(i - 1) % 2`, parity
`(i - 1) / 2 % 2`. -/
theorem p_poll {R : Nat → Option Value} (hp : Pre Q L mem0)
    (ht : Ref.Mma.AtD L R ⟨.pWait,i,v⟩ t)
    (hc : kernel.code[2510]? = some ins)
    (hf : Fires 2510 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ ok, e.kind = .wait ⟨.shared, g / L.block, L.sharedBase +
      Iface.pReady ⟨(i - 1) % 2, by omega⟩⟩ ((i - 1) / 2 % 2) ok true .cta := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_4)
  obtain ⟨-, -, -, -, -, -, -, -, -, h557, h558⟩ := ht
  rw [Ref.Mma.regPBar_eq] at h557
  rw [Ref.Mma.regPPar_eq] at h558
  have hs := hp.sharedRange
  unfold sharedBytes at hs
  have ha := hp.sharedAlignment
  simp only [Iface.pReady, ← Nat.add_assoc]
  exact aligned_poll (by omega) (by omega) (by omega) h557 h558 hf

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- Barrier-1 count relative to the start of the current dispatch round. -/
@[expose] def publicationPhase : Site → Nat
  | .setMaxReg | .ldNum | .bar0 => 1
  | .setMaxRegInc | .dispatch => 3
  | _ => 2

private theorem site_hit_Publication (s : Site)
    : s.pc ∈ Lib.barOneSites ↔ s = .bar0 ∨ s = .bar1 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem publication_next {L g d ev dn} (hn : next L g d ev = some (some dn)) :
    publicationPhase dn.site = publicationPhase d.site +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_Publication]
  obtain ⟨s,i,v⟩ := d
  cases s
  case ldNum =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i bs _
    cases hw : (rebuild 3 bs).toOption <;> simp [hw] at hn
    subst dn
    rfl
  all_goals simp only [next,issueNext,afterQk,iterNext,startSite] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Ref -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- Integer interpretation of the shared loop bound, allowing every value with this pattern. -/
@[expose] def readsCount (v : Value) (n : Nat) : Prop :=
  (Proof.Ref.Mma.wordBits v).isSome ∧ low v = n

@[expose] def Site.hasCount : Site → Bool
  | .setMaxReg | .ldNum => false
  | _ => true

@[expose] def Ref (n : Nat) (d : D) : Prop := d.site.hasCount → readsCount d.word n

theorem initial_ref (n : Nat) : Ref n {} := by intro h; cases h

theorem ref_count {n : Nat} {d : D} (hr : Ref n d) (hc : d.site.hasCount) :
    d.limit = n := (hr hc).right

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.ShuffleBalance -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- A successful poll obliges the lane to broadcast once. -/
@[expose] def owed : Site → Nat
  | .qkShfl | .pvShfl => 1
  | _ => 0

private theorem after_debt (d : D) : owed (afterQk d).site = 0 := by
  simp only [afterQk, iterNext]; split_ifs <;> rfl

private theorem iter_debt (d : D) : owed (iterNext d).site = 0 := by
  unfold iterNext; split_ifs <;> rfl

private theorem off (s : Site) (h : owed s=0) : Lib.canShuffle s.pc=false := by
  cases s <;> first | contradiction | decide +kernel | (rename_i j; fin_cases j <;> decide +kernel)

theorem owed_next {d dn : D} {L g ev} (src : Lib.CollectiveAt d.site.pc ev)
    (hn : next L g d ev = some (some dn)) :
    (Execution.isShfl ev).toNat + owed dn.site =
      owed d.site + (receipt d.site ev).1 + (receipt d.site ev).2 := by
  obtain ⟨s,i,v⟩ := d
  cases s
  case kvWait | pWait =>
    have off := src.shuffle (off _ rfl)
    rw [off]
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i ok _ _ he
    cases ok <;> cases hn <;> simp [receipt,he,owed]
  case qkShfl | pvShfl =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i he
    obtain ⟨_,_⟩ := ev
    cases he
    cases hn; split <;> rfl
  all_goals have off := src.shuffle (off _ rfl)
  all_goals rw [off]
  case ldNum =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i bs _
    cases h : (rebuild 3 bs).toOption <;> simp [h] at hn
    subst dn; rfl
  all_goals simp only [next] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals simp only [Bool.toNat_false, Nat.zero_add, receipt, owed, Nat.add_zero]
  all_goals first | apply after_debt | apply iter_debt |
    (unfold startSite; split_ifs <;> rfl) | (unfold issueNext; split_ifs <;> rfl)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.MeasureNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

private theorem next_iter {s i v} (lo : i≤D.limit ⟨s,i,v⟩) :
    measure (iterNext ⟨s,i,v⟩)<30*(D.limit ⟨s,i,v⟩+1-i) := by
  by_cases h : i=low v
  · simp [iterNext,D.limit,measure,h]
  · by_cases h' : i+1<low v <;>
      simp only [iterNext,D.limit,h,h',↓reduceIte,measure,Site.position] at * <;> omega

private theorem after_qk {s i v} (lo : i<D.limit ⟨s,i,v⟩) (pos : s.position<14)
    (eq : measure ⟨s,i,v⟩=30*(D.limit ⟨s,i,v⟩+1-i)+(28-s.position)) :
    measure (afterQk ⟨s,i,v⟩)<measure ⟨s,i,v⟩ := by
  unfold afterQk
  split
  · have := next_iter lo.le
    omega
  · rw [eq]
    change 30*(low v+1-i)+(28-14)<30*(low v+1-i)+(28-s.position)
    omega

theorem measure_next {L g d dn ev} (hi : Inv d) (step : next L g d ev=some (some dn)) :
    measure dn+ev.counts.toNat≤measure d := by
  have cnt : ev.counts.toNat≤1 := by cases ev.counts <;> decide
  obtain ⟨s,i,v⟩ := d
  cases s
  case ldNum =>
    simp only [next] at step
    split at step <;> try contradiction
    rename_i bs _
    cases h : (rebuild 3 bs).toOption <;> simp [h] at step
    cases step
    have := low_lt v
    rename_i w
    have := low_lt w
    simp only [measure,D.limit]
    omega
  case' kvWait | pWait =>
    simp only [next] at step
    split at step <;> try contradiction
    rename_i l q ok a sc kind
    split at step
    · cases step
      simp only [measure,Site.position,D.limit]
      omega
    · cases step
      have no : ev.counts=false := by
        cases ev; simp_all [Event.counts]
      simp [no]
  all_goals simp only [next,issueNext,startSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (apply Nat.le_trans (Nat.add_le_add_left cnt _) (Nat.succ_le_of_lt
        (after_qk hi.1 (by decide) rfl)))
    | (have small := next_iter hi.2.1; simp only [measure,Site.position] at *; omega)
    | (simp only [measure,Site.position,Inv,D.limit] at *; omega)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Time -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- The MMA band begins 100 ticks into each slot. -/
@[expose] def slotTime (block : Nat) : Nat := Lib.Slots.mma block

@[expose] def time (d : D) : Nat :=
  let finish := Lib.Slots.finish
  match d.site with
  | .setMaxReg => Lib.Slots.enter | .ldNum => 287 | .bar0 => Lib.Slots.reuse
  | .finBar => finish - 100 | .finElect => finish - 96 | .finCommit => finish - 92
  | .bar1 => finish + 276 | .setMaxRegInc => finish + 280 | .dispatch => finish + 284
  | s => slotTime d.i + s.position

theorem wait_times (i : Nat) (v : Value) :
    time ⟨.kvWait,i,v⟩ = slotTime i + 1 ∧ time ⟨.pWait,i,v⟩ = slotTime i + 15 :=
  ⟨rfl, rfl⟩

theorem channel_times (r : Nat) (v : Value) :
    time ⟨.kvWait,r,v⟩ = Lib.Slots.readyWait r ∧
    time ⟨.qkCommit,r,v⟩ = Lib.Slots.scoreCommit r ∧
    time ⟨.pWait,r+1,v⟩ = Lib.Slots.probWait r ∧
    time ⟨.pvCommit1,r+1,v⟩ = Lib.Slots.emptyCommit r ∧
    time ⟨.pvCommit2,r,v⟩ = Lib.Slots.doneCommit r ∧
    time ⟨.finCommit,r,v⟩ = Lib.Slots.finalCommit := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem time_bounds {d : D} (hi : Inv d) :
    2 ≤ time d ∧ time d ≤ Lib.Slots.finish + 284 := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Inv, time, Site.position, slotTime,
    Lib.Slots.frame, Lib.Slots.stride, Lib.Slots.finish,
    Lib.Slots.enter, Lib.Slots.reuse, Lib.Slots.mma] at hi ⊢ <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.OperandWords -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX Operands
open PTX.V5.Core (b32 b64 readBits_b32 readBits_b64 toNat_ofNat_lt
  mmaEnable_reg tmemOffset_of)

@[expose] def masks : List Opnd := List.replicate 4 (.imm 0)

@[expose] def qOp (j : Fin 8) := TcMmaInstr.dense .one false .f16 547
  (.smem (.reg (2027+2*j.val))) (.reg (2028+2*j.val)) (.reg 548) masks
  (.reg (if j.val=0 then 9 else 11))

@[expose] def vOp (j : Fin 8) := TcMmaInstr.dense .one false .f16 564
  (.tmem 565 (8*j.val : Nat)) (.reg (2044+j.val)) (.reg 566) masks
  (.reg (if j.val=0 then 14 else 16))

theorem qcode (j : Fin 8) :
    kernel.code[qkPc j]?=some ⟨some (10,false),.tcMma (qOp j)⟩ := by
  fin_cases j
  · exact (code_at% 2483)
  · exact (code_at% 2486)
  · exact (code_at% 2488)
  · exact (code_at% 2490)
  · exact (code_at% 2492)
  · exact (code_at% 2494)
  · exact (code_at% 2496)
  · exact (code_at% 2498)

theorem vcode (j : Fin 8) :
    kernel.code[pvPc j]?=some ⟨some (15,false),.tcMma (vOp j)⟩ := by
  fin_cases j
  · exact (code_at% 2530)
  · exact (code_at% 2533)
  · exact (code_at% 2535)
  · exact (code_at% 2537)
  · exact (code_at% 2539)
  · exact (code_at% 2541)
  · exact (code_at% 2543)
  · exact (code_at% 2545)

@[expose] def qWord (L : Launch) (j : Fin 8) := qLo L + (2*(j.val%4)+512*(j.val/4))
@[expose] def kWord (L : Launch) (i : Nat) (j : Fin 8) := kLo L (i%3) + (2*(j.val%4)+1024*(j.val/4))
@[expose] def vWord (L : Launch) (i : Nat) (j : Fin 8) := vLo L ((i-1)%3)+128*j.val

variable {Q : Params} {L : Launch} {m : Mem0} {g i dst : Nat} {R : Nat → Option Value} {v : Value}
  {t : TState} {ins : Instr} {o : Option TState} {s : TcMma.OperandSpec} {b : Bool} {ms : List Nat}

private theorem desc_ref {a b : Nat} (h : a = b) : Ref.Mma.desc a = desc b := by
  subst h
  show Value.bits 64 (BitVec.ofNat 64 _) = Value.bits 64 (BitVec.ofNat 64 _)
  rw [Nat.add_comm]
  rfl

private theorem vdesc_ref {a b : Nat} (h : a = b) : Ref.Mma.vdesc a = vdesc b := by
  subst h
  show Value.bits 64 (BitVec.ofNat 64 _) = Value.bits 64 (BitVec.ofNat 64 _)
  rw [Nat.add_comm, Nat.add_assoc]
  rfl

private theorem tmem_zero {x y : Option Value} {c : Nat} (h : Ref.Mma.TmemReg x y c)
    (hz : x = some (b32 0)) : y = some (b32 ((0 + c) % 2 ^ 32)) := h 0 hz

/-- The operand registers of the QK issue `j` in the native MMA state. -/
theorem qk_regs (j : Fin 8) (ht : Ref.Mma.AtD L R ⟨.qk j,i,v⟩ t) :
    t.regs (2027+2*j.val)=some (desc (qWord L j)) ∧
      t.regs (2028+2*j.val)=some (desc (kWord L i j)) ∧ t.regs 548=some (b32 qkIdesc) ∧
      (t.regs 463=some (b32 0) → t.regs 547=some (b32 ((0+128*(i%2))%2^32))) ∧
      t.regs (if j.val=0 then 9 else 11)=some (.pred (decide (j.val≠0))) := by
  obtain ⟨-,-,-,-,-,-,⟨-,-,-,-,-,-,-,-,-,hq,-⟩,-,-,-,h547,h548,hK,hen⟩ := ht
  refine ⟨?_,hK.trans (congrArg some (desc_ref rfl)),h548,
    fun hz => tmem_zero h547 (Ref.Mma.regTmem_eq ▸ hz),?_⟩
  · obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩ := hq
    fin_cases j
    · exact q1.trans (congrArg some (desc_ref rfl))
    · exact q2.trans (congrArg some (desc_ref rfl))
    · exact q3.trans (congrArg some (desc_ref rfl))
    · exact q4.trans (congrArg some (desc_ref rfl))
    · exact q5.trans (congrArg some (desc_ref rfl))
    · exact q6.trans (congrArg some (desc_ref rfl))
    · exact q7.trans (congrArg some (desc_ref rfl))
    · exact q8.trans (congrArg some (desc_ref rfl))
  · by_cases h0 : j.val=0 <;> simp only [h0, ↓reduceIte] at hen ⊢ <;> simpa [h0] using hen

/-- The operand registers of the PV issue `j` in the native MMA state. -/
theorem pv_regs (j : Fin 8) (ht : Ref.Mma.AtD L R ⟨.pv j,i,v⟩ t) :
    t.regs (2044+j.val)=some (vdesc (vWord L i j)) ∧ t.regs 566=some (b32 pvIdesc) ∧
      (t.regs 463=some (b32 0) → t.regs 564=some (b32 ((0+256)%2^32)) ∧
        t.regs 565=some (b32 ((0+128*((i-1)%2))%2^32))) ∧
      t.regs (if j.val=0 then 14 else 16)
        =some (.pred (if j.val=0 then decide (i≠1) else true)) := by
  obtain ⟨-,-,-,-,-,-,⟨-,-,-,-,-,-,-,-,-,-,h564⟩,-,-,-,-,h565,h566,hV,hen⟩ := ht
  refine ⟨hV.trans (congrArg some (vdesc_ref rfl)),h566,fun hz =>
    ⟨tmem_zero h564 (Ref.Mma.regTmem_eq ▸ hz),tmem_zero h565 (Ref.Mma.regTmem_eq ▸ hz)⟩,?_⟩
  rw [Ref.Mma.regPvAcc_eq] at hen
  by_cases h0 : j.val=0 <;> simp only [h0, ↓reduceIte] at hen ⊢ <;> exact hen

theorem q_operands (hp : Pre Q L m) (j : Fin 8) (ht : Ref.Mma.AtD L R ⟨.qk j,i,v⟩ t)
    (hc : kernel.code[qkPc j]?=some ins)
    (hf : Fires (qkPc j) (eventTmpl Assumptions.all L g t ins.op)
      ⟨qkPc j,.tc (.mma dst s b ms)⟩ o) :
    s.descriptor=Lib.qkDesc ∧ s.aTmem=none ∧
      s.a=⟨qWord L j*16,0,1024,0,false,false,.b128⟩ ∧
      s.b=⟨kWord L i j*16,0,1024,0,false,false,.b128⟩ ∧
      ∃ ctas, L.ctaGroup (g/L.block) .one=some ctas ∧
        ctas.head?=some s.lowCta ∧ ctas.getLast?=some s.highCta := by
  obtain rfl := Option.some.inj (hc.symm.trans (qcode j))
  obtain ⟨hA,hB,hI,-,-⟩ := qk_regs j ht
  have room := hp.sharedRange
  change L.sharedBase+213340≤2^18 at room
  have jq := j.isLt
  have qa : qWord L j < 2^15 := by dsimp [qWord,qLo]; omega
  have kb : kWord L i j < 2^15 := by dsimp [kWord,kLo]; omega
  have layout := issue_layout (ins := qOp j) rfl (readBits_b32 hI (by decide))
    (d := Lib.qkDesc) (by change TcMma.decode .one false .f16 qkIdesc=_; decide +kernel) hf
  have ra := readBits_b64 (L := L) (g := g) hA (by unfold descHi; omega)
  have rb := readBits_b64 (L := L) (g := g) hB (by unfold descHi; omega)
  obtain ⟨da,db⟩ := fires_tcMmaSmem_desc (m := qOp j) rfl rfl ra rb hf rfl
  rw [toNat_ofNat_lt (by unfold descHi; omega),Lib.decode_k qa] at da
  rw [toNat_ofNat_lt (by unfold descHi; omega),Lib.decode_k kb] at db
  obtain ⟨desc,noA,ctas,grp,lo,hi⟩ := layout
  exact ⟨desc,Option.isNone_iff_eq_none.mp noA,
    (Option.some.inj da).symm,(Option.some.inj db).symm,ctas,grp,lo,hi⟩

theorem v_operands (hp : Pre Q L m) (j : Fin 8) (ht : Ref.Mma.AtD L R ⟨.pv j,i,v⟩ t)
    (hc : kernel.code[pvPc j]?=some ins)
    (hf : Fires (pvPc j) (eventTmpl Assumptions.all L g t ins.op)
      ⟨pvPc j,.tc (.mma dst s b ms)⟩ o) :
    s.descriptor=Lib.pvDesc ∧ (∃ addr, s.aTmem=some addr) ∧ s.a=s.b ∧
      s.b=⟨vWord L i j*16,16384,1024,0,false,false,.b128⟩ ∧
      ∃ ctas, L.ctaGroup (g/L.block) .one=some ctas ∧
        ctas.head?=some s.lowCta ∧ ctas.getLast?=some s.highCta := by
  obtain rfl := Option.some.inj (hc.symm.trans (vcode j))
  obtain ⟨hB,hI,-,-⟩ := pv_regs j ht
  have room := hp.sharedRange
  change L.sharedBase+213340≤2^18 at room
  have jq := j.isLt
  have vb : vWord L i j < 2^15 := by dsimp [vWord,vLo]; omega
  have layout := issue_layout (ins := vOp j) rfl (readBits_b32 hI (by decide))
    (d := Lib.pvDesc) (by change TcMma.decode .one false .f16 pvIdesc=_; decide +kernel) hf
  have rb := readBits_b64 (L := L) (g := g) hB (by unfold descHi; omega)
  obtain ⟨da,db⟩ := fires_tcMmaTmem_desc (m := vOp j) rfl rfl rb hf rfl
  have same : s.a=s.b := Option.some.inj (da.symm.trans db)
  rw [toNat_ofNat_lt (by unfold descHi; omega),Lib.decode_v vb] at db
  obtain ⟨desc,noA,ctas,grp,lo,hi⟩ := layout
  refine ⟨desc,?_,same,(Option.some.inj db).symm,ctas,grp,lo,hi⟩
  cases eq : s.aTmem with
  | some a => exact ⟨a,rfl⟩
  | none => simp [eq,vOp,TcMmaInstr.dense] at noA

private theorem zero_masks (L : Launch) (g : Nat) (t : TState) :
    masks.mapM (readBits L g t 32) = .ok [0,0,0,0] := rfl

/-- **The QK issue's destination column**: the base word's column plus the parity buffer. -/
theorem q_dst (hz : t.regs 463=some (b32 0)) (j : Fin 8) (ht : Ref.Mma.AtD L R ⟨.qk j,i,v⟩ t)
    (hc : kernel.code[qkPc j]?=some ins)
    (hf : Fires (qkPc j) (eventTmpl Assumptions.all L g t ins.op)
      ⟨qkPc j,.tc (.mma dst s b ms)⟩ o) :
    dst=128*(i%2) ∧ ms=[0,0,0,0] ∧ b=decide (j.val≠0) := by
  obtain rfl := Option.some.inj (hc.symm.trans (qcode j))
  obtain ⟨-,-,hI,hD,hE⟩ := qk_regs j ht
  have hD := hD hz
  have small : 128*(i%2) < 2^32 := by have := Nat.mod_lt i (show 0<2 by decide); omega
  rw [Nat.zero_add,Nat.mod_eq_of_lt small] at hD
  have hd := readBits_b32 (L := L) (g := g) hD small
  have hi := readBits_b32 (L := L) (g := g) hI (by decide)
  have fields := fires_tcMmaSmem_fields (m := qOp j) (L := L) (g := g) rfl rfl rfl hd hi
    (zero_masks L g t) (mmaEnable_reg hE) hf
  rcases fields with ⟨s',k,-⟩|⟨f,k⟩
  · simp only [Kind.tc.injEq,TcKind.mma.injEq] at k
    obtain ⟨rfl,-,hacc,rfl⟩ := k
    exact ⟨toNat_ofNat_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by decide))),
      by simp,hacc⟩
  · simp at k

/-- **The PV issue's destination and A columns**: the O accumulator at column 256, and the A
operand at the parity buffer plus eight columns per issue. -/
theorem v_dst (hz : t.regs 463=some (b32 0)) (j : Fin 8) (ht : Ref.Mma.AtD L R ⟨.pv j,i,v⟩ t)
    (hc : kernel.code[pvPc j]?=some ins)
    (hf : Fires (pvPc j) (eventTmpl Assumptions.all L g t ins.op)
      ⟨pvPc j,.tc (.mma dst s b ms)⟩ o) :
    dst=256 ∧ s.aTmem=some (128*((i-1)%2)+8*j.val) ∧ ms=[0,0,0,0] ∧
      b=(if j.val=0 then decide (i≠1) else true) := by
  obtain rfl := Option.some.inj (hc.symm.trans (vcode j))
  obtain ⟨-,hI,hT,hE⟩ := pv_regs j ht
  obtain ⟨hD,hA⟩ := hT hz
  have small : 128*((i-1)%2) < 2^32 := by have := Nat.mod_lt (i-1) (show 0<2 by decide); omega
  rw [Nat.zero_add,Nat.mod_eq_of_lt small] at hA
  have hd := readBits_b32 (L := L) (g := g) hD (by decide)
  have hav := readBits_b32 (L := L) (g := g) hA small
  have hi := readBits_b32 (L := L) (g := g) hI (by decide)
  have off : tmemOffset (BitVec.ofNat 64 (128*((i-1)%2))).toNat (8*j.val : Nat)
      = .ok (128*((i-1)%2)+8*j.val) := by
    rw [toNat_ofNat_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by decide)))]
    apply tmemOffset_of
    have := Nat.mod_lt (i-1) (show 0<2 by decide)
    have := j.isLt
    omega
  have fields := fires_tcMmaTmem_fields (m := vOp j) (L := L) (g := g) rfl rfl rfl hd hav
    (by exact_mod_cast off) hi (zero_masks L g t) (mmaEnable_reg hE) hf
  rcases fields with ⟨s',k,hA',-⟩|⟨f,k⟩
  · simp only [Kind.tc.injEq,TcKind.mma.injEq] at k
    obtain ⟨rfl,rfl,hacc,rfl⟩ := k
    exact ⟨toNat_ofNat_lt (by decide),hA',by simp,hacc⟩
  · simp at k

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Requests -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- Requests relative to the start of the current dispatch round, which has made the head's. -/
@[expose] def requestPhase : Site → Nat
  | .setMaxReg => 1
  | .setMaxRegInc => 2
  | .dispatch => 3
  | _ => 2

private theorem site_hit_Requests (s : Site) : s.pc ∈ Lib.requestPcs ↔
    s = .setMaxReg ∨ s = .setMaxRegInc ∨ s = .dispatch := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_next {L g d ev dn} (step : next L g d ev = some (some dn)) :
    requestPhase dn.site = requestPhase d.site +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_Requests]
  obtain ⟨s,i,v⟩ := d
  cases s
  case ldNum =>
    simp only [next] at step
    split at step <;> try contradiction
    rename_i bs _
    cases hw : (rebuild 3 bs).toOption <;> simp [hw] at step
    subst dn
    rfl
  all_goals simp only [next,issueNext,afterQk,iterNext,startSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.RefNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- Only the read at PC 2423 introduces a new value of the loop bound. -/
theorem ref_next {n : Nat} {L : Launch} {g : Nat} {e : Event} {d d' : D} (hr : Ref n d)
    (hread : d.site = .ldNum → ∀ a bs v, e.kind = .rd a bs →
      rebuild 3 bs = .ok v → readsCount v n)
    (hn : next L g d e = some (some d')) : Ref n d' := by
  obtain ⟨s,i,w⟩ := d
  cases s
  case ldNum =>
    simp only [next] at hn
    split at hn <;> try contradiction
    rename_i a bs hk
    cases hw : rebuild 3 bs <;> simp [hw, Except.toOption] at hn
    subst d'
    exact fun _ => hread rfl a bs _ hk hw
  case setMaxReg =>
    cases hn
    intro h
    cases h
  all_goals
    have keep := hr (by rfl)
    simp only [next] at hn
    repeat' split at hn
    all_goals try contradiction
    all_goals cases hn
    all_goals intro _
    all_goals first | exact keep |
      (simp only [iterNext, afterQk]; split_ifs <;> exact keep)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.CollBalance -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

/-- The sites at a warp collective: the barriers, the broadcasts and the elections. -/
@[expose] def Site.coll : Site → Bool
  | .qkBar | .qkShfl | .qkBar2 | .qkSkip | .qkElect | .pvBar | .pvShfl | .pvBar2 | .pvSkip
  | .pvElect | .finBar | .finElect => true
  | _ => false

/-- Warp collectives still owed for the current successful poll. -/
@[expose] def remain : Site → Nat
  | .qkShfl | .pvShfl => 3
  | .qkBar2 | .pvBar2 => 2
  | .qkSkip | .pvSkip | .qkElect | .pvElect => 1
  | _ => 0

/-- A site past its barrier whose poll has not succeeded. -/
@[expose] def Site.waiting : Site → Nat
  | .kvWait | .pWait => 1
  | _ => 0

/-- A site entered only after a broadcast of the loop that received no 7. -/
@[expose] def Site.skipped : Site → Nat
  | .qkSkip | .pvSkip => 1
  | _ => 0

/-- A broadcast of the loop that received no 7. -/
@[expose] noncomputable def skipEv (e : Event) : Bool :=
  (e.pc == 2464 || e.pc == 2512) && match e.kind with
    | .shfl _ _ _ _ v _ => low v != 7
    | _ => false

private theorem quiet_after (d : D) :
    remain (afterQk d).site = 0 ∧ (afterQk d).site.waiting = 0 ∧
      (afterQk d).site.skipped = 0 := by
  simp only [afterQk, iterNext]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem quiet_iter (d : D) :
    remain (iterNext d).site = 0 ∧ (iterNext d).site.waiting = 0 ∧
      (iterNext d).site.skipped = 0 := by
  simp only [iterNext]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem quiet_start (n : Nat) :
    remain (startSite n) = 0 ∧ (startSite n).waiting = 0 ∧
      (startSite n).skipped = 0 := by
  simp only [startSite]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem quiet_qk (j : Fin 8) :
    remain (issueNext .qk .qkCommit j) = 0 ∧ (issueNext .qk .qkCommit j).waiting = 0 ∧
      (issueNext .qk .qkCommit j).skipped = 0 := by
  simp only [issueNext]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem quiet_pv (j : Fin 8) :
    remain (issueNext .pv .pvCommit1 j) = 0 ∧ (issueNext .pv .pvCommit1 j).waiting = 0 ∧
      (issueNext .pv .pvCommit1 j).skipped = 0 := by
  simp only [issueNext]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem pc_facts (s : Site) :
    ((s.pc == 2464 || s.pc == 2512) = (s == .qkShfl || s == .pvShfl)) ∧
      (s.pc == 2550) = (s == .finBar) ∧ (s.pc == 2551) = (s == .finElect) := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

theorem remain_next {d dn : D} {L g ev} (src : Lib.CollectiveAt d.site.pc ev)
    (hc : V5.Progress.isWarpColl ev = d.site.coll) (hn : next L g d ev = some (some dn)) :
    (V5.Progress.isWarpColl ev).toNat + remain dn.site + (skipEv ev).toNat + d.site.waiting =
      remain d.site + 4 * ((receipt d.site ev).1 + (receipt d.site ev).2) +
        (ev.pc == 2550).toNat + (ev.pc == 2551).toNat + dn.site.waiting ∧
    dn.site.skipped ≤ d.site.skipped + (skipEv ev).toNat := by
  rw [hc]
  obtain ⟨s, i, v⟩ := d
  obtain ⟨pc, kd⟩ := ev
  have pc' : pc = s.pc := src.pc_eq
  subst pc'
  obtain ⟨f1, f2, f3⟩ := pc_facts s
  simp only [skipEv, f1, f2, f3]
  clear f1 f2 f3
  cases s
  case ldNum =>
    cases kd with
    | rd ac bs =>
      simp only [next] at hn
      cases h : (rebuild 3 bs).toOption <;> simp [h] at hn
      subst dn
      simp [Site.coll, remain, Site.waiting, Site.skipped, receipt, beq_eq_decide]
    | _ => cases hn
  all_goals simp only [next] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals try simp only [quiet_after, quiet_iter, quiet_start, quiet_qk, quiet_pv]
  all_goals simp [Site.coll, remain, Site.waiting, Site.skipped, receipt, beq_eq_decide, bne, *]

/-- The final collectives (pcs 2550 and 2551) behind a site. -/
@[expose] def Site.fin : Site → Nat
  | .finElect => 1
  | .finCommit | .bar1 | .setMaxRegInc | .dispatch => 2
  | _ => 0

private theorem fin_iter (d : D) : (iterNext d).site.fin = 0 := by
  simp only [iterNext]; split_ifs <;> rfl

private theorem fin_after (d : D) : (afterQk d).site.fin = 0 := by
  simp only [afterQk]; split_ifs
  · exact fin_iter d
  · rfl

private theorem fin_start (n : Nat) : (startSite n).fin = 0 := by
  simp only [startSite]; split_ifs <;> rfl

private theorem fin_issue (f : Fin 8 → Site) (c : Site) (j : Fin 8)
    (hf : ∀ k, (f k).fin = 0) (hc : c.fin = 0) : (issueNext f c j).fin = 0 := by
  simp only [issueNext]; split_ifs <;> simp [hf, hc]

private theorem fin_pcs (s : Site) :
    (s.pc == 2550).toNat + (s.pc == 2551).toNat =
      (if s = .finBar ∨ s = .finElect then 1 else 0) := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- The final collectives are counted once each, in order. -/
theorem fin_next {L g} {d dn : D} {ev : Event} (hn : next L g d ev = some (some dn)) :
    dn.site.fin = d.site.fin + (d.site.pc == 2550).toNat + (d.site.pc == 2551).toNat := by
  obtain ⟨s, i, v⟩ := d
  cases s
  case ldNum =>
    obtain ⟨pc, kd⟩ := ev
    cases kd with
    | rd ac bs =>
      simp only [next] at hn
      cases h : (rebuild 3 bs).toOption <;> simp [h] at hn
      subst dn; rfl
    | _ => cases hn
  all_goals simp only [next] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals try simp only [fin_iter, fin_after, fin_start,
    fin_issue .qk .qkCommit _ (fun _ => rfl) rfl, fin_issue .pv .pvCommit1 _ (fun _ => rfl) rfl]
  all_goals simp [Site.fin, Nat.add_assoc, fin_pcs]

end PTX.Kernels.InklingRelDecode.Proof.Mma
end
end

/-! ## Mma.Producer -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

inductive LoopIssue where | score | empty | done

@[expose] def LoopIssue.commit : LoopIssue → CommitSite
  | .score => .qk | .empty => .empty | .done => .done

@[expose] def LoopIssue.iter (op : LoopIssue) (r : Nat) := match op with
  | .score => r | .empty | .done => r+1

@[expose] def LoopIssue.slot (op : LoopIssue) (r : Nat) :=
  slotTime (op.iter r)+op.commit.site.position

@[expose] def LoopIssue.before (op : LoopIssue) (r : Nat) (d : D) :=
  match d.site with
  | .setMaxReg | .ldNum | .bar0 => True
  | .finBar | .finElect | .finCommit | .bar1 | .setMaxRegInc | .dispatch | .qkSkip | .pvSkip =>
    False
  | s => d.i<op.iter r ∨ (d.i=op.iter r ∧ s.position≤op.commit.site.position)

private theorem pos_le (s : Site) : s.position≤28 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)


theorem LoopIssue.cut {op : LoopIssue} {r d} (h : op.before r d) :
    time d≤op.slot r ∧ (time d=op.slot r → d.site=op.commit.site ∧ d.i=op.iter r) := by
  have unique (s : Site) : s.position=op.commit.site.position → s=op.commit.site := by
    cases op <;> cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨s,i,v⟩ := d
  have ds := pos_le s
  have ts := pos_le op.commit.site
  rw [slot,slotTime,Lib.Slots.mma,Lib.Slots.frame,Lib.Slots.stride]
  cases s <;> simp only [before,time,slotTime,Lib.Slots.mma,Lib.Slots.frame,Lib.Slots.stride,
    Lib.Slots.enter,Lib.Slots.reuse] at h ⊢
  all_goals refine ⟨by omega,fun eq => ?_⟩
  all_goals first | omega | exact ⟨unique _ (by omega),by omega⟩

private theorem iter_before_Producer {op : LoopIssue} {r i v s} (earlier : i<op.iter r)
    (lim : r<low v) :
    op.before r (iterNext ⟨s,i,v⟩) := by
  by_cases eq : i=low v <;> by_cases test : i+1<low v <;> cases op <;>
    simp [iterNext,D.limit,eq,test,LoopIssue.before,LoopIssue.commit,CommitSite.site,
      LoopIssue.iter,Site.position] at earlier ⊢ <;> omega

private theorem after_before {op : LoopIssue} {r i v}
    (h : op.before r ⟨.qkCommit,i,v⟩) (lim : r<low v)
    (miss : .qkCommit=op.commit.site → i≠op.iter r) :
    op.before r (afterQk ⟨.qkCommit,i,v⟩) := by
  cases op <;> simp only [LoopIssue.before,LoopIssue.commit,CommitSite.site,LoopIssue.iter,
    Site.position,forall_const,reduceCtorEq,forall_false] at h miss
  all_goals unfold afterQk; split <;> dsimp only at *
  all_goals first
    | (apply iter_before_Producer (lim := lim); change _<_+1; omega)
    | (apply iter_before_Producer (lim := lim); change _<r; omega)
    | (simp only [LoopIssue.before,LoopIssue.commit,CommitSite.site,LoopIssue.iter,Site.position];
       omega)


theorem LoopIssue.before_next {L g d e dn r} {op : LoopIssue} (step : next L g d e=some (some dn))
    (h : op.before r d) (limit : d.site.hasCount → r<d.limit ∧ d.limit≤2147483646)
    (won : ∀ m inst ld, e.kind=.elect m inst ld → laneOf L g=ld)
    (recv : ∀ md a b c v ok, e.kind=.shfl md a b c v ok → low v=7)
    (miss : d.site=op.commit.site → d.i≠op.iter r) (inv : Inv d) :
    op.before r dn := by
  obtain ⟨s,i,v⟩ := d
  change s=op.commit.site → i≠op.iter r at miss
  cases s <;> try contradiction
  case setMaxReg => cases step; trivial
  case ldNum =>
    simp only [next] at step
    split at step <;> try contradiction
    rename_i bs _
    cases hv : (rebuild 3 bs).toOption <;> simp [hv] at step
    subst dn; trivial
  case bar0 =>
    obtain ⟨pos,cap⟩ := limit rfl
    cases step
    have n : ¬(low v=0 ∨ 2147483646<low v) := by change r<low v at pos; change low v≤_ at cap; omega
    change op.before r ⟨startSite (low v),i,v⟩
    simp only [startSite,n,ite_false]
    change i=0 at inv
    cases op <;> simp [before,iter,commit,CommitSite.site,Site.position,inv]; omega
  case qkCommit =>
    cases step
    exact after_before h (limit rfl).1 miss
  case pvCommit2 =>
    cases step
    apply iter_before_Producer (lim := (limit rfl).1)
    cases op <;> simp [before,iter,commit,CommitSite.site,Site.position] at h miss ⊢ <;> omega
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals try (rename_i m inst ld kd other; exact False.elim (other (won _ _ _ kd)))
  all_goals try (rename_i _ _ _ _ v' _ kd other; exact False.elim (other (recv _ _ _ _ _ _ kd)))
  all_goals cases step
  all_goals try assumption
  all_goals try (rename_i p; fin_cases p)
  all_goals cases op <;> simp only [before,iter,commit,CommitSite.site,issueNext,
    Site.position,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceAdd,
    Nat.reduceLT,↓reduceDIte] at h miss ⊢
  all_goals first | omega | (have ne := miss trivial; omega)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.Safe -/

section

public section

/-! # The sites of the MMA warp are not undefined behaviour: templates and no death. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX
open PTX.Proof
open PTX.V5.Core (b32)

noncomputable section
set_option maxRecDepth 100000

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat} {regs : Nat → Value} {w : Value}
  {t : TState}

/-- Every `cta_group::1` descriptor has an operand specification in a launch of one-CTA
clusters. -/
theorem operands_one_cta (hp : Pre Q L m) (hg : g < L.threads) (dsc : TcMma.Descriptor)
    (da db : TcShared.Descriptor) (hd : dsc.group = .one) :
    ∃ spec, TcMma.makeOperands L (g / L.block) dsc da db = some spec := by
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
    intro k
    rw [hp.clusterPlaces, hp.clusterNctaid]
    rfl
  have cta : g / L.block < L.grid := by
    rw [Launch.threads, hp.block] at hg
    rw [hp.block]
    omega
  have hc : g / L.block < L.nclusters := hp.nclusters ▸ cta
  refine ⟨⟨dsc, da, db, g / L.block, g / L.block, none, {}⟩, ?_⟩
  rw [TcMma.makeOperands, hd, Launch.ctaGroup_one, Launch.rankOfCta_unit hs hc,
    Launch.peerCta_unit hs hc cta]
  rfl

private theorem site_commit {R : Nat → Option Value} (hp : Pre Q L m) (hg : g < L.threads)
    (s : CommitSite) {i : Nat} {v : Value} {ins : Instr} (hat : Ref.Mma.AtD L R ⟨s.site, i, v⟩ t)
    (hc : kernel.code[s.site.pc]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  refine V5.Core.not_ub_of_fires (pc := s.site.pc) (fun f' hf => ?_) f
  have := commit_shape hp hg s hat hc hf
  cases this

private theorem desc_decode5 {lo : Nat} (hlo : lo < 2 ^ 31) (h15 : lo / 2 ^ 15 % 2 = 0) :
    ∃ d, TcShared.decode (lo + descHi * 2 ^ 32) = some d :=
  Operands.sharedDecode_some (sw := .b128) hlo h15 (by decide) (by decide) (by decide) rfl

private theorem zero_masks5 (t : TState) : masks.mapM (readBits L g t 32) = .ok [0, 0, 0, 0] :=
  rfl

/-- **A QK issue of the native MMA state is not undefined behaviour.** -/
private theorem qk_issue_ok5 {R : Nat → Option Value} {i : Nat} {v : Value} {ins : Instr}
    (hp : Pre Q L m) (hg : g < L.threads) (hz : t.regs 463 = some (b32 0)) (j : Fin 8)
    (ht : Ref.Mma.AtD L R ⟨.qk j, i, v⟩ t) (hc : kernel.code[qkPc j]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain rfl := Option.some.inj (hc.symm.trans (qcode j))
  obtain ⟨hA, hB, hI, hD, hE⟩ := qk_regs j ht
  have small : 128 * (i % 2) < 2 ^ 32 := by have := Nat.mod_lt i (show 0 < 2 by decide); omega
  have hD := hD hz
  rw [Nat.zero_add, Nat.mod_eq_of_lt small] at hD
  have room := hp.sharedRange
  change L.sharedBase + 213340 ≤ 2 ^ 18 at room
  have jq := j.isLt
  have qa : qWord L j < 2 ^ 15 := by dsimp [qWord, qLo]; omega
  have kb : kWord L i j < 2 ^ 15 := by dsimp [kWord, kLo]; omega
  obtain ⟨da, hda⟩ := desc_decode5 (lo := qWord L j) (by omega) (by omega)
  obtain ⟨db, hdb⟩ := desc_decode5 (lo := kWord L i j) (by omega) (by omega)
  obtain ⟨dsc, hdi, hgr⟩ : ∃ dsc, TcMma.decode .one false .f16 qkIdesc = some dsc ∧
      dsc.group = .one := ⟨_, rfl, rfl⟩
  obtain ⟨spec, hs⟩ := operands_one_cta hp hg dsc da db hgr
  have ht' := V5.Core.tc_mma_en (L := L) (mask := masks) (ms := [0, 0, 0, 0]) hg hD small
    hA (by unfold descHi; omega) hB (by unfold descHi; omega) hI (by decide) (zero_masks5 t)
    rfl (V5.Core.mmaEnable_reg hE) hda hdb hdi hs
  simp only [eventTmpl]
  unfold qOp
  rw [ht']
  nofun

/-- **A PV issue of the native MMA state is not undefined behaviour.** -/
private theorem pv_issue_ok5 {R : Nat → Option Value} {i : Nat} {v : Value} {ins : Instr}
    (hp : Pre Q L m) (hg : g < L.threads) (hz : t.regs 463 = some (b32 0)) (j : Fin 8)
    (ht : Ref.Mma.AtD L R ⟨.pv j, i, v⟩ t) (hc : kernel.code[pvPc j]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain rfl := Option.some.inj (hc.symm.trans (vcode j))
  obtain ⟨hB, hI, hT, hE⟩ := pv_regs j ht
  obtain ⟨hD, hA⟩ := hT hz
  have small : 128 * ((i - 1) % 2) < 2 ^ 32 := by
    have := Nat.mod_lt (i - 1) (show 0 < 2 by decide); omega
  rw [Nat.zero_add, Nat.mod_eq_of_lt small] at hA
  have room := hp.sharedRange
  change L.sharedBase + 213340 ≤ 2 ^ 18 at room
  have jq := j.isLt
  have vb : vWord L i j < 2 ^ 15 := by dsimp [vWord, vLo]; omega
  obtain ⟨db, hdb⟩ := desc_decode5 (lo := vWord L i j + 2 ^ 26) (by omega) (by omega)
  obtain ⟨dsc, hdi, hgr, htr⟩ : ∃ dsc, TcMma.decode .one false .f16 pvIdesc = some dsc ∧
      dsc.group = .one ∧ dsc.transposeA = false := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨spec, hs⟩ := operands_one_cta hp hg dsc db db hgr
  have off : tmemOffset (128 * ((i - 1) % 2)) (8 * j.val : Nat) =
      .ok (128 * ((i - 1) % 2) + 8 * j.val) := by
    apply V5.Core.tmemOffset_of
    have := Nat.mod_lt (i - 1) (show 0 < 2 by decide)
    omega
  have ht' := V5.Core.tc_mma_tmem (L := L) (mask := masks) (ms := [0, 0, 0, 0]) hg
    (hD.trans (by rfl)) (by decide) hA small (by exact_mod_cast off) hB
    (by unfold descHi; omega) hI (by decide) (zero_masks5 t) rfl (V5.Core.mmaEnable_reg hE)
    hdb hdi htr hs
  simp only [eventTmpl]
  unfold vOp
  rw [ht']
  nofun

/-- **The template of a site of the MMA warp is not undefined behaviour**, at a concrete state
of the native MMA role, in a lane of the grid, with the base word zero and a warp index with a
bit pattern in the dispatch's register file `R`. -/
theorem safe_site {R : Nat → Option Value} (hp : Pre Q L m) (hg : g < L.threads)
    (hz : R 463 = some (b32 0)) (h464 : ∃ x, R 464 = some (.bits 32 x)) {d : D} {ins : Instr}
    (hat : Ref.Mma.AtD L R d t) (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨s, i, v⟩ := d
  have hz' : t.regs 463 = some (b32 0) :=
    (hat.2.2.2.2.1 463 (by decide +kernel)).trans hz
  have reg464 : ∃ x, t.regs 464 = some (.bits 32 x) := by
    obtain ⟨x, hx⟩ := h464
    exact ⟨x, (hat.2.2.2.2.1 464 (by decide +kernel)).trans hx⟩
  cases s
  case setMaxReg =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_7)
    exact V5.Core.plainOk_tmpl hb (by decide) f
  case ldNum =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_207)
    have := hp.sharedAlignment
    have := hp.sharedRange
    refine NoUb5.ldSharedSym_ok (o := 0) rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) ?_ f
    simp only [wrapAddr, truncBits, DType.width]
    simp
    unfold sharedBytes at *
    omega
  case bar0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_35)
    exact NoUb5.barSync_imm_ok (by decide) f
  case qkBar =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_36)
    exact NoUb5.warpBar_ok f
  case kvWait =>
    have hc' : kernel.code[2462]? = some ins := hc
    refine V5.Core.not_ub_of_fires (pc := 2462) (fun f' hf => ?_) f
    obtain ⟨_, h⟩ := ready_poll (e := ⟨2462, .ub f'⟩) hp hat hc' hf
    cases h
  case qkShfl =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_shfl_13)
    obtain ⟨x, hx⟩ := reg464
    exact NoUb5.shfl_imm_ok (p := none) (Or.inr rfl) hb hx f
  case qkBar2 | qkSkip =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_37)
    exact NoUb5.warpBar_ok f
  case qkElect =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_28)
    exact NoUb5.elect_imm_ok f
  case qk j => exact qk_issue_ok5 hp hg hz' j hat hc f
  case qkCommit => exact site_commit hp hg .qk hat hc f
  case pvBar =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_38)
    exact NoUb5.warpBar_ok f
  case pWait =>
    have hc' : kernel.code[2510]? = some ins := hc
    refine V5.Core.not_ub_of_fires (pc := 2510) (fun f' hf => ?_) f
    obtain ⟨_, h⟩ := p_poll (e := ⟨2510, .ub f'⟩) hp hat hc' hf
    cases h
  case pvShfl =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_shfl_14)
    obtain ⟨x, hx⟩ := reg464
    exact NoUb5.shfl_imm_ok (p := none) (Or.inr rfl) hb hx f
  case pvBar2 | pvSkip =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_39)
    exact NoUb5.warpBar_ok f
  case pvElect =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_29)
    exact NoUb5.elect_imm_ok f
  case pv j => exact pv_issue_ok5 hp hg hz' j hat hc f
  case pvCommit1 => exact site_commit hp hg .empty hat hc f
  case pvCommit2 => exact site_commit hp hg .done hat hc f
  case finBar =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_40)
    exact NoUb5.warpBar_ok f
  case finElect =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_elect_30)
    exact NoUb5.elect_imm_ok f
  case finCommit => exact site_commit hp hg .final hat hc f
  case bar1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_41)
    exact NoUb5.barSync_imm_ok (by decide) f
  case setMaxRegInc =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_8)
    exact V5.Core.plainOk_tmpl hb (by decide) f
  case dispatch =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_4)
    exact V5.Core.plainOk_tmpl hb (by decide) f

private theorem cont_kind {pc : Nat} {op : Op} {v : Event} {o : Option TState}
    (hop : op ≠ .ret ∧ op ≠ .exit) (hf : Fires pc (eventTmpl Assumptions.all L g t op) v o)
    (hu : ∀ f, v.kind ≠ .ub f) {P : Event → Prop}
    (hs : ∀ u, Fires pc (eventTmpl Assumptions.all L g t op) v (some u) → P v) : P v :=
  NoUb5.shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) → P e) hf hop (fun u hf _ => hs u hf)
    (fun f hu' => absurd rfl (hu' f)) hu

/-- **The MMA warp dies only on the exit**: at a state of the warp, an event that is not
undefined behaviour has a successor (the word read is a 32-bit word, the polls wait, the
broadcasts shuffle, the elections elect). -/
theorem live_site {R : Nat → Option Value} (hp : Pre Q L m) {d : D} {ins : Instr}
    {o : Option TState} {v : Event} (hat : Ref.Mma.AtD L R d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) v o)
    (hu : ∀ f, v.kind ≠ .ub f)
    (rebuilds : d.site = .ldNum → ∀ ac bs, v.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x) :
    next L g d v ≠ none := by
  obtain ⟨s, i, x⟩ := d
  have shfl (pc : Nat) (hc' : kernel.code[pc]? = some ins) {r : Nat}
      (hop : ins.op = .warp ⟨.shfl .idx, some (.int .b 32), [some r],
        [.reg 464, .imm 0, .imm 31], some (.imm (-1))⟩)
      (hf' : Fires pc (eventTmpl Assumptions.all L g t ins.op) v o) :
      ∃ a b c y ok, v.kind = .shfl .idx a b c y ok := by
    refine cont_kind (pc := pc) (P := fun e => ∃ a b c y ok, e.kind = .shfl .idx a b c y ok)
      (by rw [hop]; exact ⟨nofun, nofun⟩) hf' hu (fun u hf'' => ?_)
    rw [hop] at hf''
    obtain ⟨a, b, c, y, ok, rfl, -⟩ := Ref.Mma.fires_shfl hf''
    exact ⟨a, b, c, y, ok, rfl⟩
  have elect (pc : Nat) {r q : Nat}
      (hop : ins.op = .warp ⟨.elect, none, [some r, some q], [], some (.imm (-1))⟩)
      (hf' : Fires pc (eventTmpl Assumptions.all L g t ins.op) v o) :
      ∃ mk inst ld, v.kind = .elect mk inst ld := by
    refine cont_kind (pc := pc) (P := fun e => ∃ mk inst ld, e.kind = .elect mk inst ld)
      (by rw [hop]; exact ⟨nofun, nofun⟩) hf' hu (fun u hf'' => ?_)
    rw [hop] at hf''
    obtain ⟨mk, inst, ld, rfl, -⟩ := NoUb5.fires_elect hf''
    exact ⟨mk, inst, ld, rfl⟩
  have opOf {pc : Nat} {c : Instr} (h : kernel.code[pc]? = some c)
      (hc' : kernel.code[pc]? = some ins) :
      ins.op = c.op := congrArg Instr.op (Option.some.inj (hc'.symm.trans h))
  cases s
  case ldNum =>
    obtain ⟨ac, bs, hk, hs⟩ :=
      NoUb5.read_live (opOf Cert.Shard4.code_load_207 hc) rfl rfl rfl hf hu
      (rebuilds rfl)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    simp [next, hk, hy]
  case kvWait =>
    obtain ⟨ok, hk⟩ := ready_poll hp hat (hc : kernel.code[2462]? = some ins) hf
    simp only [next, hk]
    split <;> simp
  case pWait =>
    obtain ⟨ok, hk⟩ := p_poll hp hat (hc : kernel.code[2510]? = some ins) hf
    simp only [next, hk]
    split <;> simp
  case qkShfl =>
    obtain ⟨a, b, c, y, ok, hk⟩ := shfl 2464 hc (opOf Cert.Shard4.code_shfl_13 hc) hf
    simp [next, hk]
  case pvShfl =>
    obtain ⟨a, b, c, y, ok, hk⟩ := shfl 2512 hc (opOf Cert.Shard4.code_shfl_14 hc) hf
    simp [next, hk]
  case qkElect =>
    obtain ⟨mk, inst, ld, hk⟩ := elect 2477 (opOf Cert.Shard4.code_elect_28 hc) hf
    simp only [next, hk]
    split <;> simp
  case pvElect =>
    obtain ⟨mk, inst, ld, hk⟩ := elect 2525 (opOf Cert.Shard4.code_elect_29 hc) hf
    simp only [next, hk]
    split <;> simp
  case finElect =>
    obtain ⟨mk, inst, ld, hk⟩ := elect 2551 (opOf Cert.Shard4.code_elect_30 hc) hf
    simp only [next, hk]
    split <;> simp
  all_goals simp [next]

end
end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX

theorem reg_ledger (s : Site) :
    Lib.ledgerOk s.pc (publicationPhase s) (requestPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.workerReq s.pc = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end
